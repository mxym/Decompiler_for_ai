#include "layout_evidence.hpp"
#include "container_summary.hpp"
#include "../native_abi.hpp"
#include "../native_abi_summary.hpp"
#include "../display/native_display.hpp"
#include <set>

namespace dfa::native::discovery {
void LayoutEvidence::transfer(const FieldCall &call,Object loaded) {
    if (call.object_input && !loaded.arg) {partial=true;return;}
    if (edges.size()>=LayoutLimits::sites) {limited=true;return;}
    edges.push_back({call,std::move(loaded)});
}
void LayoutEvidence::finish(const FunctionCode &code) {
    cost=unsigned(code.ops.size());
    if (has_stack_dispatch(code.switches)) {
        partial=true;
        accesses.clear();
    }
    limited|=code.field_limit || code.resume_rva.has_value();
    partial|=code.fragment || code.overlap || !code.partial.empty() || code.windowed ||
             !code.jumps.empty() || code.ops.empty();
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL && !op.direct) indirect=true;
    }
    // Reuse proven spill/reload mappings from ordinary field calls.
    // An unverified stack ordinal or loaded object never becomes a
    // register-root association via its label.
    for (const auto &call:code.field_calls) {
        if (!call.stack.empty()) partial=true;
        if (call.object_input || std::ranges::any_of(edges,[&](const auto &t){return t.call.ip==call.ip;}))
            continue;
        transfer(call,{});
    }
    if (partial || limited) edges.clear();
}

namespace {
using U32=std::uint32_t;
using Object=LayoutEvidence::Object;
using Access=LayoutEvidence::Access;
using Link=LayoutEvidence::Link;
struct Walk {
    U32 owner;
    std::array<Object,6> inputs{};
    std::vector<U32> sites{},owners{};
    Object map(const Object &src,std::set<std::string> &gaps) const {
        if (!src.arg || src.arg>inputs.size()) return {};
        auto out=inputs[src.arg-1];
        if (!out.arg) return {};
        if (src.loads.size()+out.loads.size()>LayoutLimits::links) {
            gaps.insert("layout dereference limit");
            return {};
        }
        for (const auto &link:src.loads) {
            out.loads.push_back({out.base+link.offset,link.site,unsigned(sites.size())});
            out.base=0;
        }
        out.base+=src.base;
        return out;
    }
};
struct Key {
    unsigned arg;
    std::vector<Link> loads;
    // Indexed accesses are separate sites. The scale of one dynamic
    // subscript alone cannot establish element size or array identity.
    U32 indexed;
    std::vector<U32> invocation;
    bool operator==(const Key &) const=default;
    auto operator<=>(const Key &) const=default;
};
struct Observation {
    Access field;
    unsigned walk;
    bool overlap=false;
};
std::string offset(std::int64_t value) {return value ? display::hex_offset(value) : "+$0";}
std::string at(U32 pc) {return "+0x"+hex_rva(pc);}
struct Clusters {
    const Image &image;
    FlowSession &flow;
    ExceptionCache &exceptions;
    std::vector<Walk> walks;
    std::map<Key,std::vector<Observation>> groups;
    std::set<std::string> gaps;
    AbiBudget work{LayoutLimits::work};
    unsigned count=0;
    Clusters(const Image &im,FlowSession &f,ExceptionCache &eh) : image(im),flow(f),exceptions(eh) {}

    void extend(const Walk &caller,const LayoutEvidence::Transfer &edge) {
        const auto &call=edge.call;
        if (std::ranges::find(caller.owners,call.target)!=caller.owners.end()) {
            gaps.insert("recursive transfer");
            return;
        }
        if (walks.size()>=LayoutLimits::bodies || caller.sites.size()>=LayoutLimits::depth) {
            gaps.insert("layout call budget");
            return;
        }
        const auto owner=image.function_home(call.target);
        if (!owner || owner->first!=call.target || image.at(call.target,true).empty() ||
            image.go_code(call.target) || abi_at(image,call.target).id!=abi_at(image,caller.owner).id) {
            gaps.insert("callee bounds or ABI unverified");
            return;
        }
        Walk next{call.target};
        bool used=false;
        for (unsigned j=0;j<call.inputs.size();++j) {
            const auto &v=call.inputs[j];
            const auto obj=call.object_input==j+1 ? edge.loaded : Object{v.argument,{},0};
            auto projected=caller.map(obj,gaps);
            if (!projected.arg) continue;
            projected.base+=v.offset;
            next.inputs[j]=std::move(projected);
            used=true;
        }
        if (!used) return;
        next.sites=caller.sites;
        next.sites.push_back(call.ip);
        next.owners=caller.owners;
        next.owners.push_back(call.target);
        walks.push_back(std::move(next));
    }

    void collect(U32 entry) {
        walks.reserve(LayoutLimits::bodies);
        auto &root=walks.emplace_back(Walk{entry});
        root.owners.push_back(entry);
        for (unsigned j=0;j<root.inputs.size();++j) root.inputs[j].arg=j+1;
        for (unsigned w=0;w<walks.size();++w) {
            const auto &step=walks[w];
            const auto owner=image.function_home(step.owner);
            const bool verified=owner && owner->first==step.owner;
            if (!verified) gaps.insert("owner bounds unverified");
            const auto range=verified ? FlowRange{step.owner,owner->second} : FlowRange{step.owner,{}};
            const ExceptionPaths *eh=nullptr;
            if (auto piece=image.runtime_piece(step.owner);piece && exception_key(image,*piece))
                eh=&exceptions.get(*piece);
            LayoutEvidence trace;
            const auto *listing=image.is_elf() || range.large_assembly() ? &flow.catalog_listing(range) : nullptr;
            const auto result=explain_function(image,step.owner,range.end,NativeMode::Fields,
                1,0,nullptr,false,nullptr,{},listing,nullptr,eh,{},&trace);
            if (!result.error.empty() || !trace.cost) {gaps.insert("field walk unavailable");continue;}
            if (!work.spend(trace.cost)) {gaps.insert("layout instruction budget");break;}
            if (trace.partial) gaps.insert("ambiguous roots or partial body");
            if (trace.indirect) gaps.insert("indirect callee outside layout");
            if (trace.limited) gaps.insert("field or call limit");
            if (eh) gaps.insert("exception paths outside layout");
            if (w && trace.partial) continue;
            for (auto &a:trace.accesses) {
                auto obj=step.map(a.source,gaps);
                if (!obj.arg) continue;
                if (count++>=LayoutLimits::observations) {gaps.insert("layout observation limit");return;}
                a.source=std::move(obj);
                const auto &v=a.source;
                std::vector<U32> context;
                if (a.stride) context=step.sites;
                else if (!v.loads.empty())
                    context.assign(step.sites.begin(),step.sites.begin()+v.loads.back().invocation);
                groups[{v.arg,v.loads,a.stride ? a.site : UINT32_MAX,std::move(context)}].push_back({std::move(a),w});
            }
            if (verified && !eh && !trace.partial && !trace.limited)
                for (const auto &edge:trace.edges) extend(step,edge);
        }
    }

    // Mark both ends of overlapping, non-identical byte intervals.
    // Duplicate observations at the same width are corroboration only.
    static void conflicts(std::vector<Observation> &rows) {
        const auto interval=[](const Observation &row) {
            const auto start=row.field.source.base;
            return std::pair{start,start+row.field.bits/8};
        };
        std::stable_sort(rows.begin(),rows.end(),[&](auto &a,auto &b){return interval(a)<interval(b);});
        std::int64_t end=INT64_MIN;
        for (std::size_t i=0;i<rows.size();) {
            const auto [left,right]=interval(rows[i]);
            std::size_t j=i+1;
            while (j<rows.size() && interval(rows[j])==interval(rows[i])) ++j;
            if (left<end || (j<rows.size() && interval(rows[j]).first<right))
                for (auto n=i;n<j;++n) rows[n].overlap=true;
            end=std::max(end,right);
            i=j;
        }
    }

    void render(NativeAnswer &answer,const NativeRequest &request,U32 entry) {
        unsigned cursor=0;
        for (auto &item:container_summary(image,entry,request.mode==NativeMode::Decompile)) {
            if (cursor++<request.skip) continue;
            if (answer.lines.size()>=request.limit) {answer.limited=true;return;}
            answer.lines.push_back(std::move(item));
        }
        for (auto &[id,rows]:groups) {
            conflicts(rows);
            std::set<U32> owners;
            // A field name is scoped to this one rooted path. Two calls
            // of the same body are one witness. Repeated offsets alone
            // never link arguments, loaded objects or invocation epochs.
            struct Witness {std::set<U32> owners; bool blocked=false;};
            std::map<std::pair<std::int64_t,unsigned>,Witness> fields;
            for (const auto &r:rows) {
                const auto &a=r.field;
                const auto owner=walks[r.walk].owner;
                owners.insert(owner);
                auto &w=fields[{a.source.base,a.bits}];
                w.owners.insert(owner);
                w.blocked|=a.conflict || r.overlap || a.stride || a.source.base<0;
            }
            std::string path="arg"+std::to_string(id.arg);
            for (const auto &l:id.loads) path="*("+path+offset(l.offset)+")@"+at(l.site);
            for (const auto &row:rows) {
                if (cursor++<request.skip) continue;
                if (answer.lines.size()>=request.limit) {answer.limited=true;return;}
                const auto &walk=walks[row.walk];
                const auto &a=row.field;
                std::string text=walk.sites.empty() ? "observed " : "possible ";
                text+=path;
                if (a.stride) text+=(a.scale_only ? "[index scale=" : "[stride=")+std::to_string(a.stride)+"]";
                text+=offset(a.source.base);
                if (a.reads) text+=" read"+std::to_string(a.bits);
                if (a.writes) text+=" write"+std::to_string(a.bits);
                if (a.pointer) text+=" pointer-use";
                if (row.overlap || a.conflict) text+=" [overlap: union candidate or partial access]";
                const auto &w=fields.at({a.source.base,a.bits});
                if (!w.blocked && w.owners.size()>1) {
                    text+=" [possible field_"+display::hex_offset(a.source.base,false);
                    if (request.mode==NativeMode::Decompile)
                        text+=" same offset/width in "+std::to_string(w.owners.size())+" bodies on this path";
                    text+="]";
                }
                if (owners.size()>1) text+=" owners="+std::to_string(owners.size());
                text+=" in "+at(walk.owner);
                if (!walk.sites.empty()) {
                    text+=" via";
                    for (auto pc:walk.sites) text+=" "+at(pc);
                }
                auto &line=answer.lines.emplace_back(NativeLine{a.site,std::move(text)});
                if (request.source_map) {
                    line.has_sources=true;
                    NativeSourceMap map;
                    for (unsigned depth=0;depth<=walk.sites.size();++depth) {
                        for (const auto &link:id.loads) if (link.invocation==depth) map.rvas.push_back(link.site);
                        if (depth<walk.sites.size()) map.rvas.push_back(walk.sites[depth]);
                    }
                    map.rvas.push_back(a.site);
                    map.ends.push_back(U32(map.rvas.size()));
                    answer.sources.push_back(std::move(map));
                }
            }
        }
    }
};
}
NativeAnswer layout_page(const Image &image,FlowSession &flow,const NativeRequest &request,ExceptionCache &exceptions) {
    NativeAnswer answer;
    const auto address=request.location.substr(sizeof("layout:")-1);
    const auto pc=image.resolve(address);
    if (address.empty() || !pc || image.at(*pc,true).empty() || !request.from.empty() || request.function_batch) {
        answer.error="layout: requires one executable address without --from";
        return answer;
    }
    const auto home=image.function_home(*pc);
    const auto entry=home ? home->first : *pc;
    answer.scope="object evidence rooted at "+at(entry)+"; direct GPR forwarding only; no type, extent or disjointness proof";
    if (image.go_code(entry) || abi_at(image,entry).gprs.empty()) {
        answer.scope+="; partial: integer input ABI unavailable";
        return answer;
    }
    Clusters clusters(image,flow,exceptions);
    clusters.collect(entry);
    for (const auto &gap:clusters.gaps) answer.scope+="; partial: "+gap;
    clusters.render(answer,request,entry);
    return answer;
}
} // namespace dfa::native::discovery
