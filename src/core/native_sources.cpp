#include "native_sources.hpp"
#include "native_callsite.hpp"
#include "native_sysv.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using Word=std::uint32_t;
using Kind=BodyRowKind;
using Op=decltype(FunctionCode::ops)::const_iterator;

NativeSourceMap &source_group(NativeAnswer &answer) {
    auto &line=answer.lines.back();
    if (!line.has_sources) {
        answer.sources.emplace_back();
        line.has_sources=true;
    }
    return answer.sources.back();
}

// A source is a decoded instruction in the current compilation unit. Do
// not infer spans from neighboring display addresses: blocks may have
// moved, and labels, unrelated assignments or another arm may intervene.
struct RowSources {
    const FunctionCode &code;
    NativeSourceMap &group;

    void append(Word ip) {
        if (code.ops.contains(ip)) group.rvas.push_back(ip);
    }
    void earlier(Op it,unsigned count) {
        if (!count) return;
        do {
            if (it==code.ops.begin()) return;
            --it;
        } while (--count);
        group.rvas.push_back(it->first);
    }
    // For a reused condition find a single local writer of all tested
    // flags. Skip unrelated moves, never a call or another entry.
    void flags(Op at) {
        if (!at->second.ins.cpu_flags) return;
        const auto need=at->second.ins.cpu_flags->tested;
        if (!need) return;
        for (unsigned n=0;n<8 && at!=code.ops.begin();++n) {
            if (at->second.incoming || at->second.non_branch_entry) break;
            const auto next=at->first;
            const auto &[ip,op]=*--at;
            if (ip+op.ins.length!=next || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
                op.ins.meta.category==ZYDIS_CATEGORY_RET || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                op.ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) break;
            const auto *f=op.ins.cpu_flags;
            if (!f) continue;
            if (f->undefined&need) break;
            const auto written=(f->modified|f->set_0|f->set_1)&need;
            if (written==need) group.rvas.push_back(ip);
            if (written) break;
        }
    }
    void physical(const BodyRow &row,bool compact,bool action=true) {
        const auto first=code.ops.find(row.rva);
        if (first==code.ops.end()) return;
        if (row.kind==Kind::CaseUpdate) {
            append(row.rva);
            if (row.case_jump) append(row.case_jump);
            return;
        }
        if (row.kind==Kind::Text) {
            // Structural labels and braces have a layout anchor solely
            // for navigation. Expressions can retain a physical anchor.
            const auto &s=row.text;
            if (s.empty() || s=="}" || s=="while (true) {" || s=="do {" || s=="else {" || s=="} else {" ||
                s.starts_with("/*") || s.ends_with(" =>") || (s.front()=='L' && s.back()==':')) return;
            // A layout-only transfer on a fall-through edge can have
            // the same anchor as an unrelated assignment.
            if ((s=="break" || s=="continue" || s.starts_with("goto L")) &&
                first->second.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
                first->second.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) return;
            group.rvas.push_back(first->first);
            return;
        }
        unsigned count=1;
        if (compact && row.compact_count>1 && row.kind!=Kind::CallSetup && row.kind!=Kind::SwitchPage)
            count=row.compact_count;
        else switch (row.kind) {
        case Kind::Expression: case Kind::MoveList: case Kind::Stack: case Kind::Update: case Kind::ReturnValue:
            count=row.count;
            break;
        case Kind::Vector:
            if (compact) count=row.count;
            break;
        case Kind::CallSetup:
            count=row.count+1; // includes the transfer itself
            break;
        case Kind::Copy: case Kind::PointerLoad:
            count=2;
            break;
        case Kind::Select:
            count=row.count+unsigned(!row.op->compare_back);
            break;
        case Kind::LoadedCondition: case Kind::Condition: {
            const auto &branch=*row.op;
            if (branch.pair!=FunctionOp::Single) count=3;
            else if (branch.comparisons) count=2*branch.comparisons;
            if (row.kind==Kind::LoadedCondition) count+=row.count;
            if (branch.compare_back) earlier(first,branch.compare_back);
            else if (!branch.comparisons) flags(first);
            if (action && branch.inline_guard && !(compact && row.has_action())) ++count;
            break;
        }
        case Kind::FlagCondition:
            // A delayed flag read leaves the intervening rows visible.
            if (row.count==2) count=2;
            else if (row.count>2) earlier(first,row.count-1);
            if (action && row.op->inline_guard && !(compact && row.has_action())) ++count;
            break;
        default: break;
        }
        if (action && compact && row.compact_exit() && row.op && row.op->direct && row.op->linked()) {
            const auto dest=code.ops.find(*row.op->direct);
            if (dest!=code.ops.end() && dest->second.ins.mnemonic==ZYDIS_MNEMONIC_RET)
                group.rvas.push_back(dest->first);
        }
        auto it=first;
        for (unsigned i=0;i<count && it!=code.ops.end();++i,++it) {
            group.rvas.push_back(it->first);
            if (row.kind==Kind::Select && i+1==count && row.op->compare_back)
                earlier(it,row.op->compare_back);
        }
        // A folded local return can include a separate RET. Never walk
        // through frame setup, a physical gap or another entry to find it.
        if (row.result_bits && row.op && !row.conditional() && it!=code.ops.end() &&
            it->second.ins.mnemonic==ZYDIS_MNEMONIC_RET && !it->second.incoming && it!=first) {
            const auto last=std::prev(it);
            if (last->first+last->second.ins.length==it->first && last->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET)
                group.rvas.push_back(it->first);
        }
    }

    void ordered(const FunctionBody &body,const BodyRow &row) {
        const bool control=row.source_rows && !body.ordered_control_sources.empty();
        if (!control || row.kind!=Kind::Text) physical(row,false);
        if (control) for (auto link=row.source_rows;link;) {
            if (link>body.ordered_control_sources.size()) break;
            const auto [ip,previous]=body.ordered_control_sources[link-1];
            if (previous>=link) break;
            if (ip!=UINT32_MAX) append(ip);
            link=previous;
        }
        if (row.kind==Kind::Text || body.ordered_inputs.empty()) return;
        if (auto it=body.ordered_inputs.find(row.rva);it!=body.ordered_inputs.end())
            for (Word ip:it->second) append(ip);
    }

    void project(FunctionBody &body,const BodyRow &row,Word selected) {
        const auto size=body.rows.size()+body.alternatives.size();
        for (auto i=row.projected_calls;i;) {
            const auto &call=body.projected_sites[i-1];
            i=call.previous;
            if (selected!=UINT32_MAX && selected!=call.site) continue;
            append(call.site);
            if (call.input<size) physical(body.compact_at(call.input),true,false);
            if (call.test<size) physical(body.compact_at(call.test),true,selected==UINT32_MAX);
        }
    }
    // Source rows form a DAG. Replaying a common suffix recursively
    // made the mapping depend on nesting depth and duplicate paths.
    // Queue each input once, normally in inline storage. The sort in
    // finish() makes the visitation order irrelevant to the wire format.
    void composed(FunctionBody &body,const BodyRow &row,bool &truncated) {
        const auto size=body.rows.size()+body.alternatives.size();
        std::array<Word,16> small;
        std::size_t count=0;
        std::vector<Word> pending;
        std::vector<bool> visited;
        const auto enqueue=[&](Word id) {
            if (id>=size) {truncated=true;return;}
            if (visited.empty()) {
                if (std::find(small.begin(),small.begin()+count,id)!=small.begin()+count) return;
                if (count<small.size()) {small[count++]=id;return;}
                visited.resize(size);
                for (const auto queued:small) visited[queued]=true;
            }
            if (visited[id]) return;
            pending.push_back(id);
            visited[id]=true;
        };
        const auto expand=[&](const BodyRow &part) {
            if (part.kind!=Kind::Text || !part.source_rows) physical(part,true);
            if (part.has_action() || (part.kind==Kind::Statement && part.compact_exit() &&
                part.op && part.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP && part.inline_action))
                enqueue(part.inline_action-1);
            for (auto link=part.source_rows;link;) {
                if (link>body.source_links.size()) {truncated=true;break;}
                const auto [id,previous]=body.source_links[link-1];
                if (previous>=link) {truncated=true;break;}
                link=previous;
                enqueue(id);
            }
            if (!part.source_rows) project(body,part,UINT32_MAX);
        };
        expand(row);
        for (std::size_t i=0;i<count;++i) expand(body.compact_at(small[i]));
        for (std::size_t i=0;i<pending.size();++i) expand(body.compact_at(pending[i]));
    }
    void finish(std::string_view text) {
        const auto begin=group.rvas.begin()+(group.ends.empty() ? 0 : group.ends.back());
        if (group.rvas.end()-begin>1) {
            std::sort(begin,group.rvas.end());
            group.rvas.erase(std::unique(begin,group.rvas.end()),group.rvas.end());
        }
        // Additional physical lines inside one annotation do not claim
        // any instructions. Keep indexing aligned with text.split('\n').
        group.ends.insert(group.ends.end(),1+std::count(text.begin(),text.end(),'\n'),
                          static_cast<Word>(group.rvas.size()));
    }
};
} // namespace

std::optional<std::size_t> source_body_row(const FunctionCode &code,FunctionBody &body,Word ip,bool compact) {
    if (!code.ops.contains(ip)) return {};
    const auto n=body.view_size(compact);
    NativeSourceMap scratch;
    RowSources sources{code,scratch};
    for (std::size_t i=0;i<n;++i) {
        const auto &row=body.view_at(compact,i);
        scratch.rvas.clear();
        bool truncated=false;
        if (compact) sources.composed(body,row,truncated);
        else sources.ordered(body,row);
        if (std::ranges::find(scratch.rvas,ip)!=scratch.rvas.end()) return i;
    }
    return {};
}

std::optional<std::size_t> source_scalar_row(std::span<const NativeLine> rows,const NativeSourceMap *inputs,Word ip) {
    if (inputs && inputs->ends.size()==rows.size()) {
        const auto it=std::ranges::find(inputs->rvas,ip);
        if (it!=inputs->rvas.end()) {
            const auto row=std::ranges::upper_bound(inputs->ends,static_cast<Word>(it-inputs->rvas.begin()));
            if (row!=inputs->ends.end()) return row-inputs->ends.begin();
        }
    }
    const auto it=std::ranges::find(rows,ip,&NativeLine::rva);
    if (it!=rows.end()) return it-rows.begin();
    return {};
}

void map_body_row(NativeAnswer &answer,const FunctionCode &code,FunctionBody &body,const BodyRow &row,
                  bool compact,std::string_view text,const FocusedCall *focus,Word predicate) {
    RowSources out{code,source_group(answer)};
    if (!compact) out.ordered(body,row);
    else if (predicate!=UINT32_MAX) out.project(body,row,predicate);
    else out.composed(body,row,answer.src_truncated);
    if (compact && body.sources_incomplete) answer.src_truncated=true;
    // A projected call may display an integer written on another
    // row. Attribute it to the actual producer, including both arms
    // of an agreeing join. Do not transfer these witnesses into the
    // physical row index used for address-based navigation.
    if (compact && !focus && code.sysv_bytes) {
        const auto first=out.group.ends.empty() ? 0u : out.group.ends.back();
        const auto stop=out.group.rvas.size();
        for (auto j=first;j<stop;++j) {
            const auto it=code.known_calls.find(out.group.rvas[j]);
            if (it==code.known_calls.end() || !it->second.sysv) continue;
            const auto &site=*it->second.sysv;
            for (const auto &v:site.constants) if (site.integer_slots&(1u<<v.slot))
                for (unsigned k=0;k<v.size;++k) out.append(v.sources[k]);
        }
    }
    if (focus) {
        if (focus->argument_source) out.physical(*focus->argument_source,true);
        for (auto pc:focus->assigned) if (pc) out.append(pc);
        for (auto pc:focus->constant_sources) out.append(pc);
    }
    out.finish(text);
}

void map_assembly_row(NativeAnswer &answer,Word ip) {
    auto &group=source_group(answer);
    group.rvas.push_back(ip);
    group.ends.push_back(static_cast<Word>(group.rvas.size()));
}

void map_scalar_row(NativeAnswer &answer,const FunctionCode &code,const NativeLine &row,std::span<const Word> inputs) {
    RowSources out{code,source_group(answer)};
    const auto first=row.text.find_first_not_of(" \t");
    const auto text=first==std::string::npos ? std::string_view{} : std::string_view(row.text).substr(first);
    if (!text.empty() && text!="}" && text!="} else {" && text!="else {" && text!="do {" && text!="while (true) {") {
        const auto add=[&](Word ip) {
            const auto at=code.ops.find(ip);
            if (at==code.ops.end()) return;
            out.group.rvas.push_back(ip);
            const auto cat=at->second.ins.meta.category;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_CMOV || cat==ZYDIS_CATEGORY_SETCC) out.flags(at);
        };
        add(row.rva);
        for (auto ip:inputs) add(ip);
    }
    out.finish(row.text);
}

void map_expression_row(NativeAnswer &answer,const FunctionCode &code,std::string_view text,bool expression,
                        std::span<const NativeSourceMap> sources) {
    RowSources out{code,source_group(answer)};
    if (expression) {
        if (!sources.empty() && sources.front().ends.size()==1)
            out.group.rvas.insert(out.group.rvas.end(),sources.front().rvas.begin(),sources.front().rvas.end());
        else for (const auto &[ip,op]:code.ops)
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_NOP && op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64)
                out.group.rvas.push_back(ip);
    }
    out.finish(text);
}
} // namespace dfa::native
