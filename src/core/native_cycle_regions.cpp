#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include <algorithm>
#include <charconv>
#include <unordered_map>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using Form=RegionForm;
using Site=std::uint32_t;
using Index=std::size_t;
using Row=BodyRow;
constexpr Index absent=SIZE_MAX;

bool marker(const Row &r) {
    return r.kind==Kind::Text && r.text.starts_with('L') && r.text.ends_with(':');
}

// The scheduler keeps a typed condition but may synthesize a plain goto
// for the fallthrough arm. Accept only its exact local-label grammar.
// Project text, user labels and partial functions never reach this pass.
std::optional<Site> jump_text(const Row &r) {
    if (r.kind!=Kind::Text || !r.text.starts_with("goto L")) return {};
    Site pc=0;
    const auto end=r.text.data()+r.text.size();
    auto [p,ec]=std::from_chars(r.text.data()+6,end,pc,16);
    if (ec!=std::errc{} || p!=end) return {};
    return pc;
}

struct Label {
    Index pos=absent,first=absent,last=0;
    unsigned uses=0;
    void use(Index i) {
        first=std::min(i,first);
        last=std::max(i,last);
        ++uses;
    }
};

// Use the owner's closed graph to exclude any switch arm that can reach
// a cycle, and any cycle that can reach a dispatch or enter one of its arms.
// The kept rows may have been scheduled or folded; their text cannot prove
// the absence of an incoming edge from the suppressed part of an arm.
struct DispatchIsolation {
    std::vector<Site> excluded;
    std::vector<std::pair<Site,unsigned>> entries;
    std::unordered_map<const FunctionOp *,Site> physical;

    bool collect(const Image &image,const FunctionCode &code) {
        if (!code.local_dispatch_closed() || code.switch_limited || code.separate_cleanup ||
            code.ops.empty()) return false;
        const auto &cfg=function_cfg(image,code);
        if (!cfg.linked_tables(code) || cfg.has_extra_entry(code.ops.begin()->first) ||
            std::ranges::any_of(cfg.blocks,[](const auto &block){
                return block.exit==FunctionCFG::Exit::Unresolved;
            })) return false;
        std::vector<unsigned> seeds;
        std::vector<bool> root(cfg.blocks.size());
        const auto seed=[&](Site ip) {
            const auto block=cfg.block_at(ip);
            if (block==FunctionCFG::absent) return false;
            if (!root[block]) {
                root[block]=true;
                seeds.push_back(block);
            }
            return true;
        };
        for (const auto &[ip,table]:code.switches) {
            if (!table.closed_cases() || !seed(ip) ||
                (table.otherwise && !seed(*table.otherwise))) return false;
            bool complete=true;
            table.each_transfer([&](auto target,unsigned){complete&=seed(target);});
            if (!complete) return false;
        }
        const auto visit=[&](bool reverse) {
            auto seen=root;
            auto work=seeds;
            for (Index i=0;i<work.size();++i) {
                const auto add=[&](unsigned block) {
                    if (seen[block]) return;
                    seen[block]=true;
                    work.push_back(block);
                };
                if (reverse) for (auto block:cfg.predecessors(work[i])) add(block);
                else cfg.successors(work[i],add);
            }
            return seen;
        };
        const auto from=visit(false),to=visit(true);
        physical.reserve(code.ops.size());
        Index index=0;
        for (const auto &[ip,op]:code.ops) {
            const auto block=cfg.owner[index++];
            if (from[block] || to[block] || op.remote_label) excluded.push_back(ip);
            if (op.incoming) entries.emplace_back(ip,op.incoming);
            physical.emplace(&op,ip);
        }
        return true;
    }

    bool extend(const Row &row,Site &low,Site &high) const {
        const auto op=row.op ? physical.find(row.op) : physical.end();
        if (row.op && op==physical.end()) return false;
        const auto ip=row.op ? op->second : row.rva;
        low=std::min({low,row.rva,ip});
        high=std::max({high,row.rva,ip});
        return true;
    }

    bool contains(Site low,Site high) const {
        const auto pc=std::ranges::lower_bound(excluded,low);
        return pc!=excluded.end() && *pc<=high;
    }

    bool visible(const std::unordered_map<Site,Label> &labels,Site low,Site high,
                 Index begin,Index end,Index &budget) const {
        for (auto it=std::ranges::lower_bound(entries,low,{},&std::pair<Site,unsigned>::first);
             it!=entries.end() && it->first<=high;++it) {
            if (!budget) return false;
            --budget;
            const auto label=labels.find(it->first);
            if (label==labels.end() || label->second.pos<begin || label->second.pos>end ||
                label->second.uses!=it->second) return false;
        }
        return true;
    }
};

struct Edge {
    std::optional<Site> target;
    bool inverse=false;
};

Edge branch(FunctionBody &body,const Row &r,bool compact) {
    if (compact && r.has_action()) {
        if (r.region!=Form::Taken && r.region!=Form::If) return {};
        return {jump_text(body.compact_at(r.inline_action-1)),r.region==Form::If};
    }
    if (r.kind==Kind::Text) return {jump_text(r)};
    if (!r.op || !r.op->destination || r.region!=Form::None ||
        (compact && r.compact_exit()) || r.op->guard || r.op->loop_latch || r.op->inline_guard) return {};
    if (r.conditional() || (r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP))
        return {r.op->direct};
    return {};
}

Row structured(Row r,Form form) {
    r.structure(form);
    r.text.clear();
    r.inline_action=0;
    return r;
}

// For a cycle with lateral entries, split the latch test off the back
// edge. Leave every secondary entry at its own label *inside* the do
// block. A goto into the body skips the prefix only on that iteration.
// No instructions (especially reads or calls) are cloned or reordered.
template<class At>
std::vector<Row> cycles(const FunctionCode &code,FunctionBody &body,std::span<const Site> effects,
                        const DispatchIsolation *isolation,Index n,bool compact,At at) {
    std::unordered_map<Site,Label> labels;
    std::vector<Edge> edges;
    edges.reserve(n);
    auto label=[&](const Row &r){return marker(r) || (compact && r.compact_label);};
    for (Index i=0;i<n;++i) {
        const auto &r=at(i);
        if (label(r)) {
            auto &node=labels[r.rva];
            if (node.pos!=absent) return {};
            node.pos=i;
        }
        auto &edge=edges.emplace_back(branch(body,r,compact));
        if (edge.target) labels[*edge.target].use(i);
    }
    std::vector<Row> out;
    Index copied=0,budget=n*3;
    for (Index i=0;i<n;++i) {
        const auto &back=edges[i];
        const auto &test=at(i);
        if (!back.target || label(test) || (test.op && test.op->non_branch_entry)) continue;
        const bool unconditional=(test.kind==Kind::Statement && test.op &&
            test.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP) || (compact && test.kind==Kind::Text);
        if (!unconditional && !test.conditional()) continue;
        const auto &head=labels.at(*back.target);
        const auto begin=head.pos;
        if (begin>=i || begin<copied || i-begin>budget || i-begin<2) continue;
        const auto depth=at(begin).indented;
        if (depth>=7) continue;
        budget-=i-begin;
        // A terminal if { ... goto head } can occur when a privately
        // entered suffix lies after the normal return. Its empty opposite
        // arm exits the cycle. Require the exact outer closing brace.
        Index gate=absent;
        if (test.indented!=depth) {
            if (!unconditional || !compact || test.indented!=depth+1 || i+1>=n ||
                at(i+1).kind!=Kind::Text || at(i+1).text!="}" || at(i+1).indented!=depth) continue;
            gate=i-1;
            while (gate>begin && at(gate).indented==depth+1) --gate;
            const auto &open=at(gate);
            if (open.indented!=depth || !open.conditional() || open.has_action() || label(open) ||
                (open.region!=Form::Taken && open.region!=Form::If &&
                 !(open.region==Form::None && open.op->guard && !open.op->inline_guard))) continue;
        }
        bool entered=false,valid=true;
        Site low=test.rva,high=test.rva;
        if (isolation && !isolation->extend(test,low,high)) continue;
        // A jump after a return may be a separate entry stub. Check a
        // forward path from the proposed header to this exact latch.
        std::vector<bool> live(i-begin+1);
        live.front()=true;
        for (auto j=begin;j<i;++j) {
            const auto &r=at(j);
            low=std::min(low,r.rva);
            high=std::max(high,r.rva);
            if ((isolation && !isolation->extend(r,low,high)) ||
                r.indented!=depth+unsigned(j>gate) || r.kind==Kind::SwitchPage || r.kind==Kind::CaseUpdate ||
                (r.op && (r.op->loop_head || r.op->loop_latch || r.op->non_branch_entry ||
                          (j!=gate && r.op->guard && !r.op->inline_guard && !(compact && r.has_action()))))) {
                valid=false; break;
            }
            if (live[j-begin]) {
                const auto &edge=edges[j];
                if (edge.target) {
                    const auto jump=labels.at(*edge.target).pos;
                    if (jump>j && jump<=i) live[jump-begin]=true;
                }
                const bool stop=!r.conditional() && (edge.target || r.kind==Kind::ReturnValue ||
                    r.kind==Kind::FloatReturn || (r.op && (r.op->no_return ||
                        r.op->ins.meta.category==ZYDIS_CATEGORY_RET ||
                        r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)));
                if (!stop) live[j+1-begin]=true;
            }
            if (j==gate) continue;
            if (label(r) && r.rva!=*back.target) {
                const auto &l=labels.at(r.rva);
                entered|=l.uses && (l.first<begin || l.last>i);
            }
            // Never capture transfers or delimiters belonging to a
            // surrounding loop. Inline local exits (ret) are unaffected.
            if (r.kind==Kind::Text && !marker(r) && !jump_text(r) &&
                !r.text.starts_with("/*") && r.text!="nop") {valid=false; break;}
            if (compact && r.has_action()) {
                const auto &a=body.compact_at(r.inline_action-1);
                if ((isolation && !isolation->extend(a,low,high)) ||
                    (a.kind==Kind::Text && !jump_text(a) &&
                     !a.text.starts_with("return ") && a.text!="ret")) {valid=false;break;}
            } else if (r.region!=Form::None && !(compact && r.compact_exit() && r.conditional())) {
                valid=false;break;
            }
        }
        if (!valid || !entered || !live.back()) continue;
        if (isolation && (code.intersects_dispatch(low,std::uint64_t(high)+1) ||
            isolation->contains(low,high) || !isolation->visible(labels,low,high,begin,i,budget))) continue;
        const auto effect=std::lower_bound(effects.begin(),effects.end(),low);
        if (effect!=effects.end() && *effect<=high) continue;
        if (out.empty()) out.reserve(n+2);
        for (;copied<begin;++copied) out.push_back(at(copied));
        out.push_back({.rva=*back.target,.kind=Kind::Text,.indented=depth,.op=nullptr,.text="do {"});
        const auto done=i+1<n && label(at(i+1)) && at(i+1).indented==depth ?
                        std::optional<Site>{at(i+1).rva} : std::nullopt;
        unsigned breaks=0;
        for (auto j=begin;j<i;++j) {
            auto row=at(j);
            if (j==begin && head.uses==1) {
                if (marker(row)) continue;
                row.compact_label=false;
                row.text.clear();
            }
            if (j<=gate) ++row.indented;
            if (j==gate) {
                const auto form=row.region==Form::Taken ? Form::BreakUnless : Form::BreakIf;
                row=structured(std::move(row),form);
            } else if (done && edges[j].target==done && row.conditional()) {
                ++breaks;
                row=structured(std::move(row),edges[j].inverse ? Form::BreakUnless : Form::BreakIf);
            }
            out.push_back(std::move(row));
        }
        if (unconditional)
            out.push_back({.rva=test.rva,.kind=Kind::Text,.indented=depth,.op=nullptr,
                           .text=compact ? "} while (true)" : "} while (true);"});
        else out.push_back(structured(test,back.inverse ? Form::LatchUnless : Form::Latch));
        copied=i+1+(gate!=absent);
        // Breaks now fall through to the same exit. Remove an orphan
        // layout label only when no other path can still reference it.
        if (done && marker(at(i+1))) {
            const auto &exit=labels.at(*done);
            const auto physical=code.ops.find(*done);
            if (breaks && exit.uses==breaks &&
                (!isolation || (physical!=code.ops.end() && physical->second.incoming==breaks))) ++copied;
        }
    }
    if (!out.empty()) for (;copied<n;++copied) out.push_back(at(copied));
    return out;
}
} // namespace

void structure_cycles(const Image &image,const FunctionCode &code,FunctionBody &body,bool compact) {
    if (!code.back_edge || image.project || code.fragment || code.overlap || !code.partial.empty() ||
        code.windowed || code.resume_rva || body.split_entry || code.cfg_eh ||
        !code.jumps.empty() || !code.transfers.empty()) return;
    const auto size=body.view_size(compact);
    if (size<5 || size>8192) return;
    std::optional<DispatchIsolation> isolation;
    if (!code.switches.empty() && (image.is_macho() || !isolation.emplace().collect(image,code))) return;
    // Keep externally addressable loads, stores and call actions in
    // the existing layout. A lateral entry must still be able to name
    // the exact memory operation, including after compact projection.
    std::vector<Site> effects;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || op.non_branch_entry) {
            effects.push_back(ip);
            continue;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (op.ops[i].type==ZYDIS_OPERAND_TYPE_MEMORY) {effects.push_back(ip);break;}
    }
    auto rows=cycles(code,body,effects,isolation ? &*isolation : nullptr,size,compact,[&](Index i)->const Row &{
        return body.view_at(compact,i);
    });
    if (rows.empty()) return;
    if (!compact) {
        body.ordered_rows=std::move(rows);
        return;
    }
    body.compact_rows.clear();
    body.compact_rows.reserve(rows.size());
    for (auto &r:rows) {
        body.compact_rows.push_back(body.rows.size()+body.alternatives.size());
        body.alternatives.push_back(std::move(r));
    }
    body.prefer_assembly=false;
}
} // namespace dfa::native
