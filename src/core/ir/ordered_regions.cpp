#include "value_runs.hpp"
#include "../native_function_cfg.hpp"
#include "../display/native_display.hpp"
#include "../cfg/structured_regions.hpp"

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;
using U32=std::uint32_t;

bool marker(const BodyRow &r) {
    return r.kind==Kind::Text && r.text.starts_with('L') && r.text=="L"+hex_rva(r.rva)+":";
}

// The taken edge must be the only physical entrance. In particular,
// adjacency of labels in the listing says nothing about fall-through.
bool unique_exit(const FunctionCFG &cfg,const BodyRow &gate,const BodyRow &exit) {
    const auto dest=cfg.index_at(exit.rva);
    const auto head=cfg.index_at(gate.rva);
    if (dest==FunctionCFG::absent || head==FunctionCFG::absent || dest==0 ||
        cfg.external(cfg.owner[dest]) || cfg.call_entry(cfg.owner[dest],cfg.instructions.front().ip) ||
        cfg.owner[dest]==cfg.owner[head]) return false;
    const auto &to=cfg.blocks[cfg.owner[dest]],&from=cfg.blocks[cfg.owner[head]];
    const auto incoming=cfg.predecessors(cfg.owner[dest]);
    const auto n=exit.kind==Kind::CallSetup ? unsigned(exit.count) : 0u;
    return to.first==dest && to.last==dest+n && incoming.size()==1 &&
        from.taken==cfg.owner[dest] && from.fall!=from.taken &&
        cfg.instructions[from.last].flow==Flow::Conditional;
}

// Inline only one total exit, leaving the original condition and its
// physical source list intact. Never copy a returning call onto a path.
void terminal_arms(const Image &im,const FunctionCode &code,FunctionBody &body,
                   std::vector<BodyRow> &rows,std::vector<bool> &removed,const RowText &render) {
    if (!code.local_branches_known() || !code.partial.empty() ||
        !code.jumps.empty() || !code.local_dispatch_closed() || body.split_entry) return;
    std::map<U32,std::size_t> owners;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &r=rows[i];
        if (!r.conditional() || r.kind==Kind::ShortAssembly || r.region!=RegionForm::None ||
            !r.op->direct || !r.op->destination || r.op->pair!=FunctionOp::Single ||
            r.op->inline_guard || r.op->guard || r.op->loop_latch ||
            r.op->destination->incoming!=1 || r.op->destination->non_branch_entry ||
            r.op->destination->indirect_entry) continue;
        owners.emplace(*r.op->direct,i);
    }
    if (owners.empty()) return;
    for (std::size_t i=1;i+1<rows.size();++i) {
        auto &m=rows[i],&exit=rows[i+1];
        if (!marker(m) || m.indented || exit.rva!=m.rva || exit.indented ||
            (exit.kind!=Kind::Statement && exit.kind!=Kind::ForwardCall && exit.kind!=Kind::CallSetup) ||
            !exit.op || (exit.kind!=Kind::CallSetup && exit.count!=1) || exit.saved_input ||
            exit.late_preview || exit.preview_input || exit.op->names || exit.projected_calls ||
            exit.region!=RegionForm::None || code.transfers.contains(m.rva) ||
            body.ordered_inputs.contains(m.rva)) continue;
        const auto &op=*exit.op;
        const bool tail=op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.direct && !op.destination &&
            op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && op.ins.raw.imm[0].is_relative &&
            !op.ins.raw.prefix_count;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_RET &&
            !(op.ins.mnemonic==ZYDIS_MNEMONIC_CALL && op.direct && op.no_return) && !tail) continue;
        const auto it=owners.find(m.rva);
        if (it==owners.end() || it->second>=i ||
            &code.ops.at(m.rva)!=rows[it->second].op->destination) continue;
        auto &gate=rows[it->second];
        const auto &cfg=function_cfg(im,code);
        if (!unique_exit(cfg,gate,exit)) continue;
        const auto &block=cfg.blocks[cfg.owner[cfg.index_at(exit.rva)]];
        const auto &last=cfg.instructions[block.last];
        if (&code.ops.at(last.ip)!=exit.op || code.intersects_dispatch(m.rva,std::uint64_t(last.ip)+last.length) ||
            !display::operand_preview(im,last.ip,op).empty() ||
            (tail && (last.flow!=Flow::Jump || last.target!=*op.direct || cfg.index_at(last.target)!=FunctionCFG::absent)))
            continue;
        // A call can enter a protected range even if no exception
        // destination is in this block. Leave such calls in place.
        if (cfg.exceptions && op.no_return && !cfg.exceptions->edges.empty()) continue;
        auto test=render(gate);
        const auto end="goto L"+hex_rva(m.rva)+";";
        const auto action=render(exit);
        if (!test.ends_with(end) || action.empty() || action.find('\n')!=action.npos ||
            (tail && !action.starts_with("jump_to(")) ||
            (op.no_return && action.find("noreturn")==action.npos)) continue;
        test.replace(test.size()-end.size(),end.size(),action);
        gate.text=std::move(test);
        gate.compact=false;
        auto &sources=body.ordered_inputs[gate.rva];
        for (auto n=block.first;n<=block.last;++n) sources.push_back(cfg.instructions[n].ip);
        removed[i]=removed[i+1]=true;
        ++i;
    }
}
}

// Flatten an already structured, single-call arm. No change in targets,
// argument evaluation or position relative to a neighbouring ELSE.
static void guard_calls(const Image &im,const FunctionCode &code,FunctionBody &body,
                        std::vector<BodyRow> &rows,std::vector<bool> &removed,const RowText &render) {
    for (std::size_t i=0;i+2<rows.size();++i) {
        auto &gate=rows[i];
        const auto &call=rows[i+1],&end=rows[i+2];
        if (removed[i] || removed[i+1] || removed[i+2] || !gate.conditional() ||
            gate.kind==Kind::ShortAssembly || gate.op->inline_guard ||
            !(gate.region==RegionForm::If || (gate.region==RegionForm::None && gate.op->guard)) ||
            end.kind!=Kind::Text || end.text!="}" || end.indented!=gate.indented ||
            (end.source_rows && !body.ordered_control_sources.empty()) ||
            call.indented!=gate.indented+1 || call.saved_input || call.late_preview || call.preview_input ||
            !call.op || call.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL || call.op->incoming ||
            call.op->indirect_entry || call.op->non_branch_entry || call.projected_calls ||
            (call.kind!=Kind::CallSetup && call.kind!=Kind::ForwardCall && call.kind!=Kind::Statement) ||
            body.ordered_inputs.contains(call.rva) || code.transfers.contains(call.rva) ||
            (i+3<rows.size() && rows[i+3].kind==Kind::Text && rows[i+3].text.starts_with("else"))) continue;
        const auto site=code.ops.find(call.rva);
        if (site==code.ops.end() || site->second.incoming) continue;
        auto pc=site;
        for (auto n=call.kind==Kind::CallSetup ? unsigned(call.count) : 0u;n && pc!=code.ops.end();--n) ++pc;
        if (pc==code.ops.end() || &pc->second!=call.op ||
            !display::operand_preview(im,pc->first,*call.op).empty()) continue;
        auto test=render(gate);
        const auto action=render(call);
        if (!test.starts_with("if (") || !test.ends_with(") {") ||
            !action.starts_with("call(") || action.find('\n')!=action.npos) continue;
        test.pop_back();
        gate.text=std::move(test)+action;
        gate.compact=false;
        auto &origins=body.ordered_inputs[gate.rva];
        for (auto it=site;it!=std::next(pc);++it) origins.push_back(it->first);
        removed[i+1]=removed[i+2]=true;
        i+=2;
    }
}

void ordered_regions(const Image &im,const FunctionCode &code,FunctionBody &body,const RowText &render) {
    if (!code.has_targets || im.legacy_text || im.project || im.is_macho() || code.apx || code.overlap ||
        code.fragment || code.windowed || code.resume_rva || code.ops.size()>RunBudget::instructions) return;
    const auto &input=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    if (std::ranges::none_of(input,[](const BodyRow &r) {return marker(r) || r.conditional();})) return;
    const bool scheduled=schedule_detail::order_structured_regions(im,code,body,render);
    if (body.ordered_rows.empty()) body.ordered_rows=body.rows;
    auto &rows=body.ordered_rows;
    std::vector<bool> removed(rows.size());
    if (!scheduled) terminal_arms(im,code,body,rows,removed,render);
    guarded_values(im,code,body,removed);
    guard_calls(im,code,body,rows,removed,render);
    // This is layout only. A label and its action share one RVA and
    // one page slot. Never attach it across a boundary or a case table.
    for (std::size_t i=0;i+1<rows.size();++i) {
        auto &label=rows[i],&next=rows[i+1];
        if (!removed[i] && !removed[i+1] && marker(label) && !label.source_rows && label.count &&
            label.rva==next.rva && label.indented==next.indented &&
            next.kind!=Kind::Text && next.kind!=Kind::SwitchPage && next.count) {
            removed[i]=true;
            next.ordered_label=true;
        }
    }
    std::size_t kept=0;
    for (std::size_t i=0;i<rows.size();++i) if (!removed[i]) {
        if (kept!=i) rows[kept]=std::move(rows[i]);
        ++kept;
    }
    rows.resize(kept);
}
} // namespace dfa::native::ir
