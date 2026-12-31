#pragma once
#include "local_expressions.hpp"
#include "../native_function.hpp"
#include "../native_function_cfg.hpp"
#include "../native_micro_ir.hpp"
#include <algorithm>

namespace dfa::native::ir {
inline bool plain_assignment(const BodyRow &row) {
    return row.op && row.count==1 && !row.compact_exit() &&
           !row.saved_input && !row.preview_input && !row.late_preview && !row.source_rows &&
           !row.projected_calls && row.region==RegionForm::None && !row.op->names &&
           !row.op->object_inputs[0] && !row.op->object_inputs[1] && !row.op->non_branch_entry &&
           !row.op->indirect_entry && !row.op->folded && !row.op->guard && !row.op->inline_guard &&
           !row.op->loop_latch;
}

// Sparse editing of the full body. No changes to compact answers or the CFG.
// Positions in the frozen CFG and indices in the presentation are distinct.
struct ValueProjection {
    using Index=unsigned;
    static constexpr auto missing=FunctionCFG::absent;
    const Image &image;
    const FunctionCode &code;
    const FunctionCFG &cfg;
    FunctionBody &body;
    std::span<const BodyRow> input;
    unsigned work;
    std::vector<Index> visible;
    std::vector<bool> erased,locked;
    std::map<Index,std::string> replacements;
    std::uint32_t entry;

    ValueProjection(const Image &im,const FunctionCode &fn,const FunctionCFG &graph,FunctionBody &plan,
                    const auto &available)
        : image(im),code(fn),cfg(graph),body(plan),
          input(plan.ordered_rows.empty()?plan.rows:plan.ordered_rows),
          work(static_cast<unsigned>(std::min<std::size_t>(CopyBudget::max_steps,
                                      cfg.instructions.size()*CopyBudget::per_instruction))),
          visible(cfg.instructions.size(),missing),erased(input.size()),locked(input.size()),
          entry(cfg.instructions.front().ip) {
        for (Index i=0;i<input.size();++i) {
            const auto &r=input[i];
            if (!available(r) || fn.transfers.contains(r.rva)) continue;
            const auto p=cfg.index_at(r.rva);
            if (p!=missing && &fn.ops.at(r.rva)==r.op) visible[p]=i;
        }
    }
    MicroOp decode(Index p) const {
        const auto ip=cfg.instructions[p].ip;
        return micro_op(image,code,ip,code.ops.at(ip));
    }
    bool may_erase(Index i) const {
        const auto &op=*input[i].op;
        return !locked[i] && !op.incoming && !op.guard_end && !op.loop_head &&
               !code.intersects_dispatch(input[i].rva,std::uint64_t(input[i].rva)+op.ins.length);
    }
    void absorb(Index removed,Index kept,std::string text={}) {
        erased[removed]=locked[removed]=locked[kept]=true;
        body.ordered_inputs[input[kept].rva].push_back(input[removed].rva);
        if (!text.empty()) replacements.emplace(kept,std::move(text));
    }

    // Charge every visit including repeated joins. Require every successor
    // to terminate the proof. Cycles fail at the same finite horizon.
    enum class Result { Continue, Done, Reject };
    template<class Step> bool after(Index pos,Step step) {
        unsigned remaining=CopyBudget::path_steps;
        return walk(pos,remaining,step);
    }
    template<class Step> bool walk(Index pos,unsigned &remaining,Step &step) {
        const auto &block=cfg.blocks[cfg.owner[pos]];
        for (auto i=pos+1;i<=block.last;++i) {
            if (!remaining || !work) return false;
            --work; --remaining;
            const auto r=step(i);
            if (r!=Result::Continue) return r==Result::Done;
        }
        if (block.exit!=FunctionCFG::Exit::None || cfg.instructions[block.last].flow==Flow::IndirectJump)
            return false;
        bool ok=true,any=false;
        cfg.successors(cfg.owner[pos],[&](unsigned next) {
            if (!ok || !remaining || !work) {ok=false;return;}
            any=true;
            --remaining; --work;
            const auto p=cfg.blocks[next].first;
            const auto r=step(p);
            ok=r==Result::Done || (r==Result::Continue && walk(p,remaining,step));
        });
        return ok && any;
    }

    void finish() {
        if (replacements.empty() && std::ranges::find(erased,true)==erased.end()) return;
        std::vector<BodyRow> rows;
        rows.reserve(input.size());
        for (Index i=0;i<input.size();++i) {
            if (erased[i]) continue;
            auto &row=rows.emplace_back(input[i]);
            if ((row.conditional() || row.kind==BodyRowKind::Select) && body.ordered_operands.contains(row.rva))
                row.text.clear();
            if (auto it=replacements.find(i);it!=replacements.end()) {
                row.kind=BodyRowKind::Expression;
                row.compact_count=1;
                row.text=std::move(it->second);
            }
        }
        body.ordered_rows=std::move(rows);
    }
};
} // namespace dfa::native::ir
