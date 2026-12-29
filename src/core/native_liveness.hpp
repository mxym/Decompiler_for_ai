#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <unordered_map>

namespace dfa::native {

// Before an overwrite, an input bit is observable if this block reads it
// or a reachable successor observes it. Use the same equations for GPR
// bits and low vector lanes. Only visit blocks reached by a live bit.
template<class Mask> struct LiveInput : AbiEquation<LiveInput<Mask>> {
    Mask live,observed=0;
    explicit LiveInput(Mask mask) : live(mask) {}
    void apply(Mask reads,Mask replaced) {
        observed|=live&reads;
        live&=~(reads|replaced);
    }
    void unknown() { observed|=live; live=0; }
    static bool update(LiveInput &row) {
        const auto old=row.observed;
        for (const auto *child:row.dependencies) row.observed|=row.live&child->observed;
        return old!=row.observed;
    }
};

// The initial suffix is a distinct equation so a backedge into this
// block still sees its prefix. A local kill needs no graph allocation.
template<class Mask,class Transfer>
bool unused_bits(const FunctionCFG &cfg,unsigned at,Mask mask,AbiBudget &steps,
                 AbiBudget &graph,Transfer transfer) {
    if (at>=cfg.owner.size()) return false;
    using Row=LiveInput<Mask>;
    const auto scan=[&](Row &row,unsigned block,unsigned first) {
        const auto &b=cfg.blocks[block];
        for (unsigned i=first;i<=b.last && row.live;++i) {
            if (!steps.spend()) return false;
            transfer(row,i,steps.remaining);
        }
        if (row.live && b.exit!=FunctionCFG::Exit::None && b.exit!=FunctionCFG::Exit::Stop) row.unknown();
        return true;
    };
    const auto start=cfg.owner[at];
    Row root(mask);
    if (!scan(root,start,at) || root.observed) return false;
    if (!root.live || cfg.blocks[start].exit==FunctionCFG::Exit::Stop) return true;

    std::unordered_map<unsigned,Row> inputs;
    std::vector<unsigned> todo;
    const auto expand=[&](Row &row,unsigned block) {
        if (!row.live || cfg.blocks[block].exit==FunctionCFG::Exit::Stop) return true;
        bool valid=true;
        cfg.successors(block,[&](unsigned dest){
            if (!valid) return;
            if (!graph.spend()) {valid=false;return;}
            auto [it,fresh]=inputs.try_emplace(dest,mask);
            if (fresh) todo.push_back(dest);
            row.depends(it->second);
        });
        return valid && !row.dependencies.empty();
    };
    if (!expand(root,start)) return false;
    for (std::size_t j=0;j<todo.size();++j) {
        const auto id=todo[j];
        auto &row=inputs.find(id)->second;
        if (!scan(row,id,cfg.blocks[id].first) || !expand(row,id)) return false;
    }
    return solve_abi(root,graph,Row::update) && !root.observed;
}
} // namespace dfa::native
