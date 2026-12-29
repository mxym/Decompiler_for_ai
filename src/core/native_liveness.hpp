#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <array>
#include <unordered_map>

namespace dfa::native {

// Before an overwrite, an input bit is observable if this block reads it
// or a reachable successor observes it. Use the same equations for GPR
// bits and low vector lanes. Only visit blocks reached by a live bit.
template<class Mask,class Row> struct LiveMask : AbiEquation<Row> {
    Mask live,observed=0;
    explicit LiveMask(Mask mask) : live(mask) {}
    void apply(Mask reads,Mask replaced) {
        observed|=live&reads;
        live&=~(reads|replaced);
    }
    void unknown() { observed|=live; live=0; }
};

template<class Mask> struct LiveInput : LiveMask<Mask,LiveInput<Mask>> {
    explicit LiveInput(Mask mask) : LiveMask<Mask,LiveInput>(mask) {}
    static bool update(LiveInput &row) {
        const auto old=row.observed;
        for (const auto *child:row.dependencies) row.observed|=row.live&child->observed;
        return old!=row.observed;
    }
};

// Absence of a read is weaker than a guaranteed overwrite. A loop
// with no overwrite cannot prove the latter, nor can an unknown exit.
// Retain a separate result for each remaining conditional depth so a
// shared suffix need not be scanned once for every incoming path.
template<class Mask,unsigned Forks> struct KilledInput : LiveMask<Mask,KilledInput<Mask,Forks>> {
    explicit KilledInput(Mask mask) : LiveMask<Mask,KilledInput>(mask) {}
    std::array<Mask,Forks+1> killed{};
    bool conditional=false;
    static bool update(KilledInput &row) {
        if (!row.live || row.dependencies.empty()) return false;
        bool changed=false;
        for (unsigned i=row.conditional;i<=Forks;++i) {
            Mask proved=row.live;
            for (const auto *child:row.dependencies) proved&=child->killed[i-row.conditional];
            if (proved&~row.killed[i]) {
                row.killed[i]|=proved;
                changed=true;
            }
        }
        return changed;
    }
};

// The initial suffix is a distinct equation so a backedge into this
// block still sees its prefix. A local kill needs no graph allocation.
template<class Row,class Transfer>
bool solve_liveness(const FunctionCFG &cfg,unsigned at,Row &root,AbiBudget &steps,
                    AbiBudget &graph,Transfer transfer) {
    if (at>=cfg.owner.size()) return false;
    const auto mask=root.live;
    constexpr bool must=requires(Row &r){r.killed;};
    const auto scan=[&](Row &row,unsigned block,unsigned first) {
        const auto &b=cfg.blocks[block];
        for (unsigned i=first;i<=b.last && row.live;++i) {
            if (!steps.spend()) {
                if constexpr (!must) return false;
                row.unknown();
                break;
            }
            transfer(row,i,steps.remaining);
        }
        if (row.live && b.exit!=FunctionCFG::Exit::None && b.exit!=FunctionCFG::Exit::Stop) row.unknown();
        if constexpr (must) row.killed.fill(mask&~(row.live|row.observed));
        return true;
    };
    const auto start=cfg.owner[at];
    if (!scan(root,start,at) || (!must && root.observed)) return false;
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
    return solve_abi(root,graph,Row::update);
}

template<class Mask,class Transfer>
bool unused_bits(const FunctionCFG &cfg,unsigned at,Mask mask,AbiBudget &steps,
                 AbiBudget &graph,Transfer transfer) {
    LiveInput<Mask> root(mask);
    return solve_liveness(cfg,at,root,steps,graph,transfer) && !root.observed;
}
} // namespace dfa::native
