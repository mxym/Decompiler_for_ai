#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <array>
#include <optional>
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
    static bool update(Row &row) {
        const auto old=row.observed;
        bool changed=false;
        for (const auto *child:row.dependencies) {
            row.observed|=row.live&child->observed;
            if constexpr (requires { row.unresolved; }) {
                const auto extra=row.live&child->unresolved;
                changed|=bool(extra&~row.unresolved);
                row.unresolved|=extra;
            }
        }
        return changed || old!=row.observed;
    }
};

template<class Mask> struct LiveInput : LiveMask<Mask,LiveInput<Mask>> {
    explicit LiveInput(Mask mask) : LiveMask<Mask,LiveInput>(mask) {}
};

// A positive use needs a witnessed read on some continuation. An
// opaque exit cannot supply that witness or prove a slot unused.
template<class Mask> struct ObservedInput : LiveMask<Mask,ObservedInput<Mask>> {
    Mask unresolved=0;
    explicit ObservedInput(Mask mask) : LiveMask<Mask,ObservedInput>(mask) {}
    void unknown() { unresolved|=this->live; this->live=0; }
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

// The use has its own partial block. A subsequent demand for the
// same block sees it in full. Only allocate rows for demanded edges.
// The projection supplies forward uses or backward reaching writes.
template<class Position,class Row,class Transfer,class Hash=std::hash<Position>>
bool solve_live_rows(const Position &start,Row &root,AbiBudget &graph,Transfer transfer,Hash hash={}) {
    const auto mask=root.live;
    using Map=std::unordered_map<Position,Row,Hash>;
    std::optional<Map> inputs;
    std::vector<typename Map::value_type *> todo;
    const auto visit=[&](Row &row,const Position &at,bool first) {
        bool valid=true;
        const auto depend=[&]<class Cover=std::nullptr_t>(const Position &id,Cover cover=nullptr) {
            if (!valid || !graph.spend()) return valid=false;
            if (!inputs) inputs.emplace(0,hash);
            // A stronger demand is still an edge, never a provisional
            // result. Cycles and failed producers participate as usual.
            if constexpr (!std::is_same_v<Cover,std::nullptr_t>) {
                auto *prior=cover([&](const Position &key) -> Row * {
                    const auto it=inputs->find(key);
                    return it==inputs->end() ? nullptr : &it->second;
                });
                if (prior) { row.depends(*prior); return true; }
            }
            auto [it,fresh]=inputs->try_emplace(id,mask);
            if (fresh) todo.push_back(&*it);
            row.depends(it->second);
            return true;
        };
        return transfer(row,at,first,depend) && valid;
    };
    if (!visit(root,start,true)) return false;
    if (todo.empty()) return true;
    for (std::size_t j=0;j<todo.size();++j) {
        // Rehash invalidates iterators but leaves the pointed-to rows stable.
        auto &[id,row]=*todo[j];
        if (!visit(row,id,false)) return false;
    }
    return solve_abi(root,graph,Row::update);
}

template<class Row,class Transfer>
bool solve_liveness(const FunctionCFG &cfg,unsigned at,Row &root,AbiBudget &steps,
                    AbiBudget &graph,Transfer transfer) {
    if (at>=cfg.owner.size()) return false;
    const auto mask=root.live;
    constexpr bool must=requires(Row &r){r.killed;};
    constexpr bool collect=requires(Row &r){r.unresolved;};
    return solve_live_rows(cfg.owner[at],root,graph,[&](Row &row,unsigned block,bool first,auto depend) {
        const auto &b=cfg.blocks[block];
        for (unsigned i=first ? at : b.first;i<=b.last && row.live;++i) {
            if (!steps.spend()) {
                if constexpr (!must && !collect) return false;
                row.unknown();
                break;
            }
            transfer(row,i,steps.remaining);
        }
        if (row.live && b.exit!=FunctionCFG::Exit::None && b.exit!=FunctionCFG::Exit::Stop) row.unknown();
        if constexpr (must) row.killed.fill(mask&~(row.live|row.observed));
        if (first && !must && !collect && row.observed) return false;
        if (!row.live || b.exit==FunctionCFG::Exit::Stop) return true;
        cfg.successors(block,depend);
        return !row.dependencies.empty();
    });
}

template<class Mask,class Transfer>
bool unused_bits(const FunctionCFG &cfg,unsigned at,Mask mask,AbiBudget &steps,
                 AbiBudget &graph,Transfer transfer) {
    LiveInput<Mask> root(mask);
    return solve_liveness(cfg,at,root,steps,graph,transfer) && !root.observed;
}
} // namespace dfa::native
