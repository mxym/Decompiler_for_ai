#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <optional>

namespace dfa::native {
// Both directions project the same frozen normal edges. Include every
// component, including a closed cycle with no outward path. Return no
// answer if any transfer fails or exhausts its share of the budget.
enum class AbiDirection { Forward, Backward };
template<AbiDirection Direction,class Value,class Update>
bool abi_blocks(const FunctionCFG &cfg,unsigned count,unsigned budget,Update update) {
    if (!count || count>cfg.blocks.size() || !budget) return false;
    struct Row : AbiEquation<Row> {Value value{};};
    std::vector<Row> rows(count);
    Row all;
    all.dependencies.reserve(count);
    for (unsigned i=0;i<count;++i) {
        auto &row=rows[i];
        const auto edges=cfg.predecessors(i);
        if constexpr (Direction==AbiDirection::Forward) row.dependencies.reserve(edges.size());
        else row.users.reserve(edges.size());
        for (auto from:edges) {
            if (from>=count) return false;
            if constexpr (Direction==AbiDirection::Forward) row.depends(rows[from]);
            else rows[from].depends(row);
        }
        all.dependencies.push_back(&row);
    }
    // A bounded transfer pays for instructions in its own domain. Meet
    // and cycle costs have a separate limit, so representing a join no
    // longer takes away a previously affordable instruction.
    const auto limit=8ull*budget+3ull*cfg.parents.size()+2ull*count+1;
    AbiBudget graph{static_cast<unsigned>(std::min<std::uint64_t>(limit,UINT32_MAX))};
    bool valid=true;
    const auto apply=[&](Row &row) {
        if (&row==&all || !valid) return false;
        if (!graph.spend(static_cast<unsigned>(row.dependencies.size()))) return valid=false;
        const auto id=static_cast<unsigned>(&row-rows.data());
        const std::optional<bool> changed=update(id,row.value,row.dependencies,graph);
        if (!changed) return valid=false;
        return *changed;
    };
    return solve_abi(all,graph,apply) && valid;
}

// A row is reachable only after a real incoming state exists. A reached
// state in which every value is unknown participates in the meet. An
// additional entry can erase facts but cannot make a block reachable.
struct AbiNormalEntry {
    template<class State> void operator()(unsigned,State &) const {}
};
template<class State,class Transfer,class Enter=AbiNormalEntry>
bool abi_inputs(const FunctionCFG &cfg,unsigned start,unsigned count,State initial,
                unsigned budget,Transfer transfer,std::vector<std::optional<State>> *inputs=nullptr,
                Enter enter={}) {
    if (start>=count || count>cfg.blocks.size() || !budget) return false;
    using Slot=std::optional<State>;
    std::vector<Slot> before(count);
    const auto update=[&](unsigned id,Slot &after,const auto &sources,AbiBudget &work)->std::optional<bool> {
        auto &in=before[id];
        bool changed=false;
        if (id==start && !in) {
            in=initial;
            changed=true;
        }
        const auto weight=[](const State &state)->unsigned {
            if constexpr (requires {state.weight();}) return state.weight();
            else return 0;
        };
        for (const auto *src:sources) if (src->value) {
            if (!work.spend((in ? weight(*in) : 0)+weight(*src->value))) return {};
            if (!in) {
                in=src->value;
                changed=true;
            } else changed|=in->merge(*src->value);
        }
        if (!changed) return false;
        enter(id,*in);
        auto out=*in;
        if (!transfer(id,out)) return {};
        if (after) {
            if (!work.spend(weight(*after)+weight(out))) return {};
            return after->merge(out);
        }
        after=std::move(out);
        return true;
    };
    if (!abi_blocks<AbiDirection::Forward,Slot>(cfg,count,budget,update)) return false;
    if (inputs) *inputs=std::move(before);
    return true;
}
} // namespace dfa::native
