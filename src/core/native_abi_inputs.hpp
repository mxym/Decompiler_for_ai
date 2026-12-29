#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <optional>

namespace dfa::native {
// A row is reachable only after a real incoming state exists. A reached
// state in which every value is unknown participates in the meet. Graph
// arcs come exclusively from the frozen normal predecessor relation.
template<class State,class Transfer>
bool abi_inputs(const FunctionCFG &cfg,unsigned start,unsigned count,State initial,
                unsigned budget,Transfer transfer,std::vector<std::optional<State>> *inputs=nullptr) {
    if (start>=count || count>cfg.blocks.size() || !budget) return false;
    struct Row : AbiEquation<Row> {
        std::optional<State> after;
    };
    // Include non-returning cycles in the solve. No uncovered component
    // may supply a provisional answer, even when it has no outward edge.
    std::vector<Row> rows(count);
    Row all;
    all.dependencies.reserve(count);
    for (unsigned i=0;i<count;++i) {
        auto &row=rows[i];
        const auto edges=cfg.predecessors(i);
        row.dependencies.reserve(edges.size());
        for (auto from:edges) {
            if (from>=count) return false;
            row.depends(rows[from]);
        }
        all.dependencies.push_back(&row);
    }
    // A bounded transfer pays for instructions in its own domain. Meet
    // and cycle costs have a separate limit, so representing a join no
    // longer takes away a previously affordable instruction.
    const auto limit=8ull*budget+3ull*cfg.parents.size()+2ull*count+1;
    AbiBudget graph{static_cast<unsigned>(std::min<std::uint64_t>(limit,UINT32_MAX))};
    std::vector<std::optional<State>> before(count);
    bool valid=true;
    const auto update=[&](Row &row) {
        if (&row==&all || !valid) return false;
        const unsigned id=static_cast<unsigned>(&row-rows.data());
        auto &in=before[id];
        bool changed=false;
        if (id==start && !in) {
            in=initial;
            changed=true;
        }
        if (!graph.spend(static_cast<unsigned>(row.dependencies.size()))) return valid=false;
        for (const auto *src:row.dependencies) if (src->after) {
            if (!in) {
                in=src->after;
                changed=true;
            } else changed|=in->merge(*src->after);
        }
        if (!changed) return false;
        auto out=*in;
        if (!transfer(id,out)) return valid=false;
        if (row.after) return row.after->merge(out);
        row.after=std::move(out);
        return true;
    };
    if (!solve_abi(all,graph,update) || !valid) return false;
    if (inputs) *inputs=std::move(before);
    return true;
}
} // namespace dfa::native
