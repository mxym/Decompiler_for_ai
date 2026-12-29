#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <optional>
#include <type_traits>

namespace dfa::native {
// Several indirect transfers may have the exact same successor set.
// Meet their outgoing states once at a synthetic row. This factors a
// complete bipartite set of edges without dropping any predecessor or
// changing the physical slot counts recorded by FunctionCFG.
struct AbiDispatches {
    std::vector<unsigned> group,first;
    explicit AbiDispatches(const FunctionCFG &cfg) {
        using Edge=std::pair<unsigned,unsigned>;
        using Range=std::span<const Edge>;
        if (cfg.switch_edges.size()<16) return;
        const auto less=[](Range a,Range b) {
            return std::ranges::lexicographical_compare(a,b,{},&Edge::second,&Edge::second);
        };
        std::map<Range,unsigned,decltype(less)> seen(less);
        Range rest=cfg.switch_edges;
        AbiBudget expanded{1024*1024};
        while (!rest.empty() && seen.size()<64) {
            const auto id=rest.front().first;
            auto end=std::ranges::find_if(rest,[&](const auto &edge){return edge.first!=id;});
            const auto list=rest.first(end-rest.begin());
            rest=rest.subspan(list.size());
            const auto &block=cfg.blocks[id];
            if (list.size()<8 || cfg.instructions[block.last].flow!=Flow::IndirectJump ||
                block.taken!=FunctionCFG::absent || block.fall!=FunctionCFG::absent) continue;
            if (!expanded.spend(unsigned(list.size()))) break;
            const auto [it,added]=seen.emplace(list,id);
            if (added) continue;
            if (group.empty()) group.resize(cfg.blocks.size(),FunctionCFG::absent);
            auto &leader=group[it->second];
            if (leader==FunctionCFG::absent) {
                leader=unsigned(first.size());
                first.push_back(it->second);
            }
            group[id]=leader;
        }
    }
    unsigned at(unsigned id) const {return group.empty() ? FunctionCFG::absent : group[id];}
    bool representative(unsigned id) const {
        return at(id)==FunctionCFG::absent || first[at(id)]==id;
    }
};

// Both directions project the same frozen normal edges. Include every
// component, including a closed cycle with no outward path. Return no
// answer if any transfer fails or exhausts its share of the budget.
enum class AbiDirection { Forward, Backward };
template<AbiDirection Direction,class Value,class Update>
bool abi_blocks(const FunctionCFG &cfg,unsigned count,unsigned budget,Update update,
                const AbiDispatches *shared=nullptr) {
    if (!count || count>cfg.blocks.size() || !budget) return false;
    struct Row : AbiEquation<Row> {Value value{};unsigned order=0;};
    const auto virtuals=shared ? unsigned(shared->first.size()) : 0u;
    if (virtuals && (count!=cfg.blocks.size() || Direction!=AbiDirection::Forward)) return false;
    std::vector<Row> rows(count+virtuals);
    Row all;
    all.dependencies.reserve(rows.size());
    for (unsigned i=0;i<rows.size();++i) {
        rows[i].order=i;
        all.dependencies.push_back(&rows[i]);
    }
    for (unsigned i=0;i<count;++i) {
        auto &row=rows[i];
        if (virtuals && shared->at(i)!=FunctionCFG::absent) rows[count+shared->at(i)].depends(row);
        const auto edges=cfg.predecessors(i);
        if constexpr (Direction==AbiDirection::Forward) {
            if (!virtuals) row.dependencies.reserve(edges.size());
        } else row.users.reserve(edges.size());
        for (auto from:edges) {
            if (from>=count) return false;
            if (virtuals && shared->at(from)!=FunctionCFG::absent) {
                if (shared->representative(from)) row.depends(rows[count+shared->at(from)]);
            } else if constexpr (Direction==AbiDirection::Forward) row.depends(rows[from]);
            else rows[from].depends(row);
        }
    }
    // A bounded transfer pays for instructions in its own domain. Meet
    // and cycle costs have a separate limit, so representing a join no
    // longer takes away a previously affordable instruction.
    const auto limit=8ull*budget+3ull*cfg.parents.size()+2ull*count+1;
    AbiBudget graph{static_cast<unsigned>(std::min<std::uint64_t>(limit,UINT32_MAX))};
    bool valid=true;
    const auto apply=[&](Row &row) {
        if (&row==&all || !valid) return false;
        const auto &arcs=Direction==AbiDirection::Forward ? row.users : row.dependencies;
        if (!graph.spend(static_cast<unsigned>(arcs.size()))) return valid=false;
        const std::optional<bool> changed=update(row.order,row.value,arcs,graph);
        if (!changed) return valid=false;
        return *changed;
    };
    // A wide set of caller states benefits from finishing the earlier
    // arms of the same component before redoing their common join.
    if (shared) return solve_abi(all,graph,apply,[](const Row *a,const Row *b){return a->order>b->order;}) && valid;
    return solve_abi(all,graph,apply) && valid;
}

// A row is reachable only after a real incoming state exists. A reached
// state in which every value is unknown participates in the meet. An
// additional entry can erase facts but cannot make a block reachable.
struct AbiNormalEntry {
    template<class State> void operator()(unsigned,State &) const {}
};
struct AbiChange {
    bool changed,auxiliary;
    AbiChange(bool changed,bool auxiliary=false):changed(changed),auxiliary(auxiliary) {}
};
template<class State,class Transfer,class Enter=AbiNormalEntry>
bool abi_inputs(const FunctionCFG &cfg,unsigned start,unsigned count,State initial,
                unsigned budget,Transfer transfer,std::vector<std::optional<State>> *inputs=nullptr,
                Enter enter={},const AbiDispatches *shared=nullptr,unsigned storage=UINT32_MAX) {
    if (start>=count || count>cfg.blocks.size() || !budget || !storage) return false;
    // Large caller states exist only at reached entries. Push each change
    // into the existing meet instead of rescanning all parents each time.
    struct Arrival {
        std::unique_ptr<State> input;
        bool changed=false,auxiliary=false;
    };
    const auto weight=[](const State &state)->unsigned {
        if constexpr (requires {state.weight();}) return state.weight();
        else return 0;
    };
    std::vector<std::optional<State>> before;
    if (inputs) before.resize(count);
    const auto update=[&](unsigned id,Arrival &row,const auto &users,AbiBudget &work)->std::optional<bool> {
        if (id==start && !row.input) {
            if (!storage) return {};
            row.input=std::make_unique<State>(initial);
            row.changed=true;
            --storage;
        }
        if (!row.changed) return false;
        const bool auxiliary=row.auxiliary;
        row.changed=false;
        if (id<count) enter(id,*row.input);
        auto out=*row.input;
        if (id<count) {
            if (inputs) before[id]=out;
            if constexpr (std::is_invocable_v<Transfer,unsigned,State &,bool>) {
                if (!transfer(id,out,auxiliary)) return {};
            } else if (!transfer(id,out)) return {};
        }
        bool changed=false;
        for (auto *user:users) {
            auto &dest=user->value;
            if (!work.spend(weight(out)+(dest.input ? weight(*dest.input) : 0))) return {};
            if (!dest.input) {
                if (!storage) return {};
                --storage;
                dest.input=std::make_unique<State>(out);
                dest.auxiliary=false;
            } else {
                const AbiChange effect=dest.input->merge(out);
                if (!effect.changed) continue;
                dest.auxiliary=effect.auxiliary && (!dest.changed || dest.auxiliary);
            }
            dest.changed=changed=true;
        }
        return changed;
    };
    if (!abi_blocks<AbiDirection::Forward,Arrival>(cfg,count,budget,update,shared)) return false;
    if (inputs) *inputs=std::move(before);
    return true;
}
} // namespace dfa::native
