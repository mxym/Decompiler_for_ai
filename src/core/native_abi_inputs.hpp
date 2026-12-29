#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <optional>
#include <type_traits>
#include <utility>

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
template<AbiDirection Direction,class Value,class Update,class Resume=std::nullptr_t>
bool abi_blocks(const FunctionCFG &cfg,unsigned count,unsigned budget,Update update,
                const AbiDispatches *shared=nullptr,Resume resume=nullptr) {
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
    constexpr bool phased=!std::is_same_v<Resume,std::nullptr_t>;
    const auto solve=[&]() {
        if (shared || phased)
            return solve_abi(all,graph,apply,[](const Row *a,const Row *b){return a->order>b->order;}) && valid;
        return solve_abi(all,graph,apply) && valid;
    };
    if constexpr (phased) {
        // Positive witnesses on a physical fall-through prefix remain
        // useful if a later predecessor widens the value or a large loop
        // exhausts the allowance. Seed the same equations in address
        // order. The solver replays only inputs changed later.
        for (auto &row:rows) {
            if (!graph.spend()) return false;
            apply(row);
            if (!valid) return false;
        }
    }
    if (!solve()) return false;
    if constexpr (phased) {
        // The same frozen equations can admit postponed transfers once
        // the ordinary paths have converged. Keep both facts and costs.
        const std::optional<bool> changed=resume(rows,graph);
        if (!changed) return false;
        if (*changed) {
            all.scc={};
            for (auto &row:rows) row.scc={};
            return solve();
        }
    }
    return true;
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
// A transfer may select a distinct state per successor with project()
// and retain indirect outputs until resume() publishes their block IDs.
// A held output supplies every original edge, never an extra successor.
template<class State,class Transfer,class Enter=AbiNormalEntry>
bool abi_inputs(const FunctionCFG &cfg,unsigned start,unsigned count,State initial,
                unsigned budget,Transfer &&transfer,std::vector<std::optional<State>> *inputs=nullptr,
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
    const auto merge=[&](State &into,const State &from)->std::optional<AbiChange> {
        if constexpr (requires {transfer.merge(into,from);}) return transfer.merge(into,from);
        else return into.merge(from);
    };
    constexpr bool projected=requires(Transfer &t,State &s) {t.project(0u,0u,s);};
    const auto send=[&](unsigned id,State &out,const auto &users,AbiBudget &work,bool replay)->std::optional<bool> {
        bool changed=false;
        for (auto *user:users) {
            if constexpr (projected)
                if (!replay && !transfer.project(id,user->order,out)) continue;
            auto &dest=user->value;
            if (!work.spend(weight(out)+(dest.input ? weight(*dest.input) : 0))) return {};
            if (!dest.input) {
                if (!storage) return {};
                --storage;
                dest.input=std::make_unique<State>(out);
                dest.auxiliary=false;
            } else {
                // A domain requiring exact agreement can reject the
                // entire solve at a conflicting arrival, even on a back edge.
                const std::optional<AbiChange> effect=merge(*dest.input,out);
                if (!effect) return {};
                if (!effect->changed) continue;
                dest.auxiliary=effect->auxiliary && (!dest.changed || dest.auxiliary);
            }
            dest.changed=changed=true;
        }
        return changed;
    };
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
        return send(id,out,users,work,false);
    };
    if constexpr (requires {transfer.resume();}) {
        const auto resume=[&](auto &rows,AbiBudget &work)->std::optional<bool> {
            auto *held=transfer.resume();
            if (!held) return false;
            bool changed=false;
            for (auto &[id,out]:*held) {
                if (id>=count) return {};
                const auto &users=rows[id].users;
                if (!work.spend(unsigned(users.size()))) return {};
                const auto effect=send(id,out,users,work,true);
                if (!effect) return {};
                changed|=*effect;
            }
            return changed;
        };
        if (!abi_blocks<AbiDirection::Forward,Arrival>(cfg,count,budget,update,shared,resume)) return false;
    } else if (!abi_blocks<AbiDirection::Forward,Arrival>(cfg,count,budget,update,shared)) return false;
    if (inputs) *inputs=std::move(before);
    return true;
}

// Some input proofs require a disjunction of *real* arrivals. Joining
// addresses from one path with stores from another can invent a return
// alias. Keep only incomparable states, keyed by frozen instruction index.
// A state already projected may cover a new arrival but cannot be weakened.
template<class State>
class AbiAlternatives {
    struct Input { unsigned at; State value; };
    std::vector<Input> inputs,delayed;
    std::vector<std::vector<unsigned>> starts;
    unsigned cursor=0;
public:
    unsigned size() const {return static_cast<unsigned>(inputs.size());}
    const State &source() const {return inputs[cursor-1].value;}
    template<class Visit> void entries(Visit visit) const {
        for (const auto &i:inputs) visit(i.at);
    }
    bool reached(unsigned i) const {return !starts[i].empty();}
    template<class Domain>
    bool covered(unsigned i,const State &state,Domain &domain) {
        for (auto n:starts[i])
            if (domain.merge(inputs[n].value,state,n<cursor)) return true;
        return false;
    }
    // A domain can postpone one side of a proved branch. Both phases
    // share the same arrivals and the same work and storage limits.
    bool delay(unsigned i,const State &state,unsigned limit) {
        if (i>=starts.size() || size()+delayed.size()>=limit) return false;
        delayed.push_back({i,state});
        return true;
    }
    template<class Domain>
    bool arrive(unsigned i,const State &state,Domain &domain) {
        if (i>=starts.size()) return false;
        if (reached(i)) {
            if (!domain.compatible(inputs[starts[i].front()].value,state)) return false;
            if (covered(i,state,domain)) return true;
        }
        if (size()+delayed.size()>=domain.capacity()) return domain.cutoff(state);
        starts[i].push_back(size());
        inputs.push_back({i,state});
        return true;
    }
    // A trace runs forward to its first completed transfer. Side exits
    // and back edges enter the same finite set. Linear facts belong to
    // this one trace and therefore never leak into a queued entry.
    template<class Domain>
    bool project(const FunctionCFG &cfg,unsigned start,const State &initial,Domain &domain) {
        starts.resize(cfg.instructions.size());
        if (!arrive(start,initial,domain)) return false;
        while (cursor<size() || !delayed.empty()) {
            if (cursor==size()) {
                domain.feasible();
                for (const auto &row:std::exchange(delayed,{}))
                    if (!arrive(row.at,row.value,domain)) return false;
                continue;
            }
            const auto i=cursor++;
            const auto first=inputs[i].at;
            auto trace=domain.begin(inputs[i].value);
            auto work=static_cast<unsigned>(cfg.instructions.size())-first;
            const auto end=cfg.project_from(first,work,[&](unsigned at,const FlowInstruction &op) {
                return domain.step(trace,at,op);
            });
            if (!domain.finish(trace,end)) return false;
        }
        return true;
    }
};
} // namespace dfa::native
