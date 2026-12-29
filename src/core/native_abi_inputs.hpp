#pragma once
#include "native_abi_summary.hpp"
#include "native_function_cfg.hpp"
#include <deque>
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

// A second phase reuses the same rows and original work limits. A
// rejected publication and a valid publication with no change differ.
template<class Advance,class Publish>
bool abi_phases(Advance advance,Publish publish) {
    if (!advance()) return false;
    const std::optional<bool> changed=publish();
    return changed && (!*changed || advance());
}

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
        return abi_phases(solve,[&] {
            const std::optional<bool> changed=resume(rows,graph);
            if (changed && *changed) {
                all.scc={};
                for (auto &row:rows) row.scc={};
            }
            return changed;
        });
    } else return solve();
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
// Incoming facts use one storage limit and a shared admission rule.
// Joined summaries widen one state. Trace proofs retain incomparable
// arrivals and may merge only with a real state at the same boundary.
template<class State,bool Split=false,unsigned Inline=0>
struct AbiArrivals {
    static constexpr unsigned none=FunctionCFG::absent;
    struct Slot {unsigned first=none,last=none;};
    struct Row {
        unsigned at;
        State value;
        unsigned next=none;
        bool pending=true,auxiliary=false;
    };
    // References survive admissions during a transfer. Short bounded
    // witnesses use caller storage without allocating a per-block map.
    std::array<Row,Inline> local;
    std::conditional_t<Inline!=0,std::span<Row>,std::deque<Row>> rows;
    const Row *active=nullptr;
    AbiArrivals()=default;
    AbiArrivals(const AbiArrivals &)=delete;
    AbiArrivals &operator=(const AbiArrivals &)=delete;

    bool add(unsigned at,const State &s,unsigned capacity=Inline,Slot *slot=nullptr) {
        const auto index=unsigned(rows.size());
        if (index>=capacity || (Inline && index>=Inline)) return false;
        if (slot) {
            if (slot->first==none) slot->first=index;
            else rows[slot->last].next=index;
            slot->last=index;
        } else if (std::ranges::find(rows,at,&Row::at)!=rows.end()) return true;
        if constexpr (Inline) {
            local[index]={at,s};
            rows=std::span(local).first(index+1);
        } else rows.push_back({at,s});
        return true;
    }

    static unsigned weight(const State &s) {
        if constexpr (requires {s.weight();}) return s.weight();
        else return 0;
    }
    template<class Domain>
    std::optional<bool> offer(Slot &slot,unsigned at,const State &s,Domain &domain,
                              unsigned capacity,AbiBudget *work=nullptr,bool test=false) {
        if (work && !work->spend(weight(s)+(slot.first==none ? 0 : weight(rows[slot.first].value)))) return {};
        for (auto i=slot.first;i!=none;i=rows[i].next) {
            auto &row=rows[i];
            if constexpr (Split) {
                if (!test && i==slot.first && !domain.compatible(row.value,s)) return {};
                if (!domain.merge(row.value,s,!row.pending)) continue;
                return false;
            } else {
                std::optional<AbiChange> effect;
                if constexpr (requires {domain.merge(row.value,s);}) effect=domain.merge(row.value,s);
                else effect=row.value.merge(s);
                if (!effect) return {};
                if (!effect->changed) return false;
                row.auxiliary=effect->auxiliary && (!row.pending || row.auxiliary);
                row.pending=true;
                return true;
            }
        }
        if (test) return true;
        if (add(at,s,capacity,&slot)) return true;
        if constexpr (Split) if (domain.cutoff(s)) return false;
        return {};
    }
    template<class Visit> std::optional<bool> apply(Row &row,Visit visit) {
        if (!row.pending) return false;
        active=&row;
        row.pending=false;
        return visit(row.at,row.value,row.auxiliary);
    }
    template<class Domain,class Send>
    static std::optional<bool> publish(Domain &domain,Send send) {
        auto *held=domain.resume();
        if (!held) return false;
        bool changed=false;
        for (auto &[id,out]:*held) {
            const std::optional<bool> effect=send(id,out);
            if (!effect) return {};
            changed|=*effect;
        }
        return changed;
    }
    template<class Domain> bool project(const FunctionCFG &cfg,Domain &domain) {
        std::size_t start=0;
        const auto visit=[&](Row &row) {
            const auto result=apply(row,[&](unsigned at,const State &s,bool) {
                auto work=static_cast<unsigned>(cfg.instructions.size())-at;
                auto trace=domain.begin(s,work);
                const auto end=cfg.project_from(at,work,[&](unsigned i,const FlowInstruction &op) {
                    return domain.step(trace,i,op);
                });
                return domain.finish(trace,end);
            });
            return result && *result;
        };
        const auto advance=[&]{return abi_work(rows,visit,nullptr,start);};
        if constexpr (!requires {domain.resume();}) return advance();
        else return abi_phases(advance,[&] {
            start=rows.size();
            return publish(domain,[&](unsigned at,const State &s) {
                return offer(domain.points[at],at,s,domain,domain.capacity());
            });
        });
    }
};

// Transfer may select edges with project() and release held outputs via
// resume(). Only a real incoming state makes a block reachable.
template<class State,class Transfer,class Enter=AbiNormalEntry>
bool abi_inputs(const FunctionCFG &cfg,unsigned start,unsigned count,State initial,
                unsigned budget,Transfer &&transfer,std::vector<std::optional<State>> *inputs=nullptr,
                Enter enter={},const AbiDispatches *shared=nullptr,unsigned storage=UINT32_MAX) {
    if (start>=count || count>cfg.blocks.size() || !budget || !storage) return false;
    AbiArrivals<State> arrivals;
    using Slot=typename AbiArrivals<State>::Slot;
    std::vector<std::optional<State>> before;
    if (inputs) before.resize(count);
    constexpr bool projected=requires(Transfer &t,State &s) {t.project(0u,0u,s);};
    const auto send=[&](unsigned id,State &out,const auto &users,AbiBudget &work,bool replay)->std::optional<bool> {
        bool changed=false;
        for (auto *user:users) {
            if constexpr (projected)
                if (!replay && !transfer.project(id,user->order,out)) continue;
            const auto effect=arrivals.offer(user->value,user->order,out,transfer,storage,&work);
            if (!effect) return {};
            changed|=*effect;
        }
        return changed;
    };
    const auto update=[&](unsigned id,Slot &slot,const auto &users,AbiBudget &work)->std::optional<bool> {
        if (id==start && slot.first==FunctionCFG::absent &&
            !arrivals.offer(slot,id,initial,transfer,storage)) return {};
        if (slot.first==FunctionCFG::absent) return false;
        return arrivals.apply(arrivals.rows[slot.first],[&](unsigned at,State &state,bool auxiliary)->std::optional<bool> {
            if (at<count) enter(at,state);
            auto out=state;
            if (at<count) {
                if (inputs) before[at]=out;
                if constexpr (std::is_invocable_v<Transfer,unsigned,State &,bool>) {
                    if (!transfer(at,out,auxiliary)) return {};
                } else if (!transfer(at,out)) return {};
            }
            return send(at,out,users,work,false);
        });
    };
    if constexpr (requires {transfer.resume();}) {
        const auto resume=[&](auto &rows,AbiBudget &work) {
            return arrivals.publish(transfer,[&](unsigned id,State &out)->std::optional<bool> {
                if (id>=count || !work.spend(unsigned(rows[id].users.size()))) return {};
                return send(id,out,rows[id].users,work,true);
            });
        };
        if (!abi_blocks<AbiDirection::Forward,Slot>(cfg,count,budget,update,shared,resume)) return false;
    } else if (!abi_blocks<AbiDirection::Forward,Slot>(cfg,count,budget,update,shared)) return false;
    if (inputs) *inputs=std::move(before);
    return true;
}
} // namespace dfa::native
