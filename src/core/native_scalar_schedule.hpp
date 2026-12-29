#pragma once
#include "native_register_ssa.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {

// The same physical return can occur in several arms of the printed
// function. Use a control occurrence as the point of evaluation. Only
// joins and loop headers have two parents, in assignment order. Markers
// such as Else delimit output but never supply reaching definitions.
struct ScalarSchedule {
    static constexpr unsigned absent=FunctionCFG::absent;
    enum class Op { Entry, Body, Either, Branch, Else, Join, Early, Leave, Loop, Guard, End, Result };
    struct Event {
        Op op;
        unsigned part; // region, instruction or matching opening event
        std::array<unsigned,2> parents;
        bool reverse=false,post_test=false;
        unsigned partner=absent; // paired End for the back-edge use
        std::vector<unsigned> inputs,outputs;
        std::span<const unsigned> predecessors() const {
            return std::span(parents).first(parents[0]==absent ? 0 : parents[1]==absent ? 1 : 2);
        }
    };
    struct Definition {
        unsigned lane,owner;
        unsigned first=0,second=0,last=0;
    };
    std::vector<Event> events{{Op::Entry,0,{absent,absent}}};
    std::vector<Definition> values{{}};
    unsigned append(Op op,unsigned part,unsigned first=absent,unsigned second=absent,bool reverse=false) {
        const auto id=static_cast<unsigned>(events.size());
        events.push_back({op,part,{first,second},reverse});
        return id;
    }
    static unsigned initial(unsigned lane) {return lane+1;}

    // The one-block form needs no predecessor storage. Consume a lane
    // before redefining it. A writer gets a name only on its first use.
    struct LinearName {unsigned owner=0,value=0;};
    static bool linear(std::span<LinearName> names,unsigned end,const auto &access,const auto &consume) {
        bool valid=true;
        for (unsigned at=1;at<end && valid;++at) {
            access(at,[&](unsigned lane) {
                auto &name=names[lane];
                if (name.owner==at || !consume(at,lane,name)) valid=false;
            },[&](unsigned lane){names[lane]={at};});
        }
        return valid;
    }

    // Ask once for all live-ins of a location. The synthetic use's
    // ordered inputs keep each request distinct even if its value is
    // trivial. The shared Braun solver visits each predecessor exit at
    // most once per lane, including on loop back edges.
    bool bind(unsigned lanes,unsigned instructions,const auto &access) {
        values.reserve(lanes+events.size()+1);
        for (unsigned lane=0;lane<lanes;++lane) values.push_back({lane,0});
        const auto root=static_cast<unsigned>(events.size());
        bool straight=true;
        for (unsigned i=1;i<root && straight;++i)
            straight=events[i].parents[0]==i-1 && events[i].parents[1]==absent;
        if (straight) {
            std::vector<LinearName> names(lanes);
            return linear(names,root,[&](unsigned at,const auto &use,const auto &write) {
                access(events[at],use,write);
            },[&](unsigned at,unsigned lane,LinearName &name) {
                if (!name.value) {
                    if (!name.owner) name.value=initial(lane);
                    else {
                        name.value=static_cast<unsigned>(values.size());
                        values.push_back({lane,name.owner});
                        events[name.owner].outputs.push_back(name.value);
                    }
                }
                events[at].inputs.push_back(name.value);
                values[name.value].last=at;
                return true;
            });
        }
        struct Variable {std::vector<unsigned> reads,writes;};
        std::vector<Variable> variables(lanes);
        for (unsigned i=1;i<root;++i) {
            access(events[i],[&](unsigned lane){variables[lane].reads.push_back(i);},
                             [&](unsigned lane){variables[lane].writes.push_back(i);});
        }
        // Count the same predecessor and definition visits on every
        // query, independent of any reusable decode records.
        unsigned work=static_cast<unsigned>(std::clamp<std::size_t>(
            256*(events.size()+instructions),8192,4194304));
        std::vector<unsigned> written(root,absent),uses;
        for (unsigned lane=0;lane<lanes;++lane) {
            const auto &var=variables[lane];
            if (var.reads.empty()) continue;
            const auto define=[&](unsigned at) {
                const auto id=static_cast<unsigned>(values.size());
                values.push_back({lane,at});
                events[at].outputs.push_back(id);
                return id;
            };
            const auto consume=[&](unsigned at,unsigned id) {
                events[at].inputs.push_back(id);
                values[id].last=std::max(values[id].last,at);
            };
            // Empty sets denote the entry value. A unique writer in
            // the first straight-line block dominates every later use.
            // Large spill prefixes need no per-slot walk of the suffix.
            if (var.writes.empty() || (var.writes.size()==1 && var.writes.front()==1)) {
                unsigned writer=0;
                for (auto at:var.reads) {
                    if (at==1 || var.writes.empty()) consume(at,initial(lane));
                    else {
                        if (!writer) writer=define(1);
                        consume(at,writer);
                    }
                }
                continue;
            }
            for (auto at:var.writes) written[at]=lane;
            uses.clear();
            for (auto at:var.reads) uses.push_back(events[at].parents[0]);
            const BraunSSA::View view{
                root,root,0,
                [&](unsigned at) {return std::pair{at,at+(at<root && written[at]==lane)};},
                [&](unsigned at) {return at==root ? std::span<const unsigned>(uses) : events[at].predecessors();}
            };
            const BraunSSA ssa(view,work,[](unsigned){return BraunSSA::Step::Write;});
            if (ssa.bounded()) return false;
            const auto requests=ssa.inputs(ssa.requested());
            if (requests.size()!=var.reads.size()) return false;

            // Assign identities before attaching operands. A nontrivial
            // component may include pass-throughs between a conditional
            // write and the loop header. They never own separate phis.
            std::vector<unsigned> ids(ssa.size());
            ids[BraunSSA::entry]=initial(lane);
            for (unsigned i=ssa.requested()+1;i<ssa.size();++i) {
                if (i!=ssa.canonical(i)) continue;
                const auto &node=ssa[i];
                if (node.kind==BraunSSA::Kind::Write) ids[i]=define(node.block);
                else if (node.kind==BraunSSA::Kind::Phi && node.count==2) {
                    const auto kind=events[node.block].op;
                    if (kind!=Op::Join && kind!=Op::Loop) return false;
                    ids[i]=define(node.block);
                }
            }
            const auto resolve=[&](unsigned input) {
                auto id=ssa.canonical(input);
                while (!ids[id]) {
                    if (!work || ssa[id].count!=1) return 0u;
                    --work;
                    id=ssa.canonical(ssa.inputs(id).front().value);
                }
                const auto result=ids[id];
                for (auto v=ssa.canonical(input);!ids[v];v=ssa.canonical(ssa.inputs(v).front().value))
                    ids[v]=result;
                return result;
            };
            for (unsigned i=ssa.requested()+1;i<ssa.size();++i) {
                const auto &node=ssa[i];
                if (i!=ssa.canonical(i) || node.kind!=BraunSSA::Kind::Phi || node.count!=2) continue;
                const auto &owner=events[node.block];
                auto &phi=values[ids[i]];
                const auto in=ssa.inputs(i);
                if (!(phi.first=resolve(in[0].value)) || !(phi.second=resolve(in[1].value))) return false;
                // A loop's second operand is consumed at the latch.
                auto &a=values[phi.first],&b=values[phi.second];
                a.last=std::max(a.last,node.block);
                b.last=std::max(b.last,owner.op==Op::Loop ? owner.partner : node.block);
            }
            for (std::size_t i=0;i<requests.size();++i) {
                const auto value=resolve(requests[i].value);
                if (!value) return false;
                consume(var.reads[i],value);
            }
        }
        return true;
    }
};

// The renderer chooses the materialization boundaries. Traverse unbound
// SSA operands once per row, even when a low lane or a copied address
// occurs several times. The visitor can decline an over-budget trace.
struct ScalarEvidence {
    std::vector<bool> bound;
    std::vector<unsigned> seen,pending;
    unsigned stamp=0;
    explicit ScalarEvidence(std::size_t count) : bound(count),seen(count) {}
    bool walk(unsigned root,const auto &visit,bool first_use=false) {
        if (!root) return true;
        ++stamp;
        pending.clear();
        pending.push_back(root);
        while (!pending.empty()) {
            const auto id=pending.back();
            pending.pop_back();
            if (seen[id]==stamp || (id!=root && bound[id])) continue;
            seen[id]=stamp;
            if (first_use) bound[id]=true;
            if (!visit(id,pending)) return false;
        }
        return true;
    }
    bool complete() const {return std::find(seen.begin()+1,seen.end(),0u)==seen.end();}
};
} // namespace dfa::native
