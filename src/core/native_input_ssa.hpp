#pragma once
#include "native_components.hpp"
#include "native_register_ssa.hpp"
#include <array>
#include <compare>
#include <map>

namespace dfa::native {

// A copy can change the physical bank without changing which incoming
// pointer it represents. Register and stack phis both contribute operands
// to one on-demand system. Mixed inputs prove only that a value is an
// incoming object, never the identity of a particular argument.
class InputSSA {
public:
    using Label=unsigned;
    static constexpr Label unknown=0,mixed=UINT32_MAX-1;
    enum class Bank { Register, Stack, SavedHome, Validity };
    struct Use {
        unsigned before=FunctionCFG::absent;
        Bank bank=Bank::Register;
        std::int64_t location=0;
        auto operator<=>(const Use &) const=default;
    };
    using Copy=std::array<Use,2>;

    // Shared only within one field binding over a frozen instruction
    // projection. Each equation and each demanded edge spends that
    // binding's single allowance, including uses introduced by a phi.
    Label read(Use root,auto &program,unsigned &remaining) {
        if (!remaining) return unknown;
        --remaining;
        std::vector<Equation *> queue;
        const auto demand=[&](Use use) {
            use=program.canonical(use);
            auto [it,fresh]=values.try_emplace(use);
            auto &e=it->second;
            if (fresh) {
                e.use=use;
                queue.push_back(&e);
            }
            return &e;
        };
        auto *result=demand(root);
        if (queue.empty()) return result->label;
        for (std::size_t cursor=0;cursor<queue.size();++cursor) {
            if (!remaining) return unknown;
            --remaining;
            auto &e=*queue[cursor];
            const auto defs=program.sources(e.use,remaining);
            if (defs.unresolved) { e.label=unknown; continue; }
            if (defs.from_entry) e.label=program.origin(e.use);
            for (auto pos:defs.writers) {
                const auto copy=program.operands(e.use,pos);
                if (copy.front().before==FunctionCFG::absent) { e.label=unknown; break; }
                for (const auto &arg:copy) {
                    if (arg.before==FunctionCFG::absent) break;
                    if (!remaining) return unknown;
                    --remaining;
                    auto *next=demand(arg);
                    if (next->closed) merge(e.label,next->label);
                    else e.inputs.push_back(next);
                }
                if (e.label==unknown) break;
            }
        }
        // A cycle of copies needs an independent source. The lattice is
        // a meet over all inputs, so its fixed point is shared by every
        // member of the SCC, including irreducible loops.
        const auto next=[](Equation *e,std::size_t &i,Equation *&dest) {
            if (i==e->inputs.size()) return NextEdge::Done;
            dest=e->inputs[i++];
            return NextEdge::Visit;
        };
        const auto close=[](std::span<Equation *const> nodes,unsigned component) {
            auto same=unseen;
            for (auto *n:nodes) {
                merge(same,n->label);
                for (auto *arg:n->inputs)
                    if (arg->mark.low!=component) merge(same,arg->label);
            }
            for (auto *n:nodes) {
                n->label=same==unseen ? unknown : same;
                n->closed=true;
            }
            return true;
        };
        visit_components(result,[](Equation *e)->ComponentMark & {return e->mark;},next,close);
        return result->label;
    }
private:
    static constexpr Label unseen=UINT32_MAX;
    static void merge(Label &a,Label b) {
        if (a==unseen) a=b;
        else if (b!=unseen && a!=b) a=a && b ? mixed : unknown;
    }
    struct Equation {
        Use use;
        std::vector<Equation *> inputs;
        ComponentMark mark;
        Label label=unseen;
        bool closed=false;
    };
    std::map<Use,Equation> values;
};
} // namespace dfa::native
