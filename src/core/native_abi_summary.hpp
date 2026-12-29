#pragma once
#include "native_abi.hpp"
#include "native_components.hpp"
#include <algorithm>
#include <compare>
#include <type_traits>
#include <utility>
#include <vector>

namespace dfa::native {
struct AbiTarget {
    std::uint32_t entry;
    AbiId abi;
    auto operator<=>(const AbiTarget &) const=default;
};
struct AbiBudget {
    unsigned remaining;
    bool spend(unsigned cost=1) {
        if (cost>remaining) {remaining=0;return false;}
        remaining-=cost;
        return true;
    }
};

// Per image or per caller. The limit is part of the question: a bounded
// prefix must not displace or answer a complete audit. Negative answers
// are cached and charged too. A shared owner protects lookup and store,
// never the traversal between them.
template<class T,unsigned Bits>
class AbiSummaryCache {
    struct Item {
        AbiTarget key{};
        unsigned limit=0,cost=0;
        T value{};
    };
    struct Pair {Item items[2];unsigned recent=0;};
    std::array<Pair,1u<<Bits> sets{};
    Pair &bucket(AbiTarget key,unsigned limit) {
        const auto input=key.entry^(key.entry>>12)^limit^unsigned(key.abi);
        return sets[(input*2654435761u)>>(32-Bits)];
    }
public:
    const T *find(AbiTarget key,unsigned limit,unsigned &remaining) {
        auto &set=bucket(key,limit);
        for (unsigned i=0;i<2;++i) {
            const auto &item=set.items[i];
            if (item.limit!=limit || item.key!=key || remaining<item.cost) continue;
            set.recent=i;
            remaining-=item.cost;
            return &item.value;
        }
        return nullptr;
    }
    void store(AbiTarget key,unsigned limit,unsigned cost,T value) {
        auto &set=bucket(key,limit);
        auto &index=set.recent;
        const auto &last=set.items[index];
        if (last.limit!=limit || last.key!=key) index^=1;
        set.items[index]={key,limit,cost,std::move(value)};
    }
};

// A dependency is a use of another node's summary. Graphs are local
// to one request. The payload starts at bottom, never at "unused" or
// "returns". A failed solve discards *all* provisional answers.
template<class Node>
struct AbiEquation {
    std::vector<Node *> dependencies,users;
    ComponentMark scc;
    bool queued=false;
    void depends(Node &child) {
        dependencies.push_back(&child);
        child.users.push_back(static_cast<Node *>(this));
    }
};

// A caller outside the component has not started solving. Requeue
// only consumers in the same cycle. Charge every edge, evaluation
// and reverse notification, even if the proof ultimately fails.
// The default cyclic schedule is FIFO. A domain with large joins may
// provide a deterministic order on rows of this same component. It must
// not consult provisional summaries or change the component boundary.
template<class Node,class Update,class Later=std::nullptr_t>
bool solve_abi(Node &root,AbiBudget &work,Update update,Later later=nullptr) {
    constexpr bool ordered=!std::is_same_v<Later,std::nullptr_t>;
    std::vector<Node *> pending;
    const auto edge=[&](Node *n,std::size_t &i,Node *&child) {
        if (i==n->dependencies.size()) return NextEdge::Done;
        if (!work.spend()) return NextEdge::Exhausted;
        child=n->dependencies[i++];
        return NextEdge::Visit;
    };
    const auto solve=[&](std::span<Node *const> members,unsigned component) {
        auto &n=*members.front();
        const bool cyclic=members.size()>1 || std::ranges::find(n.dependencies,&n)!=n.dependencies.end();
        if (!cyclic) {
            if (!work.spend()) return false;
            update(n);
            return true;
        }
        pending.assign(members.rbegin(),members.rend());
        for (auto *node:pending) node->queued=true;
        if constexpr (ordered) std::make_heap(pending.begin(),pending.end(),later);
        std::size_t cursor=0;
        while (cursor<pending.size()) {
            if (!work.spend()) return false;
            Node *next;
            if constexpr (ordered) {
                std::pop_heap(pending.begin(),pending.end(),later);
                next=pending.back();
                pending.pop_back();
            } else next=pending[cursor++];
            auto &row=*next;
            row.queued=false;
            if (!update(row)) continue;
            if (!work.spend(unsigned(row.users.size()))) return false;
            for (auto *user:row.users) {
                if (user->scc.active || user->scc.low!=component || user->queued) continue;
                user->queued=true;
                pending.push_back(user);
                if constexpr (ordered) std::push_heap(pending.begin(),pending.end(),later);
            }
        }
        return true;
    };
    const auto mark=[](Node *n)->ComponentMark & {return n->scc;};
    return visit_components(&root,mark,edge,solve);
}
} // namespace dfa::native
