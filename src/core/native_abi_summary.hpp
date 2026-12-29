#pragma once
#include "native_abi.hpp"
#include <algorithm>
#include <compare>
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
    unsigned visit=0,low=0;
    bool active=false,queued=false;
    void depends(Node &child) {
        dependencies.push_back(&child);
        child.users.push_back(static_cast<Node *>(this));
    }
};

// Iterative Tarjan traversal. At a component root all external
// dependencies are final. Only a changed fact within this component
// can put a row back on the worklist. Charge every edge, evaluation
// and reverse notification, including unsuccessful proofs.
template<class Node,class Update>
bool solve_abi(Node &root,AbiBudget &work,Update update) {
    struct Frame {Node *node;std::size_t next=0;};
    std::vector<Frame> dfs;
    std::vector<Node *> open,pending;
    unsigned counter=0;
    const auto enter=[&](Node *node) {
        node->visit=node->low=++counter;
        node->active=true;
        open.push_back(node);
        dfs.push_back({node});
    };
    enter(&root);
    while (!dfs.empty()) {
        auto &frame=dfs.back();
        auto &n=*frame.node;
        if (frame.next<n.dependencies.size()) {
            if (!work.spend()) return false;
            auto *child=n.dependencies[frame.next++];
            if (!child->visit) enter(child);
            else if (child->active) n.low=std::min(n.low,child->visit);
            continue;
        }
        dfs.pop_back();
        if (!dfs.empty()) {
            auto &parent=*dfs.back().node;
            parent.low=std::min(parent.low,n.low);
        }
        if (n.low!=n.visit) continue;
        pending.clear();
        do {
            auto *member=open.back();
            open.pop_back();
            member->active=false;
            member->queued=true;
            member->low=n.low;
            pending.push_back(member);
        } while (pending.back()!=&n);
        const bool cyclic=pending.size()>1 || std::ranges::find(n.dependencies,&n)!=n.dependencies.end();
        for (std::size_t k=0;k<pending.size();++k) {
            if (!work.spend()) return false;
            auto &row=*pending[k];
            row.queued=false;
            if (!update(row) || !cyclic) continue;
            if (!work.spend(unsigned(row.users.size()))) return false;
            for (auto *user:row.users) {
                if (user->active || user->low!=n.low || user->queued) continue;
                user->queued=true;
                pending.push_back(user);
            }
        }
    }
    return true;
}
} // namespace dfa::native
