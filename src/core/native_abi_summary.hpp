#pragma once
#include "native_abi.hpp"
#include "native_components.hpp"
#include <algorithm>
#include <compare>
#include <memory>
#include <optional>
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
template<class T,unsigned Bits,bool Sparse=false>
class AbiSummaryCache {
    struct Item {
        AbiTarget key{};
        unsigned limit=0,cost=0;
        T value{};
    };
    struct Pair {std::optional<Item> items[2];unsigned recent=0;};
    // Only the touched sets of image-wide summaries need payloads.
    // Small caller-local caches keep both ways directly in the set.
    using Set=std::conditional_t<Sparse,std::unique_ptr<Pair>,Pair>;
    std::array<Set,1u<<Bits> sets{};
    template<bool create>
    Pair *bucket(AbiTarget key,unsigned limit) {
        const auto input=key.entry^(key.entry>>12)^limit^unsigned(key.abi);
        auto &set=sets[(input*2654435761u)>>(32-Bits)];
        if constexpr (Sparse) {
            if constexpr (create) if (!set) set=std::make_unique<Pair>();
            return set.get();
        } else return &set;
    }
public:
    const T *find(AbiTarget key,unsigned limit,unsigned &remaining) {
        auto *set=bucket<false>(key,limit);
        if (!set) return nullptr;
        for (unsigned i=0;i<2;++i) {
            const auto &item=set->items[i];
            if (!item || item->limit!=limit || item->key!=key || remaining<item->cost) continue;
            set->recent=i;
            remaining-=item->cost;
            return &item->value;
        }
        return nullptr;
    }
    void store(AbiTarget key,unsigned limit,unsigned cost,T value) {
        auto &set=*bucket<true>(key,limit);
        auto &index=set.recent;
        const auto &last=set.items[index];
        if (last && (last->limit!=limit || last->key!=key)) index^=1;
        // The argument already owns a snapshot, even on a self-store.
        // Stage another Item only if moving the payload could fail
        // before the previous entry can be replaced.
        auto &item=set.items[index];
        if constexpr (!std::is_nothrow_move_constructible_v<T>)
            item=Item{key,limit,cost,std::move(value)};
        else if (!item) item.emplace(key,limit,cost,std::move(value));
        else {
            item->key=key;
            item->limit=limit;
            item->cost=cost;
            item->value=std::move(value);
        }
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

// Append-only discovery retains earlier rows for later transfers.
// Domains with a stable ordering on a fixed component can use a heap.
template<class Rows,class Visit,class Later=std::nullptr_t>
bool abi_work(Rows &rows,Visit visit,Later later=nullptr,std::size_t first=0) {
    if constexpr (std::is_same_v<Later,std::nullptr_t>) {
        for (auto i=first;i<rows.size();++i) if (!visit(rows[i])) return false;
    } else {
        std::make_heap(rows.begin(),rows.end(),later);
        while (!rows.empty()) {
            std::pop_heap(rows.begin(),rows.end(),later);
            auto node=rows.back();
            if constexpr (requires {rows.pop_back();}) rows.pop_back();
            else rows=rows.first(rows.size()-1);
            if (!visit(node)) return false;
        }
    }
    return true;
}

// A caller outside the component has not started solving. Requeue
// only consumers in the same cycle. Charge every edge, evaluation
// and reverse notification, even if the proof ultimately fails.
// The default cyclic schedule is FIFO. A domain with large joins may
// provide a deterministic order on rows of this same component. It must
// not consult provisional summaries or change the component boundary.
template<class Node,class Update,class Later=std::nullptr_t>
bool solve_abi(Node &root,AbiBudget &work,Update update,Later later=nullptr) {
    constexpr bool ordered=!std::is_same_v<Later,std::nullptr_t>;
    const auto edge=[&](Node *n,std::size_t &i,Node *&child) {
        if (i==n->dependencies.size()) return NextEdge::Done;
        if (!work.spend()) return NextEdge::Exhausted;
        child=n->dependencies[i++];
        return NextEdge::Visit;
    };
    const auto solve=[&](std::span<Node *> members,unsigned component) {
        auto &n=*members.front();
        const bool cyclic=members.size()>1 || std::ranges::find(n.dependencies,&n)!=n.dependencies.end();
        if (!cyclic) {
            if (!work.spend()) return false;
            update(n);
            return true;
        }
        std::ranges::reverse(members);
        auto pending=members;
        for (auto *node:pending) node->queued=true;
        // Each member can be queued only once at a time. A FIFO visit
        // takes the pointer by value, so its slot can be reused even
        // when the first notification immediately requeues that node.
        std::size_t write=0,ready=pending.size();
        const auto evaluate=[&](Node *next) {
            if (!work.spend()) return false;
            auto &row=*next;
            row.queued=false;
            if (!update(row)) return true;
            if (!work.spend(unsigned(row.users.size()))) return false;
            for (auto *user:row.users) {
                if (user->scc.active || user->scc.low!=component || user->queued) continue;
                user->queued=true;
                if constexpr (ordered) {
                    pending=members.first(pending.size()+1);
                    pending.back()=user;
                    std::push_heap(pending.begin(),pending.end(),later);
                } else {
                    pending[write]=user;
                    if (++write==pending.size()) write=0;
                    ++ready;
                }
            }
            return true;
        };
        if constexpr (ordered) return abi_work(pending,evaluate,later);
        for (std::size_t read=0;ready;) {
            --ready;
            if (!evaluate(pending[read])) return false;
            if (++read==pending.size()) read=0;
        }
        return true;
    };
    const auto mark=[](Node *n)->ComponentMark & {return n->scc;};
    return visit_components(&root,mark,edge,solve);
}
} // namespace dfa::native
