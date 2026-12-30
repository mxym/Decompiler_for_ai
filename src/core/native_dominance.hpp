#pragma once
#include <algorithm>
#include <span>
#include <vector>

namespace dfa::native {
// Parent IDs precede child IDs in both DFS-numbered dominators and
// the verified unwind table. Pack each subtree as a half-open interval,
// with later siblings first. Reuse two existing fields in each record.
struct TreeSlots { unsigned &first,&size; };
template<class Parent,class At>
void index_subtrees(unsigned root,unsigned count,Parent parent,At at) {
    for (unsigned v=root;v<count;++v) at(v).size=1;
    for (unsigned v=count-1;v>root;--v) {
        const auto node=at(v),up=at(parent(v));
        node.first=up.size;
        up.size+=node.size;
    }
    at(root).first=0;
    for (unsigned v=root+1;v<count;++v) at(v).first+=at(parent(v)).first;
}

// Dominators relative to either a function entry (forward CSR) or a
// query target (reverse CSR). Reverse dominance means a path from a
// successor to the target necessarily revisits the dominating branch.
// Unreachable nodes have rank zero in either orientation.
class Dominators {
    struct Node {
        unsigned block = 0, parent = 0, semi = 0, label = 0, ancestor = 0, idom = 0;
        unsigned bucket = 0, next = 0;
    };
    std::vector<unsigned> rank;
    std::vector<Node> nodes{1};

public:
    template<class Incoming>
    Dominators(unsigned root, std::span<const unsigned> offsets, std::span<const unsigned> edges,
               Incoming incoming, std::vector<unsigned> *postorder = nullptr) : rank(offsets.size() - 1) {
        // A layout over a whole function also needs the finishing order.
        // Produce it during numbering instead of traversing every edge twice.
        if (postorder) nodes.reserve(offsets.size());
        // Number the DFS without using the host call stack. The edge
        // cursor uses a field that is free until we build semidominator buckets.
        auto enter = [&](unsigned block, unsigned parent) {
            const auto id = static_cast<unsigned>(nodes.size());
            nodes.push_back({block, parent, id, id});
            nodes.back().next = offsets[block];
            rank[block] = id;
            return id;
        };
        for (auto v = enter(root, 0); v;) {
            auto &node = nodes[v];
            if (node.next == offsets[node.block + 1]) {
                if (postorder) postorder->push_back(node.block);
                node.next = 0;
                v = node.parent;
            } else {
                const auto dest = edges[node.next++];
                if (!rank[dest]) v = enter(dest, v);
            }
        }

        // Lengauer-Tarjan link/eval. Compress paths iteratively, including on
        // large irreducible graphs and on long compiler-generated decision trees.
        std::vector<unsigned> path;
        auto eval = [&](unsigned v) {
            for (auto p = v; nodes[nodes[p].ancestor].ancestor; p = nodes[p].ancestor)
                path.push_back(p);
            while (!path.empty()) {
                auto &p = nodes[path.back()];
                path.pop_back();
                const auto &up = nodes[p.ancestor];
                if (nodes[up.label].semi < nodes[p.label].semi) p.label = up.label;
                p.ancestor = up.ancestor;
            }
            return nodes[v].label;
        };
        for (auto v = static_cast<unsigned>(nodes.size() - 1); v > 1; --v) {
            auto &node = nodes[v];
            incoming(node.block, [&](unsigned block) {
                if (const auto pred = rank[block])
                    node.semi = std::min(node.semi, nodes[eval(pred)].semi);
            });
            node.next = nodes[node.semi].bucket;
            nodes[node.semi].bucket = v;
            node.ancestor = node.parent;
            auto &head = nodes[node.parent].bucket;
            while (head) {
                auto &child = nodes[head];
                const auto best = eval(head);
                child.idom = nodes[best].semi < child.semi ? best : node.parent;
                head = child.next;
            }
        }
        for (unsigned v = 2; v < nodes.size(); ++v) {
            auto &node = nodes[v];
            if (node.idom != node.semi) node.idom = nodes[node.idom].idom;
        }

        index_subtrees(1,static_cast<unsigned>(nodes.size()),
            [&](unsigned v) { return nodes[v].idom; },
            [&](unsigned v) { return TreeSlots{nodes[v].ancestor,nodes[v].semi}; });
    }

    bool reachable(unsigned block) const { return rank[block] != 0; }
    // For a reachable block other than the root.
    unsigned immediate(unsigned block) const { return nodes[nodes[rank[block]].idom].block; }
    bool dominates(unsigned branch, unsigned successor) const {
        const auto &b = nodes[rank[branch]], &s = nodes[rank[successor]];
        return rank[branch] && rank[successor] && s.ancestor - b.ancestor < b.semi;
    }
};
} // namespace dfa::native
