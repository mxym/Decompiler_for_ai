#pragma once
#include <algorithm>
#include <span>
#include <vector>

namespace dfa::native {
struct ComponentMark {
    unsigned visit=0,low=0;
    bool active=false;
};

// Non-recursive Tarjan. Vertices may be pointers to local equations or
// dense IDs. Use fresh marks for each graph. When a component closes, its
// members have a common low number and no outgoing edge to an open node.
// The caller can charge edges as they are requested, or while building
// the adjacency lists. No work list or visitation state crosses queries.
enum class NextEdge { Visit, Done, Exhausted };
template<class Id,class Mark,class Next,class Close>
bool visit_components(Id root,Mark mark,Next next,Close close,std::vector<Id> *postorder=nullptr) {
    struct Frame { Id id; std::size_t cursor=0; };
    std::vector<Frame> stack;
    std::vector<Id> open;
    unsigned sequence=0;
    const auto enter=[&](Id id) {
        auto &m=mark(id);
        m.visit=m.low=++sequence;
        m.active=true;
        stack.push_back({id});
        open.push_back(id);
    };
    enter(root);
    while (!stack.empty()) {
        const auto id=stack.back().id;
        auto &m=mark(id);
        Id child{};
        const auto step=next(id,stack.back().cursor,child);
        if (step==NextEdge::Exhausted) return false;
        if (step==NextEdge::Visit) {
            const auto &dest=mark(child);
            if (!dest.visit) enter(child);
            else if (dest.active) m.low=std::min(m.low,dest.visit);
            continue;
        }
        if (postorder) postorder->push_back(id);
        stack.pop_back();
        if (!stack.empty()) {
            auto &parent=mark(stack.back().id);
            parent.low=std::min(parent.low,m.low);
        }
        if (m.visit!=m.low) continue;
        auto first=open.size();
        do {
            auto &member=mark(open[--first]);
            member.active=false;
            member.low=m.low;
        } while (open[first]!=id);
        // These IDs leave the stack on return. A closer may reuse their
        // slots as scratch until it returns, after all marks are final.
        if (!close(std::span<Id>(open).subspan(first),m.low)) return false;
        open.resize(first);
    }
    return true;
}
} // namespace dfa::native
