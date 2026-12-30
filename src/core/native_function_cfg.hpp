#pragma once
#include "native_flow.hpp"
#include "native_dominance.hpp"
#include "native_components.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <map>
#include <optional>
#include <type_traits>
#include <utility>
#include <vector>

namespace dfa::native {
struct MicroIR;
struct KnownCache;
struct StackCache;

// Sparse incoming transfers for instruction windows and unfinished
// listings. This is the address projection of the same edges as the
// block graph. An incoming edge outside a window must remain visible.
// Multiplicity counts physical switch slots, never independent proofs.
struct SwitchTable;
struct CFGIncoming {
    using Tables=std::map<std::uint32_t,SwitchTable>;
    using Targets=std::map<std::uint32_t,std::vector<std::uint32_t>>;
    struct Edge { std::uint32_t to,from,count; };
    void build(const FunctionCode &code);
    void build(std::uint32_t entry,std::span<const FlowInstruction> ops,
               const Tables &switches,const Targets &jumps,std::span<const std::uint32_t> indirect={});
    void add_roots(std::span<const std::uint32_t> more);
    bool root(std::uint32_t ip) const { return std::binary_search(entries.begin(),entries.end(),ip); }
    bool ready() const { return !entries.empty(); }
    bool other_root(std::uint32_t low,std::uint32_t high) const {
        const auto pos=std::upper_bound(entries.begin(),entries.end(),low);
        return pos!=entries.end() && *pos<high;
    }
    std::uint32_t first_target(std::uint32_t at) const {
        const auto pos=std::ranges::lower_bound(edges,at,{},&Edge::to);
        return pos==edges.end() ? UINT32_MAX : pos->to;
    }
    std::span<const Edge> into(std::uint32_t ip) const {
        const auto begin=std::ranges::lower_bound(edges,ip,{},&Edge::to);
        if (begin==edges.end() || begin->to!=ip) return {};
        return {begin,std::upper_bound(begin,edges.end(),ip,[](auto to,const Edge &e){return to<e.to;})};
    }
    std::size_t storage_bytes() const {
        return edges.capacity()*sizeof(Edge)+entries.capacity()*sizeof(std::uint32_t);
    }
private:
    void collect(const Tables &tables,const Targets &jumps,bool include_tables);
    std::vector<Edge> edges;
    std::vector<std::uint32_t> entries;
};

// A cursor belongs to one query. Backward walks normally stay within
// the same block. Track the last instruction and its adjacent source
// range instead of allocating by byte distance between cold arms.
struct CFGCursor {
    const CFGIncoming &index;
    std::span<const FlowInstruction> ops;
    unsigned previous(std::uint32_t ip);
    std::span<const CFGIncoming::Edge> into(std::uint32_t ip);
    bool root(std::uint32_t ip,const Image &image);
    void reset_roots() { root_known=false; }
    CFGCursor(const CFGIncoming &index,std::span<const FlowInstruction> ops):index(index),ops(ops) {}
private:
    std::size_t pos=0;
    std::pair<std::uint32_t,std::uint32_t> interior{};
    std::uint32_t root_ip=0,edge_ip=0;
    bool root_known=false,is_root=false,edge_known=false;
    std::span<const CFGIncoming::Edge> sources;
};

// A protected range can contain many instructions. Keep one record per
// [begin,end) interval instead of materializing the interval x instruction
// product. Use an empty interval for a known entry with no exact PC range.
// Continuations have a handler as their source, never a normal predecessor.
struct CFGExceptionEdges {
    enum class Kind : std::uint8_t { Landing, Catch, Cleanup, Filter, Continuation };
    struct Edge {
        std::uint32_t begin,end,target;
        Kind kind=Kind::Landing;
        bool operator==(const Edge &) const =default;
    };
    std::vector<Edge> edges;
    bool precise_calls=false;
    // Actions are sorted once by destination. A handler can have many
    // disjoint protected intervals, or be a continuation of another pad.
    std::span<const Edge> to(std::uint32_t ip) const {
        return std::ranges::equal_range(edges,ip,{},&Edge::target);
    }
    std::size_t storage_bytes() const { return sizeof(*this)+edges.capacity()*sizeof(Edge); }
};

// Sparse activation of exception edges for an instruction stream. The
// immutable graph is sorted by destination. A private index in protected
// PC order references those same edges. It is present only for verified
// non-overlapping call-site records, never for a C++ action stack.
struct ExceptionPaths;
struct CFGProtectedCalls {
    std::span<const FlowInstruction> normal;
    std::vector<std::uint32_t> roots;
    std::vector<bool> active;
    bool complete=false,invalid=false,partial=false;
    CFGProtectedCalls()=default;
    CFGProtectedCalls(const ExceptionPaths &paths,std::span<const FlowInstruction> normal={},
                      bool complete=false,std::shared_ptr<const CFGExceptionEdges> existing={});
    // Returns a target only on first activation. Distinct intervals
    // targeting the same code still retain independent row evidence.
    std::uint32_t activate(std::uint32_t pc,std::uint64_t after);
    bool rejoined(std::uint32_t ip) const {
        return complete && std::ranges::binary_search(normal,ip,{},&FlowInstruction::ip);
    }
    template<class Check>
    bool seed(Check valid) {
        if (invalid) return false;
        for (const auto row:sites) if (!valid(graph->edges[row.edge])) return false;
        for (const auto &op:normal) if (op.flow==Flow::Call) {
            activate(op.ip,std::uint64_t(op.ip)+op.length);
            if (invalid) return false;
        }
        std::ranges::sort(roots);
        return true;
    }
private:
    struct Source { unsigned edge,first; };
    std::shared_ptr<const CFGExceptionEdges> graph;
    std::vector<Source> sites;
    std::vector<bool> queued;
};

// Refine the same instruction graph for consumers that transfer facts
// at calls. Extra cuts are ordinary starts, never exceptional inputs.
// Alias analysis must also account for possible local successors that
// are not confirmed table slots. These have zero multiplicity.
struct CFGPartition {
    std::uint32_t entry=UINT32_MAX;
    std::span<const std::uint32_t> starts{};
    bool split_calls=false,alias_paths=false;
    // Only for a private projection. The caller checked the INT3 byte
    // and all padding up to the next instruction. The source IPs are
    // sorted. A resumed frame does not preserve any argument value.
    std::span<const std::uint32_t> resumes{};
    // Additional uses of an independently verified dispatch domain.
    // These aliases can invalidate facts but have zero proven slots.
    using Aliases=std::map<std::uint32_t,const std::vector<std::uint32_t> *>;
    const Aliases *aliases=nullptr;
};

// Indices into instructions, including both endpoints. A branch into a
// physical call target is still a normal edge, but cannot by itself
// establish the value at that entry. Exceptional and call edges never
// appear in the normal predecessor CSR.
struct FunctionCFG {
    static constexpr unsigned absent=UINT32_MAX;
    enum class Exit : std::uint8_t { None, Stop, NoReturn, Tail, Unresolved };
    struct Block {
        unsigned first,last,taken=absent,fall=absent;
        Exit exit=Exit::None;
        bool split() const { return taken!=absent && fall!=absent; }
    };
    // Listing storage is borrowed. Its instructions must remain frozen
    // throughout use. The FunctionCode adapter owns its compact sequence.
    explicit FunctionCFG(const FlowListing &code,std::shared_ptr<const CFGExceptionEdges> eh={},
                         std::optional<FlowRange> range={},std::span<const std::uint32_t> secondary={},
                         CFGPartition partition={});
    // A proven contracted selection can connect adjacent retained
    // instructions separated by the bytes of the folded table.
    FunctionCFG(const FunctionCode &code,std::uint16_t subsystem,
                std::span<const std::uint32_t> contracted_falls={},CFGPartition partition={});
    FunctionCFG(const FunctionCFG &)=delete;
    FunctionCFG &operator=(const FunctionCFG &)=delete;
    std::span<const FlowInstruction> instructions;
    std::vector<Block> blocks;
    std::vector<unsigned> owner,offsets,parents;
    std::vector<std::array<std::uint32_t,4>> branches;
    // One pair per distinct local successor, grouped by source. A positive count
    // denotes proven physical table slots. Zero is a recovered indirect
    // successor with no unconditional table proof.
    std::vector<std::pair<unsigned,unsigned>> switch_edges;
    std::vector<unsigned> table_counts;
    std::vector<std::uint32_t> entries,call_roots;
    std::shared_ptr<const CFGExceptionEdges> exceptions;
    bool may_repeat=false;
    // A missing source, destination or forbidden resumption invalidates
    // the entire auxiliary projection. The frozen input is unchanged.
    bool partition_valid=true;
    unsigned index_at(std::uint32_t ip) const;
    unsigned block_at(std::uint32_t ip) const;
    // All blocks from which this sink can be reached on ordinary
    // edges. An interior source is valid up to the end of its block.
    std::vector<bool> reaching(unsigned sink) const;
    // A sparse demand also needs the consumer lists in discovery order.
    // Record one-based ranks only in that mode. An empty parent range
    // denotes a root, a missing range rejects the entire projection.
    template<class Row,class Marks,class Parents,class Edge=std::nullptr_t>
    static bool reaching(unsigned sink,std::vector<Row> &rows,Marks &seen,Parents parents,Edge edge=nullptr) {
        constexpr bool ranked=!std::is_same_v<Edge,std::nullptr_t>;
        const auto add=[&](unsigned id) {
            auto &&at=seen[id];
            if (!at) {
                rows.push_back({id});
                if constexpr (ranked) at=unsigned(rows.size());
                else at=true;
            }
            if constexpr (ranked) return unsigned(at)-1;
        };
        add(sink);
        for (unsigned i=0;i<rows.size();++i) {
            const auto sources=parents(rows[i],i);
            if (!sources) return false;
            for (auto id:*sources) {
                if constexpr (ranked) {
                    if (!edge(add(id),i)) return false;
                } else add(id);
            }
        }
        return true;
    }
    std::vector<unsigned> acyclic_order(unsigned root) const;
    bool external(unsigned block) const;
    // The selector must be proved at the first indexed read in a Cases
    // table. A known physical slot alone cannot establish a selector.
    unsigned table_slots(const FunctionCode &code,unsigned from,unsigned to) const;
    bool linked_tables(const FunctionCode &code) const;
    std::optional<std::uint32_t> closed_target(const FunctionCode &code,std::uint32_t jump_ip,
                                               std::uint64_t selector) const;
    bool call_entry(unsigned block,std::uint32_t entry) const;
    bool has_extra_entry(std::uint32_t entry) const;
    std::span<const unsigned> predecessors(unsigned block) const {
        return std::span(parents).subspan(offsets[block],offsets[block+1]-offsets[block]);
    }
    template<class Visit> void successors(unsigned block,Visit visit) const {
        const auto &b=blocks[block];
        if (b.taken!=absent) visit(b.taken);
        if (b.fall!=absent && b.fall!=b.taken) visit(b.fall);
        if (switch_edges.empty() || instructions[b.last].flow!=Flow::IndirectJump) return;
        auto it=std::ranges::lower_bound(switch_edges,block,{},&std::pair<unsigned,unsigned>::first);
        for (;it!=switch_edges.end() && it->first==block;++it) visit(it->second);
    }
    // Follow one abstract execution. The consumer chooses a direction
    // at each branch. The graph supplies boundaries, edges and fuel,
    // including repeated visits on loops with concrete bounds.
    enum class Route { Reject, Fall, Taken, Done };
    // A state split within a block (for example, a conditional move)
    // may resume at a frozen instruction index. This neither marks an
    // entry nor adds an incoming edge to the underlying graph. A fall
    // off the listing is distinct from a consumer-confirmed stop.
    template<class Transfer>
    Route project_from(unsigned first,unsigned &work,Transfer transfer) const {
        if (first>=owner.size()) return Route::Reject;
        for (;;) {
            const auto &b=blocks[owner[first]];
            auto next=b.fall;
            for (auto i=first;i<=b.last;++i) {
                if (!work) return Route::Reject;
                --work;
                const auto route=transfer(i,instructions[i]);
                if (route==Route::Done || route==Route::Reject) return route;
                if (route==Route::Taken) {
                    if (i!=b.last || b.taken==absent) return Route::Reject;
                    next=b.taken;
                } else if (instructions[i].stops()) return Route::Reject;
            }
            if (next==absent) return Route::Fall;
            first=blocks[next].first;
        }
    }
    template<class Transfer>
    bool project(std::uint32_t entry,unsigned &work,Transfer transfer) const {
        const auto i=index_at(entry);
        if (i==absent || blocks[owner[i]].first!=i) return false;
        return project_from(i,work,[&](unsigned,const FlowInstruction &op) {
            return transfer(op);
        })==Route::Done;
    }
    const MicroIR &micro_ir() const;
    KnownCache &known_cache() const;
    std::size_t known_bytes() const;
    StackCache &stack_cache() const;
    std::size_t stack_bytes() const;
    // Includes sizeof(FunctionCFG), auxiliary tables and any materialized
    // micro instructions. Exception records are charged to their owner.
    std::size_t storage_bytes() const;
private:
    std::vector<FlowInstruction> owned;
    std::vector<std::uint32_t> exception_roots;
    mutable std::shared_ptr<MicroIR> micro;
    mutable std::shared_ptr<KnownCache> numeric;
    mutable std::shared_ptr<StackCache> stack;
    bool outside_call_root=false;
    template<class Code> void build(const Code &code,std::optional<FlowRange> range,
                                    std::span<const std::uint32_t> contracted_falls,CFGPartition partition);
};

// Forward edge CSR, reverse postorder and cyclic membership of a requested
// graph. The edges are projections of FunctionCFG, including verified
// dispatch, and contain no independently discovered control transfers.
// Unreachable blocks never acquire an entry state.
struct CFGOrder {
    std::vector<unsigned> offsets,edges,schedule;
    std::vector<bool> in_loop;
    bool cyclic=false;

    // Supply the final successors of a projection in visit order. A
    // folded test or a table may keep several arcs to the same block.
    template<class Emit>
    bool link(unsigned count,std::size_t estimate,Emit emit) {
        if (!count || !offsets.empty()) return false;
        offsets.reserve(count+1);
        edges.reserve(estimate);
        offsets.push_back(0);
        for (unsigned i=0;i<count;++i) {
            if (!emit(i,edges) || edges.size()>UINT32_MAX) return false;
            offsets.push_back(unsigned(edges.size()));
        }
        return true;
    }
    // Region reduction can start in a component unreachable from block
    // zero. Report only edges to active DFS ancestors, never to a finished
    // sibling which is still waiting in the SCC stack.
    template<class Back=std::nullptr_t>
    bool traverse(unsigned root,bool reversed=false,Back back=nullptr) {
        constexpr bool forest=!std::is_same_v<Back,std::nullptr_t>;
        if (offsets.empty() || root>=offsets.size()-1) return false;
        const auto count=offsets.size()-1;
        schedule.clear();
        cyclic=false;
        if constexpr (!forest) {
            schedule.reserve(count);
            in_loop.assign(count,false);
        }
        struct Mark : ComponentMark {bool ancestor=false;};
        std::vector<Mark> marks(count);
        const auto next=[&](unsigned id,std::size_t &cursor,unsigned &dest) {
            const auto out=successors(id);
            if constexpr (forest) marks[id].ancestor=cursor<out.size();
            if (cursor==out.size()) return NextEdge::Done;
            dest=out[reversed ? out.size()-1-cursor : cursor];
            ++cursor;
            if (dest>=count) return NextEdge::Exhausted;
            if constexpr (forest)
                if (dest!=id && marks[dest].ancestor && !back(dest,id)) return NextEdge::Exhausted;
            return NextEdge::Visit;
        };
        const auto close=[&](std::span<const unsigned> group,unsigned) {
            if constexpr (forest) return true;
            if (group.size()>1 || std::ranges::find(successors(group[0]),group[0])!=successors(group[0]).end()) {
                for (auto id:group) in_loop[id]=true;
                cyclic=true;
            }
            return true;
        };
        const auto mark=[&](unsigned id)->ComponentMark & {return marks[id];};
        for (unsigned i=root;i<count;++i) {
            if (!marks[i].visit && !visit_components(i,mark,next,close,forest ? nullptr : &schedule)) return false;
            if constexpr (!forest) break;
        }
        if constexpr (forest) return true;
        std::reverse(schedule.begin(),schedule.end());
        return schedule.size()==count;
    }
    bool transpose(CFGOrder &reverse,bool newest_first=false) const;
    // Bind normal edges to their inverse and compute entry dominators.
    // Do not publish a region schedule with unreachable blocks.
    bool regions(CFGOrder &reverse,std::optional<Dominators> &dominance);
    void latches(const Dominators &dom,unsigned head,std::vector<unsigned> &tails) const;

    // Called on the inverse relation. Seed all latches at once, then
    // walk only their predecessors, never the entry edges of the head.
    template<class Inspect>
    bool natural_loop(unsigned head,std::span<const unsigned> tails,std::vector<unsigned> &nodes,
                      std::vector<bool> &member,Inspect inspect) const {
        const auto incoming=[&](unsigned id,unsigned row)->std::optional<std::span<const unsigned>> {
            if (!row) return tails;
            const auto pred=successors(id);
            if (!inspect(id,pred)) return {};
            return pred;
        };
        return FunctionCFG::reaching(head,nodes,member,incoming);
    }

    // A private exit mask can suppress ordinary successors for a
    // hypothetical call effect. EH roots never propagate as normal edges.
    bool prepare(const FunctionCFG &cfg,unsigned root,std::span<const std::uint8_t> exits={});
    std::span<const unsigned> successors(unsigned id) const {
        return std::span(edges).subspan(offsets[id],offsets[id+1]-offsets[id]);
    }
    // A natural iteration ends on a return to a dominator. Other cycles
    // (including irreducible ones) retain every competing predecessor.
    // Only this projection changes. The original graph remains available
    // for queries that must consider subsequent iterations.
    bool first_iteration(const FunctionCFG &cfg,std::vector<std::pair<std::uint32_t,std::uint32_t>> *removed);
};

// Valid until the owning FunctionCode is destroyed or relinked.
const FunctionCFG &function_cfg(const Image &image,const FunctionCode &code);
} // namespace dfa::native
