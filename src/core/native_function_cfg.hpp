#pragma once
#include "native_flow.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

namespace dfa::native {
struct MicroIR;
struct KnownCache;
struct StackCache;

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

// Refine the same instruction graph for consumers that transfer facts
// at calls. Extra cuts are ordinary starts, never exceptional inputs.
// Alias analysis must also account for possible local successors that
// are not confirmed table slots. These have zero multiplicity.
struct CFGPartition {
    std::uint32_t entry=UINT32_MAX;
    std::span<const std::uint32_t> starts{};
    bool split_calls=false,alias_paths=false;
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
    unsigned index_at(std::uint32_t ip) const;
    unsigned block_at(std::uint32_t ip) const;
    std::vector<unsigned> acyclic_order(unsigned root) const;
    bool external(unsigned block) const;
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

    bool prepare(const FunctionCFG &cfg,unsigned root);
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
