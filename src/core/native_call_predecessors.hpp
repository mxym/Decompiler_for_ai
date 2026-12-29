#pragma once
#include "native_function.hpp"

namespace dfa::native {
// The peer walk accepts only a complete body within this instruction budget.
inline constexpr unsigned peer_instruction_limit=4096;
void remember_peer_overflow(const Image &image,FlowRange range);

// Only the sorted addresses belong to the immutable listing. Each calls
// page gets fresh operand, traversal and root caches for its own evidence.
struct StackCallCache;
struct CallPredecessors {
    std::vector<std::uint64_t> edges;
    std::vector<std::uint32_t> entries;
    bool window_limited=false;
    // A page-independent projection of the verified function graph.
    // The session discards it together with this immutable listing.
    std::shared_ptr<const StackCallCache> stack_calls;
    std::size_t stack_bytes=0;

    bool prepare_window(std::uint32_t entry,const FlowListing &graph);

    void index(std::uint32_t entry,std::span<const FlowInstruction> ops,
               const std::map<std::uint32_t,SwitchTable> &switches,const JumpEdges &jumps,
               std::span<const std::uint32_t> indirect_calls);
    std::size_t storage_bytes() const {
        return edges.capacity()*sizeof(std::uint64_t)+entries.capacity()*sizeof(std::uint32_t)+stack_bytes;
    }
};

CallbackNotes callback_page(const Image &image,std::uint32_t entry,const FlowListing &code,
                            std::span<const std::uint32_t> sites,CallPredecessors &saved,bool more,
                            CallCases *cases=nullptr,std::span<CallCases> batch={});
} // namespace dfa::native
