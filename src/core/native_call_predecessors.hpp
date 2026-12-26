#pragma once
#include "native_function.hpp"

namespace dfa::native {
// Only the sorted addresses belong to the immutable listing. Each calls
// page gets fresh operand, traversal and root caches for its own evidence.
struct CallPredecessors {
    std::vector<std::uint64_t> edges;
    std::vector<std::uint32_t> entries;
    bool window_limited=false;

    bool prepare_window(std::uint32_t entry,const FlowListing &graph);

    void index(std::uint32_t entry,std::span<const FlowInstruction> ops,
               const std::map<std::uint32_t,SwitchTable> &switches,const JumpEdges &jumps,
               std::span<const std::uint32_t> indirect_calls);
    std::size_t storage_bytes() const {
        return edges.capacity()*sizeof(std::uint64_t)+entries.capacity()*sizeof(std::uint32_t);
    }
};

TransferNotes callback_page(const Image &image,std::uint32_t entry,const FlowListing &code,
                            std::span<const std::uint32_t> sites,CallPredecessors &saved,bool more,
                            CallCases *cases=nullptr);
} // namespace dfa::native
