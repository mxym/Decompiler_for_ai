#pragma once
#include "native_function.hpp"
#include "native_function_cfg.hpp"

namespace dfa::native {
// The peer walk accepts only a complete body within this instruction budget.
inline constexpr unsigned peer_instruction_limit=4096;
void remember_peer_overflow(const Image &image,FlowRange range);

// Only the sorted addresses belong to the immutable listing. Each calls
// page gets fresh operand, traversal and root caches for its own evidence.
struct StackCallCache;
struct CallPredecessors {
    CFGIncoming incoming;
    enum class Window { Unchecked, Allowed, Limited };
    Window window=Window::Unchecked;
    // A page-independent projection of the verified function graph.
    // The session discards it together with this immutable listing.
    std::shared_ptr<const StackCallCache> stack_calls;
    std::size_t stack_bytes=0;

    bool prepare_window(std::uint32_t entry,const FlowListing &graph);

    std::size_t storage_bytes() const {
        return incoming.storage_bytes()+stack_bytes;
    }
};

CallbackNotes callback_page(const Image &image,std::uint32_t entry,const FlowListing &code,
                            std::span<const std::uint32_t> sites,CallPredecessors &saved,bool more,
                            CallCases *cases=nullptr,std::span<CallCases> batch={});
} // namespace dfa::native
