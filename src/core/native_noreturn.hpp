#pragma once
#include "native_image.hpp"
#include <array>

namespace dfa::native {
// A discovery job owns its small direct-call cache. Batch workers share only
// the immutable, verified list of PE import slots.
class NoReturnCalls {
    const Image &image;
    const std::vector<std::uint32_t> *slots=nullptr;
    struct Entry { std::uint32_t target=UINT32_MAX; bool stops=false; };
    std::array<Entry,256> recent;
    std::vector<Entry> global;
    bool through_slot(std::uint32_t ip, bool jump) const;
    bool thunk(std::uint32_t target) const;
    bool wrapper(std::uint32_t entry, unsigned depth) const;
public:
    explicit NoReturnCalls(const Image &input, bool whole_image=false) : image(input) {
        if (whole_image && !image.nonreturning_imports().empty()) global.resize(1u<<16);
    }
    bool stops(std::uint32_t ip, std::optional<std::uint32_t> direct);
};
}
