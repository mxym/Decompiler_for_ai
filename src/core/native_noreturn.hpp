#pragma once
#include "native_image.hpp"
#include <array>
#include <bitset>
#include <memory>

namespace dfa::native {
// Batch workers share only the immutable PE import slots. Whole-image walks
// keep two result bits per aligned call target in touched 64 KiB pages.
class NoReturnCalls {
    const Image &image;
    const std::vector<std::uint32_t> *slots=nullptr;
    struct Entry { std::uint32_t target=UINT32_MAX; bool stops=false; };
    std::array<Entry,256> recent;
    struct Page {
        std::array<std::uint8_t,1024> results{};
        std::bitset<4096> possible_branching;
    };
    std::vector<std::unique_ptr<Page>> pages;
    bool through_slot(std::uint32_t ip, bool jump) const;
    bool thunk(std::uint32_t target) const;
    bool candidate_tail(std::uint32_t entry,std::span<const std::uint8_t> code) const;
    bool closed_wrapper(std::uint32_t entry) const;
    bool wrapper(std::uint32_t entry, unsigned depth) const;
public:
    explicit NoReturnCalls(const Image &input, bool whole_image=false);
    bool stops(std::uint32_t ip, std::optional<std::uint32_t> direct);
};
}
