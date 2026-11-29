#pragma once

#include "native_xref_index.hpp"
#include <array>

namespace dfa::native::xref {
inline constexpr unsigned source_tile_shift = 20;

// A session may ask about many destination regions whose source ranges
// overlap. Decode the shared source bytes once. Each destination still
// has to match the original traversal's digest before it can be used.
class SourceReplay {
public:
    explicit SourceReplay(std::size_t memory_limit = 128u << 20) : memory_limit_(memory_limit) {}
    void include(std::uint32_t first, std::uint32_t last);
    bool storage_limited() const { return spill_failed_; }
    bool collect(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t region,
                 std::uint32_t count, Bucket &records, std::uint64_t &work);

private:
    struct Tile {
        std::uint32_t first = UINT32_MAX, last = 0;
        std::uint32_t scanned_bytes = 0;
        bool attempted = false;
        std::vector<std::uint8_t> memory;
        ScratchMapping mapping;
        std::span<const std::uint8_t> bytes() const {
            return memory.empty() ? mapping.bytes() : std::span<const std::uint8_t>(memory);
        }
    };
    std::array<Tile, 1u << (32 - source_tile_shift)> tiles_;
    std::vector<std::uint32_t> group_lookup_;
    const std::size_t memory_limit_;
    std::size_t resident_ = 0;
    bool spill_failed_ = false;
    bool build(const Image &image, Tile &tile, std::uint64_t &work);
};
}
