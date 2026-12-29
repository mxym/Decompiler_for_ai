#pragma once

#include "native_cache.hpp"
#include <array>
#include <memory>
#include <vector>

namespace dfa::native::xref {
// Region snapshots decoded from an existing directory can be written in
// address bands. A missing member has exactly the same meaning as a
// missing standalone file. It is never evidence for an empty result.
class RegionArchives {
public:
    static constexpr unsigned band_size=1024;
    static constexpr std::size_t file_limit=16u<<20;
    using Bytes=std::vector<std::uint8_t>;
    Bytes read(const std::filesystem::path &directory,std::uint32_t region);
    static std::filesystem::path path(const std::filesystem::path &directory,std::uint32_t band);
    static bool contains(const std::filesystem::path &directory,std::uint32_t region);
    struct Member {
        std::uint32_t id;
        CacheWrite *record;
    };
    // The streams borrow the caller's immutable indexes until save returns.
    static void save(const std::filesystem::path &directory,std::span<Member> members);
private:
    struct Entry { std::uint32_t offset=0,size=0; };
    struct Band {
        Bytes bytes;
        std::array<Entry,band_size> records{};
        std::uint64_t used=0;
    };
    static constexpr std::size_t capacity=64u<<20;
    std::array<std::unique_ptr<Band>,65536/band_size> bands_{};
    std::size_t retained_=0;
    std::uint64_t clock_=0;
};
} // namespace dfa::native::xref
