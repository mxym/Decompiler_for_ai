#pragma once
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace dfa {
namespace native { struct Image; }
namespace search_detail {
struct SearchSelection {
    using Range=std::pair<std::size_t,std::size_t>; // file offset, size
    std::vector<Range> ranges;
    std::string error;
    bool partial=false;
    // Nonempty for fragmented or reordered backing records. Ranges
    // always stay in RVA order for searches of captured memory.
    std::vector<std::uint32_t> rvas;
    bool unique_offsets=false;
    bool ordered_runs=false; // Isolated RVAs in increasing file order.
    std::size_t offset(std::size_t rva) const;
};

struct CapturedWindow {
    std::size_t index=0,skip=0,base=0,starts=0;
    std::span<const std::uint8_t> bytes;
    std::vector<std::uint8_t> buffer;
    void advance(const SearchSelection &view,std::size_t count) {
        skip+=count;
        while (index<view.ranges.size() && skip>=view.ranges[index].second) {
            skip-=view.ranges[index].second;
            ++index;
        }
    }
    bool read(const SearchSelection &view,std::span<const std::uint8_t> data,std::size_t ahead,
              std::size_t step=1u<<20);
};
SearchSelection search_selection(const native::Image &image,std::string_view where);
SearchSelection search_selection(std::span<const std::uint8_t> data,std::string_view where,std::string_view module);
} // namespace search_detail
} // namespace dfa
