#pragma once
#include <algorithm>
#include <cstddef>
#include <utility>
#include <vector>

namespace dfa::search_detail {
// Sorted, disjoint candidates. If a highly fragmented file fills the directory,
// read across small holes instead of discarding all known holes. The remaining
// gaps are wider than span / (budget / 2), so the directory cannot fill twice.
template<std::size_t budget = 1u << 20>
class SearchExtents {
    static_assert(budget >= 4);
    std::size_t span, gap = 0;
public:
    std::vector<std::pair<std::size_t,std::size_t>> ranges;
    explicit SearchExtents(std::size_t length) : span(length) {}
    void append(std::size_t lo, std::size_t hi) {
        if (lo >= hi) return;
        if (!ranges.empty() && lo - std::min(lo, gap) <= ranges.back().second) {
            ranges.back().second = std::max(ranges.back().second, hi);
            return;
        }
        ranges.emplace_back(lo, hi);
        if (ranges.size() != budget) return;
        gap = span / (budget / 2);
        std::size_t last = 0;
        for (std::size_t i = 1; i < ranges.size(); ++i) {
            if (ranges[i].first - ranges[last].second <= gap)
                ranges[last].second = ranges[i].second;
            else
                ranges[++last] = ranges[i];
        }
        ranges.resize(last + 1);
    }
};
} // namespace dfa::search_detail
