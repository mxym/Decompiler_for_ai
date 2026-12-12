#pragma once
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <new>
#include <span>
#include <utility>
#include <vector>

namespace dfa::search_detail {
using Extent = std::pair<std::size_t,std::size_t>;

struct SparseView {
    std::span<const Extent> allocated;
    std::size_t origin = 0;

    auto first_after(std::size_t pos) const {
        return std::partition_point(allocated.begin(),allocated.end(),
            [&](auto range){return range.second<=pos;});
    }

    // Translate the allocation directory into possible match starts. A
    // UTF-16LE character can start with a zero byte just before an extent.
    void candidates(std::vector<Extent> &out,std::size_t length,std::size_t ahead) const {
        const auto end=origin+length;
        for (auto it=first_after(origin);it!=allocated.end() && it->first<end;++it) {
            const auto [a,b]=*it;
            const auto lo=std::max(origin,a-std::min(a,ahead))-origin;
            const auto hi=std::min(end,b)-origin;
            if (!out.empty() && lo<=out.back().second)
                out.back().second=std::max(hi,out.back().second);
            else out.emplace_back(lo,hi);
        }
    }

    // Faulting even one byte just outside every extent can make the OS report
    // those holes as allocated on later queries. Supply known zeroes locally.
    void copy(std::span<const std::uint8_t> data,std::size_t start,std::span<std::uint8_t> out) const {
        const auto end=start+out.size();
        auto pos=start;
        for (auto it=first_after(origin+start);it!=allocated.end() && it->first<origin+end;++it) {
            const auto lo=std::max(origin+pos,it->first)-origin;
            const auto hi=std::min(origin+end,it->second)-origin;
            std::fill_n(out.data()+(pos-start),lo-pos,0);
            std::copy_n(data.data()+lo,hi-lo,out.data()+(lo-start));
            pos=hi;
        }
        std::fill_n(out.data()+(pos-start),end-pos,0);
    }

    // A borrowed scratch view lasts until the next read on this thread.
    std::span<const std::uint8_t> read(std::span<const std::uint8_t> data,
                                       std::size_t start,std::size_t end) const {
        const auto raw=data.subspan(start,end-start);
        if (raw.size()>(512u<<10)) return raw;
        auto it=first_after(origin+start);
        if (it!=allocated.end() && it->first<=origin+start && it->second>=origin+end) return raw;
        static thread_local std::vector<std::uint8_t> buffer;
        if (buffer.size()<raw.size()) {
            try { buffer.resize(raw.size()); }
            catch (const std::bad_alloc &) { return raw; }
        }
        auto view=std::span(buffer).first(raw.size());
        copy(data,start,view);
        return view;
    }
};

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
