#pragma once
#include "search_parallel.hpp"
#include "search_selection.hpp"
#include <optional>

namespace dfa::search_detail {
// Count captured bytes, not gaps in the module. A chunk can contain several
// runs. CapturedWindow ends each comparison at a missing virtual address.
struct CapturedPlan {
    static constexpr std::size_t step=256u<<10, batch=64;
    struct Chunk {
        std::size_t index,skip,size;
        // Restore optional context to the left of the chunk, stopping
        // at a hole even when the records touch in the file.
        std::size_t seek(CapturedWindow &block,const SearchSelection &view,std::size_t before=0) const {
            block.index=index;
            auto prefix=std::min(skip,before);
            block.skip=skip-prefix;
            while (block.index && prefix<before) {
                const auto prior=block.index-1;
                const auto count=view.ranges[prior].second;
                if (view.rvas[prior]+count!=view.rvas[block.index]) break;
                block.index=prior;
                const auto n=std::min(count,before-prefix);
                block.skip=count-n;
                prefix+=n;
            }
            return prefix;
        }
    };
    std::vector<Chunk> chunks;
    std::optional<ParallelSearch> pool;

    explicit CapturedPlan(const SearchSelection &view) {
        for (std::size_t i=0;i<view.ranges.size();++i) {
            const auto size=view.ranges[i].second;
            for (std::size_t skip=0;skip<size;) {
                if (chunks.empty() || chunks.back().size==step) chunks.push_back({i,skip,0});
                auto &n=chunks.back().size;
                const auto count=std::min(size-skip,step-n);
                n+=count;
                skip+=count;
            }
        }
    }

    // A worker can report an overlapping hit. The ordered scanner will
    // decide whether to keep it after committing the preceding starts.
    template<class Test>
    std::uint64_t candidates(const SearchSelection &view,std::span<const std::uint8_t> data,
                             std::size_t ahead,std::size_t begin,bool first_only,Test test) {
        if (!pool) pool.emplace();
        std::atomic_uint64_t found=0;
        pool->each_index(std::min(batch,chunks.size()-begin),[&](std::size_t i) noexcept {
            const auto bit=UINT64_C(1)<<i;
            if (first_only && (found.load(std::memory_order_relaxed)&(bit-1))) return;
            // Each worker borrows its own small join buffer. Only the
            // offsets and lengths in the selection survive between jobs.
            static thread_local CapturedWindow scratch;
            const auto &chunk=chunks[begin+i];
            chunk.seek(scratch,view);
            try {
                for (auto left=chunk.size;left;) {
                    if (!scratch.read(view,data,ahead,left) || test(scratch)) break;
                    left-=scratch.starts;
                    if (!left) return;
                }
            } catch (const std::bad_alloc &) {} // Retry in the ordered scan.
            found.fetch_or(bit,std::memory_order_relaxed);
        });
        return found.load(std::memory_order_relaxed);
    }
};
} // namespace dfa::search_detail
