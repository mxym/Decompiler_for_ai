#pragma once
#include "search_pattern.hpp"
#include "search_extents.hpp"
#include <atomic>
#include <charconv>
#include <condition_variable>
#include <cstdlib>
#include <mutex>
#include <semaphore>
#include <system_error>
#include <thread>
#include <type_traits>

namespace dfa::search_detail {
inline unsigned search_worker_limit() {
    static const auto count=[] {
        const auto available=std::clamp(std::thread::hardware_concurrency(),1u,32u);
        if (const auto *value=std::getenv("DFA_SEARCH_THREADS")) {
            unsigned limit=0;
            const auto end=value+std::char_traits<char>::length(value);
            const auto result=std::from_chars(value,end,limit);
            if (limit && result.ec==std::errc{} && result.ptr==end) return std::min(limit,available);
        }
        return available;
    }();
    return count;
}
inline unsigned search_workers() {
    // A 2 MiB buffered window has at most eight independent block probes.
    return std::min(search_worker_limit(),8u);
}

// One outstanding sequential read into the next window. The worker owns the
// reader until finish() or destruction, including early stops and exceptions.
template<class Read,class Destination=std::uint8_t *> class NextRead {
    std::counting_semaphore<2> requested{0};
    std::binary_semaphore ready{0};
    Destination dest{};
    std::size_t size=0;
    bool success=false;
    Read &read;
    std::jthread reader;
public:
    explicit NextRead(Read &input) : read(input) {
        try {
            reader=std::jthread([this](std::stop_token stopping) {
                for (;;) {
                    requested.acquire();
                    if (stopping.stop_requested()) return;
                    try { success=read(dest,size); }
                    catch (...) { success=false; }
                    ready.release();
                }
            });
        } catch (const std::system_error &) {}
        catch (const std::bad_alloc &) {}
    }
    ~NextRead() {
        if (reader.joinable()) {
            reader.request_stop();
            requested.release();
        }
    }
    void start(Destination where,std::size_t count) {
        dest=where;
        size=count;
        if (reader.joinable()) requested.release();
        else success=read(dest,size);
    }
    bool finish() {
        if (reader.joinable()) ready.acquire();
        return success;
    }
};

// Claim independent candidate starts. The full byte view includes the tail of
// a match crossing a claim boundary. Only the foreground emits ordered hits.
class ParallelSearch {
    using Range = std::pair<std::size_t,std::size_t>;
    struct Job {
        std::span<const std::uint8_t> bytes;
        std::size_t base, first, end;
        std::array<const Pattern *, 2> patterns;
        std::array<std::size_t, 2> next;
        bool fold;
        std::span<const Range> ranges;
        SparseView sparse;
        std::atomic_size_t claim{0}, best{end};

        void scan() {
            constexpr std::size_t stride = 512u << 10;
            const auto blocks = ranges.empty() ? 1 + (end - first - 1) / stride : ranges.size();
            for (;;) {
                const auto id = claim.fetch_add(1, std::memory_order_relaxed);
                if (id >= blocks) return;
                const auto lo = ranges.empty() ? first + id * stride : ranges[id].first;
                auto bound = best.load(std::memory_order_relaxed);
                if (lo >= bound) return;
                const auto hi = ranges.empty() ? lo + std::min(stride, bound - lo) : std::min(bound,ranges[id].second);
                const auto offset=ranges.empty() || sparse.allocated.empty() ? 0 : lo;
                auto view=bytes;
                if (!ranges.empty() && !sparse.allocated.empty()) {
                    const auto ahead=std::max(patterns[0]->size(),patterns[1]->size())-1;
                    view=sparse.read(bytes,lo,hi+std::min(ahead,bytes.size()-hi));
                }
                visit_pair(view,base+offset,lo-offset,hi-offset,patterns,next,fold,[&](unsigned, std::size_t at) {
                    at+=offset;
                    while (at < bound && !best.compare_exchange_weak(bound, at, std::memory_order_relaxed)) {}
                    return true;
                });
            }
        }
    };

    std::mutex mutex;
    std::condition_variable ready, finished;
    struct WorkItem { void *context=nullptr; void (*run)(void *)=nullptr; };
    WorkItem job;
    std::size_t generation = 0;
    unsigned pending = 0;
    bool stopping = false;
    std::vector<std::jthread> threads;

    void worker() {
        std::size_t seen = 0;
        std::unique_lock lock(mutex);
        for (;;) {
            ready.wait(lock, [&] { return stopping || seen != generation; });
            if (stopping) return;
            seen = generation;
            const auto current = job;
            lock.unlock();
            current.run(current.context);
            lock.lock();
            if (!--pending) finished.notify_one();
        }
    }

    template<class Task> void start(Task &current) {
        {
            std::lock_guard lock(mutex);
            job={&current,[](void *ptr){static_cast<Task *>(ptr)->scan();}};
            pending=static_cast<unsigned>(threads.size());
            ++generation;
        }
        ready.notify_all();
    }
    void wait() {
        std::unique_lock lock(mutex);
        finished.wait(lock,[&]{return !pending;});
        job={};
    }

public:
    static constexpr std::size_t window_size = 128u << 20;
    // A short foreground interval can overlap independent reads in the next
    // extents. Bound speculation on a cold mapping, even for a very early hit.
    static std::span<const Range> following_extents(std::span<const Range> ranges, std::size_t current) {
        constexpr std::size_t max_extent = 256u << 10;
        if (current >= ranges.size() || ranges[current].second-ranges[current].first > max_extent) return {};
        const auto tail=ranges.subspan(current+1);
        std::size_t n=0;
        while (n<tail.size() && n<256 && tail[n].second-tail[n].first<=max_extent) ++n;
        return n<search_workers() ? std::span<const Range>{} : tail.first(n);
    }
    // The first surviving run belongs to the foreground. Batch short
    // mapped runs behind it, without touching holes between candidates.
    static std::span<const Range> following_mapped(std::span<const Range> ranges,std::size_t current,
                                                   std::span<Range> batch) {
        constexpr std::size_t stride=512u<<10;
        std::size_t n=0;
        for (auto [lo,hi]:ranges.subspan(current+1)) {
            if (hi-lo>=4u<<20) break;
            while (lo<hi) {
                const auto end=lo+std::min(hi-lo,stride);
                batch[n++]={lo,end};
                if (n==batch.size()) return batch;
                lo=end;
            }
        }
        return batch.first(n);
    }
    explicit ParallelSearch(unsigned workers=search_workers()) {
        threads.reserve(workers-1);
        for (unsigned i = 1; i < workers; ++i) {
            try { threads.emplace_back([this] { worker(); }); }
            catch (const std::system_error &) { break; }
            catch (const std::bad_alloc &) { break; }
        }
    }
    ~ParallelSearch() {
        {
            std::lock_guard lock(mutex);
            stopping = true;
        }
        ready.notify_all();
        // Join before destroying the condition variables.
        threads.clear();
    }

    // The foreground may concurrently deliver the preceding GPU interval.
    // Snapshot the per-encoding cursors before that interval can advance them.
    template<class Work>
    std::size_t first(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t begin, std::size_t end,
                      std::array<const Pattern *, 2> patterns, std::span<const std::size_t, 2> next, bool fold,
                      Work foreground, std::span<const Range> ranges = {}, SparseView sparse = {}) {
        if (begin == end) { foreground(); return end; }
        Job current{bytes, base, begin, end, patterns, {next[0], next[1]}, fold, ranges,sparse};
        start(current);
        try {
            if (foreground()) current.best.store(begin, std::memory_order_relaxed);
            else current.scan();
        } catch (...) {
            current.best.store(begin, std::memory_order_relaxed);
            wait();
            throw;
        }
        wait();
        return current.best.load(std::memory_order_relaxed);
    }
    template<class Visit, class Foreground>
    void each_index(std::size_t count,const Visit &visit,Foreground foreground) {
        static_assert(std::is_nothrow_invocable_v<const Visit &,std::size_t>);
        struct Indices {
            std::size_t count;
            const Visit &visit;
            std::atomic_size_t next{0};
            void scan() {
                for (auto i=next.fetch_add(1,std::memory_order_relaxed);i<count;
                     i=next.fetch_add(1,std::memory_order_relaxed)) visit(i);
            }
        } current{count,visit};
        start(current);
        try {
            if (foreground()) current.next.store(count,std::memory_order_relaxed);
            else current.scan();
        } catch (...) {
            current.next.store(count,std::memory_order_relaxed);
            wait();
            throw;
        }
        wait();
    }
    template<class Visit> void each_index(std::size_t count,const Visit &visit) {
        each_index(count,visit,[]{return false;});
    }
};
} // namespace dfa::search_detail
