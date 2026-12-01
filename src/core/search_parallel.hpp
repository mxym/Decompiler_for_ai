#pragma once
#include "search_pattern.hpp"
#include <atomic>
#include <condition_variable>
#include <mutex>
#include <thread>
#include <type_traits>

namespace dfa::search_detail {
inline unsigned search_workers() {
    static const auto count = std::clamp(std::thread::hardware_concurrency(), 1u, 8u);
    return count;
}

// Claim independent candidate starts. The full byte view includes the tail of
// a match crossing a claim boundary. Only the foreground emits ordered hits.
class ParallelSearch {
    struct Job {
        std::span<const std::uint8_t> bytes;
        std::size_t base, first, end;
        std::array<const Pattern *, 2> patterns;
        std::array<std::size_t, 2> next;
        bool fold;
        std::atomic_size_t claim{0}, best{end};

        void scan() {
            constexpr std::size_t stride = 512u << 10;
            const auto blocks = 1 + (end - first - 1) / stride;
            for (;;) {
                const auto id = claim.fetch_add(1, std::memory_order_relaxed);
                if (id >= blocks) return;
                const auto lo = first + id * stride;
                auto bound = best.load(std::memory_order_relaxed);
                if (lo >= bound) return;
                const auto hi = lo + std::min(stride, bound - lo);
                visit_pair(bytes, base, lo, hi, patterns, next, fold, [&](unsigned, std::size_t at) {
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
    ParallelSearch() {
        threads.reserve(search_workers() - 1);
        for (unsigned i = 1; i < search_workers(); ++i) {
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
                      Work foreground) {
        if (begin == end) { foreground(); return end; }
        Job current{bytes, base, begin, end, patterns, {next[0], next[1]}, fold};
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
    template<class Visit> void each_index(std::size_t count,const Visit &visit) {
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
        current.scan();
        wait();
    }
};
} // namespace dfa::search_detail
