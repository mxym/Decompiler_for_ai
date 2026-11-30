#include "session_search.hpp"
#include "search_blocks.hpp"
#include <atomic>
#include <stdexcept>
#include <thread>
#ifdef _WIN32
#include <windows.h>
#else
#include <unistd.h>
#endif

namespace dfa {
namespace {
unsigned worker_count() {
    static const auto count = std::clamp(std::thread::hardware_concurrency(), 1u, 8u);
    return count;
}
} // namespace

SessionSearch::ReadMode SessionSearch::read_mode(std::size_t length) {
    if (length < tile_size)
        return ReadMode::Local;
#ifdef _WIN32
    MEMORYSTATUSEX memory{};
    memory.dwLength = sizeof(memory);
    if (GlobalMemoryStatusEx(&memory)) {
        if (length <= memory.ullAvailPhys / 2 && worker_count() > 1)
            return ReadMode::Parallel;
        if (length >= memory.ullTotalPhys)
            return ReadMode::Disk;
    }
#elif defined(_SC_AVPHYS_PAGES)
    const auto pages = sysconf(_SC_AVPHYS_PAGES), page_size = sysconf(_SC_PAGESIZE);
    if (pages > 0 && page_size > 0 && length / static_cast<std::size_t>(page_size) < std::size_t(pages) / 2 &&
        worker_count() > 1)
        return ReadMode::Parallel;
#endif
    return ReadMode::Buffered;
}

SessionSearch::SessionSearch(std::span<const std::uint8_t> bytes, GpuMode gpu, bool fold, std::size_t offset,
                             const MappedFile *file, const search_detail::BlockIndex *index)
    : data(bytes), mode(gpu), ignore_case(fold), file_offset(offset), source(file),
      source_offset(file && !bytes.empty() ? static_cast<std::size_t>(bytes.data() - file->bytes().data()) : 0),
      access(read_mode(bytes.size())), block_index(index) {
    if (file && bytes.size() >= (8u << 20))
        allocated = file->allocated_ranges();
}

bool SessionSearch::emit(NativeAnswer &out, unsigned k, std::size_t at, unsigned limit) {
    next[k] = at + patterns[k]->size();
    out.hits.push_back({file_offset + at, k ? std::string_view("utf16le") : narrow_encoding});
    if (out.hits.size() < limit)
        return false;
    cursor = at; // Another encoding can match at the very same offset.
    out.limited = true;
    return true;
}
template<class Match>
bool SessionSearch::visit_hits(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t first,
                               std::size_t end, Match match) const {
    auto pos = first - base;
    const auto stop = end - base;
#if defined(DFA_SEARCH_TARGET_AVX2)
    const auto longest = std::max(patterns[0]->size(), patterns[1]->size());
    if (patterns[1]->size() && longest <= 256 && longest <= bytes.size() && search_detail::has_search_avx2()) {
        const auto last = std::min(stop, bytes.size() - longest + 1);
        const auto a = patterns[0]->anchors(), b = patterns[1]->anchors();
        while (pos < last) {
            auto lanes = search_detail::avx2_pair_candidates(bytes.data(), pos, last, a, b, ignore_case);
            if (!lanes)
                break;
            while (lanes) {
                const auto lane = pos + std::countr_zero(lanes);
                for (unsigned k = 0; k < 2; ++k)
                    if (base + lane >= next[k] && patterns[k]->matches(bytes.data() + lane) &&
                        match(k, base + lane))
                        return true;
                lanes &= lanes - 1;
            }
            pos += 32;
        }
    }
#endif
    auto find = [&](unsigned k) { return patterns[k]->find(bytes, std::max(base + pos, next[k]) - base, stop); };
    std::array<std::size_t, 2> positions{find(0), find(1)};
    while (true) {
        const unsigned k = positions[1] < positions[0];
        const auto hit = positions[k];
        if (hit == std::string_view::npos)
            return false;
        if (match(k, base + hit))
            return true;
        positions[k] = find(k);
    }
}

bool SessionSearch::scan_bytes(NativeAnswer &out, std::span<const std::uint8_t> bytes, std::size_t base,
                               std::size_t end, unsigned limit) {
    return visit_hits(bytes, base, cursor, end, [&](unsigned k, std::size_t at) { return emit(out, k, at, limit); });
}
std::span<const std::uint8_t> SessionSearch::read_window(std::size_t at, std::size_t length) {
    if (at >= input_begin && at + length <= input_end)
        return std::span(input).subspan(at - input_begin, length);
    const auto kept = at >= input_begin && at < input_end ? input_end - at : 0;
    if (kept)
        std::memmove(input.data(), input.data() + (at - input_begin), kept);
    if (input.size() < length)
        input.resize(length);
    if (!source->read_at(source_offset + at + kept, std::span(input).subspan(kept, length - kept))) {
        source = nullptr;
        input_end = input_begin = 0;
        return {};
    }
    input_begin = at;
    input_end = at + length;
    return std::span(input).first(length);
}

bool SessionSearch::scan_cpu(NativeAnswer &out, std::size_t end, unsigned limit) {
    if (source && (access == ReadMode::Buffered || access == ReadMode::Disk) && mode != GpuMode::On &&
        cursor >= probe_size && (!filtered || end - cursor >= read_size)) {
        const auto begin = filtered ? std::max(probe_size, candidates[range_index].first) : probe_size;
        const auto stride = std::max(read_size, lookahead);
        while (cursor < end) {
            const auto block = cursor / stride * stride;
            const auto base = std::max(begin, block);
            const auto stop = std::min(end, block + std::min(stride, data.size() - block));
            const auto length = stop - base + std::min(lookahead, data.size() - stop);
            const auto bytes = read_window(base, length);
            if (bytes.empty())
                break;
            if (scan_bytes(out, bytes, base, stop, limit))
                return true;
            cursor = stop;
        }
        if (cursor == end)
            return false;
    }
    return scan_bytes(out, data, 0, end, limit);
}

#ifdef _WIN32
bool SessionSearch::scan_disk(NativeAnswer &out, std::size_t end, unsigned limit) {
    auto resume_at = source_offset + cursor;
    auto visit = [&](std::span<const std::uint8_t> bytes, std::size_t origin, std::size_t first, std::size_t last) {
        const auto trim = origin < source_offset ? source_offset - origin : 0;
        cursor = origin + first - source_offset;
        const auto stop = origin + last - source_offset;
        if (scan_bytes(out, bytes.subspan(trim), origin + trim - source_offset, stop, limit)) {
            // Nearby pages can reuse an ordinary read window after the queue closes.
            dense_end = cursor + std::min(read_size, end - cursor);
            return true;
        }
        cursor = stop;
        return false;
    };
    if (source->read_disk_windows(resume_at, source_offset + end, lookahead, visit))
        return true;
    cursor = resume_at - source_offset;
    access = ReadMode::Buffered;
    return false;
}
#endif

std::size_t SessionSearch::first_parallel(std::size_t first, std::size_t end) const {
    constexpr std::size_t stride = 512u << 10;
    const auto blocks = 1 + (end - first - 1) / stride;
    std::atomic_size_t claim{0}, best{end};
    auto scan = [&] {
        for (;;) {
            const auto id = claim.fetch_add(1, std::memory_order_relaxed);
            if (id >= blocks)
                return;
            const auto lo = first + id * stride;
            auto bound = best.load(std::memory_order_relaxed);
            if (lo >= bound)
                return;
            const auto hi = std::min(bound, lo + std::min(stride, end - lo));
            auto hit = std::string_view::npos;
            visit_hits(data, 0, lo, hi, [&](unsigned, std::size_t at) {
                hit = at;
                return true;
            });
            while (hit < bound && !best.compare_exchange_weak(bound, hit, std::memory_order_relaxed)) {}
        }
    };
    const auto workers = std::min<std::size_t>(worker_count(), blocks);
    std::array<std::jthread, 7> threads;
    for (std::size_t i = 1; i < workers; ++i) {
        try {
            threads[i - 1] = std::jthread(scan);
        } catch (const std::system_error &) {
            break;
        }
    }
    scan();
    for (auto &thread : threads)
        if (thread.joinable())
            thread.join();
    return best.load(std::memory_order_relaxed);
}
std::optional<bool> SessionSearch::scan_gpu(gpu::Device &d, NativeAnswer &out, std::size_t base, std::size_t end,
                                            unsigned limit) {
    const bool short_extent = filtered && end - cursor < tile_size / 4;
    if (short_extent)
        base = cursor;
    const auto id = base / tile_size;
    const auto available = std::min(data.size() - base, (short_extent ? end - base : tile_size) + halo);
    const auto slots = d.resident_budget / (tile_size + halo + 15);
    gpu::Buffer *tile = &scratch;
    bool upload = true;
    if (!short_extent && id < slots) {
        if (resident.size() <= id)
            resident.resize(id + 1);
        tile = &resident[id];
        upload = !tile->value;
    } else if (mode != GpuMode::On) {
        return scan_cpu(out, end, limit);
    }
    if (upload) {
        auto bytes = data.subspan(base, available);
        if (source && !filtered && !input.empty()) {
            const auto buffered = read_window(base, available);
            if (!buffered.empty())
                bytes = buffered;
        }
        if (!d.reserve(*tile, available + 15, CL_MEM_READ_ONLY) || !d.write(*tile, bytes.data(), available)) {
            tile->reset();
            return {};
        }
    }
    if (words_dirty) {
        const auto n = words.size() * sizeof(words.front());
        if (!d.reserve(terms, n, CL_MEM_READ_ONLY) || !d.write(terms, words.data(), n))
            return {};
        words_dirty = false;
    }
    const auto first = static_cast<cl_uint>(cursor - base), last = static_cast<cl_uint>(end - base);
    const cl_uint n0 = static_cast<cl_uint>(patterns[0]->size()), n1 = static_cast<cl_uint>(patterns[1]->size());
    if (!d.reserve(offsets, (capacity + 1) * sizeof(cl_uint), CL_MEM_READ_WRITE) ||
        !d.fill(offsets, 0, sizeof(cl_uint)) ||
        !d.run(gpu::Task::Search, (last - first + 15) / 16, tile->value, first, last, static_cast<cl_uint>(available),
               terms.value, n0, n1, offsets.value, static_cast<cl_uint>(capacity)))
        return {};
    cl_uint total;
    if (!d.read(offsets, &total, sizeof(total)))
        return {};
    // Dense results are cheaper to regenerate in sorted order than to copy in full.
    if (total > capacity) {
        dense_end = end;
        return scan_cpu(out, end, limit);
    }
    found.resize(total);
    if (total && !d.read(offsets, found.data(), total * sizeof(cl_uint), sizeof(cl_uint)))
        return {};
    std::sort(found.begin(), found.end());
    found_base = base;
    found_end = end;
    found_pos = 0;
    return consume_hits(out, limit);
}
bool SessionSearch::consume_hits(NativeAnswer &out, unsigned limit) {
    while (found_pos < found.size()) {
        const auto packed = found[found_pos++];
        const auto pos = found_base + (packed >> 1);
        const auto k = packed & 1;
        if (pos >= next[k] && emit(out, k, pos, limit))
            return true;
    }
    found_end = 0;
    return false;
}
NativeAnswer SessionSearch::query(std::string_view word, std::uint32_t limit, bool resume) {
    NativeAnswer out;
    if (resume && !active) {
        out.error = "search-next requires a previous search";
        return out;
    }
    if (!resume) {
        if (word.empty()) {
            out.error = "expected search text";
            return out;
        }
        // Crossing an excluded range does not warm its bytes for a later query.
        previous_scan = std::max(previous_scan, cursor - skipped_bytes);
        narrow_encoding =
            std::all_of(word.begin(), word.end(), [](unsigned char c) { return c < 128; }) ? "ascii" : "utf8";
        patterns[0].emplace(word, ignore_case, false);
        patterns[1].emplace(word, ignore_case, true);
        std::size_t longest = 0;
        for (const auto &p : patterns)
            if (p->size() <= data.size())
                longest = std::max(longest, p->size());
        lookahead = longest ? longest - 1 : 0;
        filtered = false;
        range_index = 0;
        candidates.clear();
        if (allocated && word.find_first_not_of('\0') != std::string_view::npos) {
            filtered = true;
            for (const auto &[a, b] : *allocated) {
                const auto lo = std::max(source_offset, a - std::min(a, lookahead));
                const auto hi = std::min(source_offset + data.size(), b);
                if (lo >= hi)
                    continue;
                if (!candidates.empty() && lo - source_offset <= candidates.back().second)
                    candidates.back().second = std::max(candidates.back().second, hi - source_offset);
                else
                    candidates.emplace_back(lo - source_offset, hi - source_offset);
            }
        } else if (block_index) {
            std::array<search_detail::BlockMask, 2> masks;
            std::size_t count = 0;
            for (const auto &pattern : patterns)
                if (pattern->size())
                    masks[count++] = block_index->query_mask(*pattern);
            if (auto selected = block_index->select(std::span(masks).first(count), file_offset,
                                                    file_offset + data.size())) {
                candidates = std::move(selected->ranges);
                filtered = true;
            }
        }
        words.clear();
        if (std::max(patterns[0]->size(), patterns[1]->size()) <= halo + 1)
            for (const auto &p : patterns)
                p->append_gpu_word(words);
        words_dirty = true;
        anchors_sampled = false;
        next = {};
        cursor = longest ? 0 : data.size();
        skipped_bytes = cursor;
        dense_end = found_end = 0;
        active = true;
    }
    while (cursor < data.size()) {
        if (found_end) {
            const auto end = found_end;
            if (consume_hits(out, limit))
                return out;
            cursor = end;
            continue;
        }
        if (cursor < dense_end) {
            if (scan_cpu(out, dense_end, limit))
                return out;
            cursor = dense_end;
            continue;
        }
        auto range_end = data.size();
        if (filtered) {
            while (range_index < candidates.size() && candidates[range_index].second <= cursor)
                ++range_index;
            if (range_index == candidates.size()) {
                skipped_bytes += data.size() - cursor;
                cursor = data.size();
                break;
            }
            const auto start = std::max(cursor, candidates[range_index].first);
            skipped_bytes += start - cursor;
            cursor = start;
            range_end = candidates[range_index].second;
        }
        const auto base = cursor / tile_size * tile_size;
        auto end = base + std::min(tile_size, data.size() - base);
        end = std::min(end, range_end);
        const bool probe = mode != GpuMode::On && cursor < probe_size;
        if (probe)
            end = std::min(end, probe_size);
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (!probe && !anchors_sampled && mode != GpuMode::On && end - cursor >= 4096) {
            anchors_sampled = true;
            if (!words.empty() && search_detail::has_search_avx2()) {
                std::array<unsigned, 256> counts{};
                for (const auto c : data.subspan(cursor, 4096))
                    ++counts[ignore_case ? search_detail::folded(c) : c];
                for (auto &p : patterns)
                    p->choose_anchor(counts);
            }
        }
#endif
        const bool eligible =
            !words.empty() && !failed &&
            (mode == GpuMode::On || (!probe && previous_scan >= tile_size && end - cursor >= (1u << 20)));
        auto *d = eligible ? gpu::Device::get(mode) : nullptr;
        if (d && (mode == GpuMode::On || base / tile_size < d->resident_budget / (tile_size + halo + 15))) {
            if (auto page = scan_gpu(*d, out, base, end, limit)) {
                if (*page)
                    return out;
                cursor = end;
                continue;
            }
            if (mode == GpuMode::On)
                throw std::runtime_error("GPU string search failed");
            failed = true;
            resident.clear();
        }
        const bool bulk_cpu = !probe && !filtered && mode != GpuMode::On;
#ifdef _WIN32
        if (bulk_cpu && access == ReadMode::Disk && source && range_end - cursor >= read_size && lookahead <= read_size) {
            if (scan_disk(out, range_end, limit))
                return out;
            continue;
        }
#endif
        if (bulk_cpu && access == ReadMode::Parallel && range_end - cursor >= (4u << 20)) {
            // Search candidate starts independently, then emit in file order. Stop
            // at a bounded distance to give a warming accelerator another turn.
            const auto stop = cursor + std::min<std::size_t>(128u << 20, range_end - cursor);
            cursor = first_parallel(cursor, stop);
            if (cursor < stop)
                dense_end = cursor + std::min<std::size_t>(256u << 10, range_end - cursor);
            continue;
        }
        if (scan_cpu(out, end, limit))
            return out;
        cursor = end;
    }
    return out;
}
} // namespace dfa
