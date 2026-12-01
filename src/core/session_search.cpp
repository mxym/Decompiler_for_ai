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

void SessionSearch::select_range(std::span<const std::uint8_t> bytes, std::size_t offset,
                                 const MappedFile *file, const search_detail::BlockIndex *index) {
    data = bytes;
    file_offset = offset;
    source = file;
    source_offset = file && !bytes.empty() ? static_cast<std::size_t>(bytes.data() - file->bytes().data()) : 0;
    access = read_mode(bytes.size());
    block_index = index;
    input_begin = input_end = 0;
    active = false;
    if (file && !allocation_checked && bytes.size() >= (8u << 20)) {
        allocated = file->allocated_ranges();
        allocation_checked = true;
    }
}

std::size_t SessionSearch::page_end(std::size_t at) const {
    return at + std::min(read_size - at % read_size, data.size() - at);
}

bool SessionSearch::emit(NativeAnswer &out, unsigned k, std::size_t at, unsigned limit) {
    if (out.hits.empty())
        delivery_end = page_end(at);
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
    return search_detail::visit_pair(bytes, base, first - base, end - base, {&*patterns[0], &*patterns[1]}, next,
                                     ignore_case, [&](unsigned k, std::size_t pos) { return match(k, base + pos); });
}

bool SessionSearch::scan_bytes(NativeAnswer &out, std::span<const std::uint8_t> bytes, std::size_t base,
                               std::size_t end, unsigned limit) {
    while (cursor < end && cursor < delivery_end) {
        const auto stop = std::min(end, page_end(cursor));
        if (visit_hits(bytes, base, cursor, stop, [&](unsigned k, std::size_t at) { return emit(out, k, at, limit); }))
            return true;
        cursor = stop;
    }
    return false;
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
        while (cursor < end && cursor < delivery_end) {
            const auto block = cursor / stride * stride;
            const auto base = std::max(begin, block);
            const auto stop = std::min(end, block + std::min(stride, data.size() - block));
            const auto length = stop - base + std::min(lookahead, data.size() - stop);
            const auto bytes = read_window(base, length);
            if (bytes.empty())
                break;
            if (scan_bytes(out, bytes, base, stop, limit))
                return true;
        }
    }
    return scan_bytes(out, data, 0, end, limit);
}

#ifdef _WIN32
bool SessionSearch::scan_disk(NativeAnswer &out, unsigned limit, gpu::Device *device) {
    auto resume_at = source_offset + cursor;
    auto visit = [&](std::span<const std::uint8_t> bytes, std::size_t origin, std::size_t first, std::size_t last) {
        cursor = origin + first - source_offset;
        const auto stop = origin + last - source_offset;
        const auto window = bytes.subspan(first);
        if (device) {
            if (auto page = scan_gpu(*device, out, cursor, stop, limit, window))
                return *page || cursor >= delivery_end;
            if (mode == GpuMode::On)
                throw std::runtime_error("GPU string search failed");
            failed = true;
            resident.clear();
            device = nullptr;
        }
        const auto base = cursor;
        if (scan_bytes(out, window, base, stop, limit)) {
            dense_end = stop;
            return true;
        }
        return cursor >= delivery_end;
    };
    if (source->read_disk_windows(resume_at, source_offset + data.size(), lookahead, visit))
        return out.limited;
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
                                            unsigned limit, std::span<const std::uint8_t> streamed) {
    const bool short_extent = !streamed.empty() || (filtered && end - cursor < tile_size / 4);
    if (short_extent)
        base = cursor;
    const auto id = base / tile_size;
    const auto owned = short_extent ? end - base : std::min(tile_size, data.size() - base);
    const auto overlap = short_extent ? lookahead : std::max(lookahead, halo);
    const auto available = owned + std::min(overlap, data.size() - base - owned);
    const auto slots = d.resident_budget / (tile_size + halo + 15);
    gpu::Buffer *tile = &scratch;
    ResidentTile *cached = nullptr;
    bool upload = true;
    if (!short_extent && overlap == halo && id < slots) {
        if (resident.size() <= id)
            resident.resize(id + 1);
        cached = &resident[id];
        tile = &cached->buffer;
        upload = !tile->value || cached->offset != file_offset + base || cached->length < available;
    }
    auto bytes = streamed.empty() ? data.subspan(base, available) : streamed.first(available);
    if (upload) {
        if (streamed.empty() && source && !filtered && (access == ReadMode::Buffered || access == ReadMode::Disk)) {
            const auto buffered = read_window(base, available);
            if (!buffered.empty())
                bytes = buffered;
        }
        if (!d.reserve(*tile, available + 15, CL_MEM_READ_ONLY) || !d.write(*tile, bytes.data(), available)) {
            tile->reset();
            return {};
        }
        if (cached) {
            cached->offset = file_offset + base;
            cached->length = available;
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
               terms.value, n0, n1, static_cast<cl_uint>(patterns[0]->anchor_offset()),
               static_cast<cl_uint>(patterns[1]->anchor_offset()), offsets.value, static_cast<cl_uint>(capacity)))
        return {};
    // A sparse tile usually fits in this single readback, including the count.
    std::array<cl_uint, 9> head;
    if (!d.read(offsets, head.data(), sizeof(head)))
        return {};
    const auto total = head[0];
    // Dense results are cheaper to regenerate in sorted order than to copy in full.
    if (total > capacity) {
        dense_end = end;
        return scan_bytes(out, bytes, base, end, limit);
    }
    found.resize(total);
    const auto copied = std::min<std::size_t>(total, head.size() - 1);
    std::copy_n(head.data() + 1, copied, found.begin());
    if (total > copied && !d.read(offsets, found.data() + copied, (total - copied) * sizeof(cl_uint),
                                  (copied + 1) * sizeof(cl_uint)))
        return {};
    std::sort(found.begin(), found.end());
    found_base = base;
    found_end = end;
    found_pos = 0;
    return consume_hits(out, limit);
}
bool SessionSearch::consume_hits(NativeAnswer &out, unsigned limit) {
    while (found_pos < found.size()) {
        const auto packed = found[found_pos];
        const auto pos = found_base + (packed >> 1);
        if (pos >= delivery_end)
            break;
        ++found_pos;
        const auto k = packed & 1;
        if (pos >= next[k] && emit(out, k, pos, limit))
            return true;
    }
    cursor = std::min(found_end, delivery_end);
    if (cursor == found_end)
        found_end = 0;
    return false;
}
bool SessionSearch::SavedQuery::project(std::size_t begin,std::size_t end,std::vector<NativeAnswer::Hit> &result) const {
    if (end-offset>verified) return false;
    const auto width=[&](const auto &hit){return hit.encoding=="utf16le" ? wide_size : word.size();};
    auto it=hits.begin();
    for (;it!=hits.end() && it->offset<begin;++it) {
        // Starting inside a greedy match can expose previously skipped,
        // overlapping matches of that encoding, even far beyond this boundary.
        if (begin-it->offset<width(*it)) return false;
    }
    result.clear();
    for (;it!=hits.end() && it->offset<end;++it)
        if (width(*it)<=end-it->offset) result.push_back(*it);
    return true;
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
        active = true;
        saved_slot = saved_count;
        replay_pos = 0;
        projected = false;
        if (word.size() <= (16u << 10)) {
            const auto end=file_offset+data.size();
            std::size_t start=0;
            for (std::size_t i=0;i<saved.size();++i) {
                const auto &entry=saved[i];
                if (entry.word!=word || entry.offset>file_offset || end-entry.offset>entry.length) continue;
                if (entry.offset==file_offset && entry.length==data.size()) {
                    saved_slot=i;
                    if (entry.complete) break;
                } else if (entry.project(file_offset,end,subset)) {
                    saved_slot=i;
                    projected=true;
                    break;
                }
                const auto first=entry.offset+entry.first;
                if (first>file_offset) start=std::max(start,std::min(first,end)-file_offset);
            }
            if (saved_slot == saved_count) {
                const auto oldest=std::min_element(saved.begin(),saved.end(),
                    [](const auto &a,const auto &b){return a.last_used<b.last_used;});
                saved_slot=static_cast<std::size_t>(oldest-saved.begin());
                auto &entry = saved[saved_slot];
                entry.word = word;
                entry.offset = file_offset;
                entry.length = data.size();
                entry.first = 0;
                entry.complete = false;
            }
            saved[saved_slot].last_used=++use_order;
            if (!projected && !saved[saved_slot].complete) {
                auto &entry=saved[saved_slot];
                entry.first=std::max(entry.first,start);
                entry.hits.clear();
                entry.verified=0;
            }
        }
    }
    auto *entry = saved_slot < saved_count ? &saved[saved_slot] : nullptr;
    if (entry && (projected || entry->complete)) {
        const auto &hits = projected ? subset : entry->hits;
        const auto begin = replay_pos;
        if (begin < hits.size()) {
            const auto end = file_offset + page_end(static_cast<std::size_t>(hits[begin].offset - file_offset));
            do {
                ++replay_pos;
            } while (replay_pos < hits.size() && replay_pos - begin < limit && hits[replay_pos].offset < end);
            out.hits.assign(hits.begin() + begin, hits.begin() + replay_pos);
            out.limited = replay_pos < hits.size();
        }
        return out;
    }
    out = scan(word, limit, resume, entry ? entry->first : 0);
    if (entry && entry->hits.size() <= saved_hit_limit) {
        if (!resume) entry->wide_size=patterns[1]->size();
        if (entry->hits.empty() && !out.hits.empty())
            entry->first = static_cast<std::size_t>(out.hits.front().offset - file_offset);
        // One extra entry marks overflow. No additional hits are saved for a dense word.
        const auto keep = std::min(out.hits.size(), saved_hit_limit + 1 - entry->hits.size());
        entry->hits.insert(entry->hits.end(), out.hits.begin(), out.hits.begin() + keep);
        // cursor itself may still have a second, undelivered encoding. After
        // overflow the extra hit bounds the prefix with a complete match list.
        entry->verified=entry->hits.size()>saved_hit_limit ?
            static_cast<std::size_t>(entry->hits[saved_hit_limit].offset-file_offset) : (out.limited ? cursor : data.size());
        if (!out.limited && entry->hits.size() <= saved_hit_limit) {
            entry->complete = true;
            replay_pos = entry->hits.size();
        }
    }
    return out;
}

NativeAnswer SessionSearch::scan(std::string_view word, unsigned limit, bool resume, std::size_t start) {
    NativeAnswer out;
    if (!resume) {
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
        if (mode != GpuMode::Off && !failed &&
            std::max(patterns[0]->size(), patterns[1]->size()) <= UINT32_MAX - tile_size - 15)
            for (const auto &p : patterns)
                p->append_gpu_word(words);
        words_dirty = true;
        anchors_sampled = false;
        next = {};
        cursor = longest ? start : data.size();
        dense_end = found_end = 0;
    }
    delivery_end = data.size();
    while (cursor < data.size()) {
        auto range_end = data.size();
        if (filtered) {
            while (range_index < candidates.size() && candidates[range_index].second <= cursor)
                ++range_index;
            if (range_index == candidates.size()) {
                cursor = data.size();
                break;
            }
            cursor = std::max(cursor, candidates[range_index].first);
            range_end = candidates[range_index].second;
        }
        if (cursor >= delivery_end) {
            out.limited = true;
            return out;
        }
        range_end = std::min(range_end, delivery_end);
        if (found_end) {
            if (consume_hits(out, limit))
                return out;
            continue;
        }
        if (cursor < dense_end) {
            if (scan_cpu(out, std::min(dense_end, range_end), limit))
                return out;
            continue;
        }
        const auto base = cursor / tile_size * tile_size;
        auto end = base + std::min(tile_size, data.size() - base);
        end = std::min(end, range_end);
        auto *device = !words.empty() && !failed ? gpu::Device::get(mode) : nullptr;
        const bool probe = !device && cursor < probe_size;
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (!device && !probe && !anchors_sampled && end - cursor >= 4096) {
            anchors_sampled = true;
            if (search_detail::has_search_avx2()) {
                std::array<unsigned, 256> counts{};
                for (const auto c : data.subspan(cursor, 4096))
                    ++counts[ignore_case ? search_detail::folded(c) : c];
                for (auto &p : patterns)
                    p->choose_anchor(counts);
            }
        }
#endif
#ifdef _WIN32
        if (!probe && !filtered && access == ReadMode::Disk && source && range_end - cursor >= read_size &&
            lookahead <= read_size &&
            (!device || lookahead > halo || base / tile_size >= device->resident_budget / (tile_size + halo + 15))) {
            if (scan_disk(out, limit, device))
                return out;
            continue;
        }
#endif
        if (device) {
            if (auto page = scan_gpu(*device, out, base, end, limit)) {
                if (*page)
                    return out;
            } else {
                if (mode == GpuMode::On)
                    throw std::runtime_error("GPU string search failed");
                failed = true;
                resident.clear();
            }
            continue;
        }
        if (probe)
            end = std::min(end, probe_size);
        const bool bulk_cpu = !probe && !filtered;
        if (bulk_cpu && access == ReadMode::Parallel && range_end - cursor >= (4u << 20)) {
            // Search candidate starts independently, then emit in file order. Stop
            // at a bounded distance so an early match can be returned immediately.
            const auto stop = cursor + std::min<std::size_t>(128u << 20, range_end - cursor);
            cursor = first_parallel(cursor, stop);
            if (cursor < stop)
                dense_end = cursor + std::min<std::size_t>(256u << 10, range_end - cursor);
            continue;
        }
        if (scan_cpu(out, end, limit))
            return out;
    }
    return out;
}
} // namespace dfa
