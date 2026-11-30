#include "session_search.hpp"
#include "search_blocks.hpp"
#include <stdexcept>

namespace dfa {
bool SessionSearch::emit(NativeAnswer &out, unsigned k, std::size_t at, unsigned limit) {
    next[k] = at + patterns[k]->size();
    out.hits.push_back({file_offset + at, k ? std::string_view("utf16le") : narrow_encoding});
    if (out.hits.size() < limit)
        return false;
    cursor = at; // Another encoding can match at the very same offset.
    out.limited = true;
    return true;
}
bool SessionSearch::scan_cpu(NativeAnswer &out, std::size_t end, unsigned limit) {
#if defined(DFA_SEARCH_TARGET_AVX2)
    const auto longest = std::max(patterns[0]->size(), patterns[1]->size());
    if (patterns[1]->size() && longest <= 256 && longest <= data.size() && search_detail::has_search_avx2()) {
        const auto last = std::min(end, data.size() - longest + 1);
        const auto a = patterns[0]->anchors(), b = patterns[1]->anchors();
        while (cursor < last) {
            auto lanes = search_detail::avx2_pair_candidates(data.data(), cursor, last, a, b, ignore_case);
            if (!lanes)
                break;
            while (lanes) {
                const auto pos = cursor + std::countr_zero(lanes);
                for (unsigned k = 0; k < 2; ++k)
                    if (pos >= next[k] && patterns[k]->matches(data.data() + pos) && emit(out, k, pos, limit))
                        return true;
                lanes &= lanes - 1;
            }
            cursor += 32;
        }
    }
#endif
    auto find = [&](unsigned k) { return patterns[k]->find(data, std::max(cursor, next[k]), end); };
    std::array<std::size_t, 2> positions{find(0), find(1)};
    while (true) {
        const unsigned k = positions[1] < positions[0];
        const auto pos = positions[k];
        if (pos == std::string_view::npos)
            return false;
        if (emit(out, k, pos, limit))
            return true;
        positions[k] = find(k);
    }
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
    if (upload &&
        (!d.reserve(*tile, available + 15, CL_MEM_READ_ONLY) || !d.write(*tile, data.data() + base, available))) {
        tile->reset();
        return {};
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
        skipped_bytes = 0;
        narrow_encoding =
            std::all_of(word.begin(), word.end(), [](unsigned char c) { return c < 128; }) ? "ascii" : "utf8";
        patterns[0].emplace(word, ignore_case, false);
        patterns[1].emplace(word, ignore_case, true);
        filtered = false;
        range_index = 0;
        candidates.clear();
        if (allocated && word.find_first_not_of('\0') != std::string_view::npos) {
            filtered = true;
            const auto before = std::max(patterns[0]->size(), patterns[1]->size()) - 1;
            for (const auto &[a, b] : *allocated) {
                const auto lo = std::max(file_offset, a - std::min(a, before));
                const auto hi = std::min(file_offset + data.size(), b);
                if (lo >= hi)
                    continue;
                if (!candidates.empty() && lo - file_offset <= candidates.back().second)
                    candidates.back().second = std::max(candidates.back().second, hi - file_offset);
                else
                    candidates.emplace_back(lo - file_offset, hi - file_offset);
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
        next = {};
        cursor = 0;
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
        const bool probe = mode != GpuMode::On && cursor < (128u << 10);
        if (probe)
            end = std::min<std::size_t>(end, 128u << 10);
        const bool eligible =
            !words.empty() && !failed &&
            (mode == GpuMode::On || (!probe && previous_scan >= tile_size && end - cursor >= (1u << 20)));
        if (auto *d = eligible ? gpu::Device::get(mode) : nullptr) {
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
        if (scan_cpu(out, end, limit))
            return out;
        cursor = end;
    }
    return out;
}
} // namespace dfa
