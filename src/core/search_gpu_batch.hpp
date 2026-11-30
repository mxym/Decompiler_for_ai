#pragma once
#include "gpu_device.hpp"
#include "search_pattern.hpp"
#include <stdexcept>

namespace dfa::search_detail {
class GpuPatterns {
    gpu::Device &device;
    gpu::Buffer buckets, ids, terms, words, input, output;
    cl_uint two, fold;
    cl_uint short_lengths[2]{};
    cl_uint short_anchors[2]{};
    std::vector<cl_uint> packed_hits;
    static constexpr cl_uint capacity = 4096;
    template <class T> bool upload(gpu::Buffer &buffer, const std::vector<T> &v) {
        const auto size = v.size() * sizeof(T);
        return device.reserve(buffer, size, CL_MEM_READ_ONLY) && device.write(buffer, v.data(), size);
    }

public:
    using Hit = std::array<cl_uint, 2>;
    GpuPatterns(gpu::Device &d, const std::vector<const Pattern *> &patterns, bool ignore_case)
        : device(d), two(std::all_of(patterns.begin(), patterns.end(), [](auto p) { return p->size() >= 2; })),
          fold(ignore_case) {
        std::vector<cl_ushort> encoded;
        if (patterns.size() <= 2) {
            for (std::size_t i = 0; i < patterns.size(); ++i) {
                const auto n = patterns[i]->size();
                if (n > UINT32_MAX || encoded.size() > UINT32_MAX - n)
                    throw std::length_error("GPU pattern table exceeds 32 bits");
                short_lengths[i] = static_cast<cl_uint>(n);
                short_anchors[i] = static_cast<cl_uint>(patterns[i]->anchor_offset());
                patterns[i]->append_gpu_word(encoded);
            }
            if (!upload(words, encoded) || !device.reserve(output, (capacity + 1) * sizeof(cl_uint), CL_MEM_READ_WRITE))
                throw std::runtime_error("could not upload GPU search patterns");
            return;
        }
        std::vector<cl_uint> offsets((two ? 65536 : 256) + 1), sorted(patterns.size());
        std::vector<std::array<cl_uint, 4>> metadata;
        auto key = [&](const Pattern &p) {
            auto k = p.keys();
            return two ? unsigned(k[0]) * 256 + k[1] : unsigned(k[0]);
        };
        for (auto *pattern : patterns) {
            if (pattern->size() > UINT32_MAX || encoded.size() > UINT32_MAX - pattern->size())
                throw std::length_error("GPU pattern table exceeds 32 bits");
            metadata.push_back({static_cast<cl_uint>(encoded.size()), static_cast<cl_uint>(pattern->size()),
                                static_cast<cl_uint>(pattern->anchor_offset()), 0});
            pattern->append_gpu_word(encoded);
            ++offsets[key(*pattern) + 1];
        }
        for (std::size_t i = 1; i < offsets.size(); ++i)
            offsets[i] += offsets[i - 1];
        auto cursor = offsets;
        for (cl_uint i = 0; i < patterns.size(); ++i)
            sorted[cursor[key(*patterns[i])]++] = i;
        if (!upload(buckets, offsets) || !upload(ids, sorted) || !upload(terms, metadata) || !upload(words, encoded) ||
            !device.reserve(output, (2 * capacity + 1) * sizeof(cl_uint), CL_MEM_READ_WRITE))
            throw std::runtime_error("could not upload GPU search patterns");
    }
    // A dense window is verified by the CPU before any hit in that window is emitted.
    bool scan(std::span<const std::uint8_t> bytes, std::size_t end, std::vector<Hit> &hits) {
        if (!end) {
            hits.clear();
            return true;
        }
        const bool packed = short_lengths[0] != 0;
        if (bytes.size() > UINT32_MAX || bytes.size() > SIZE_MAX - 15 || (packed && end > UINT32_MAX / 2))
            return false;
        const auto size = static_cast<cl_uint>(bytes.size());
        if (!device.reserve(input, bytes.size() + (packed ? 15 : 0), CL_MEM_READ_ONLY) ||
            !device.write(input, bytes.data(), bytes.size()) || !device.fill(output, 0, sizeof(cl_uint)))
            throw std::runtime_error("could not upload GPU search window");
        const bool launched = packed ?
            device.run(gpu::Task::Search, (end + 15) / 16, input.value, 0u, static_cast<cl_uint>(end), size,
                       words.value, short_lengths[0], short_lengths[1], short_anchors[0], short_anchors[1],
                       output.value, capacity) :
            device.run(gpu::Task::Many, end, input.value, 0u, size, two, fold, buckets.value, ids.value,
                       terms.value, words.value, output.value, capacity);
        // Fetch the count and the first hits together. Most matching windows
        // need just one device-to-host synchronization.
        constexpr std::size_t first_hits = 8;
        std::array<cl_uint, 1 + 2 * first_hits> head;
        const auto head_bytes = sizeof(cl_uint) + first_hits * (packed ? sizeof(cl_uint) : sizeof(Hit));
        if (!launched || !device.read(output, head.data(), head_bytes))
            throw std::runtime_error("GPU search failed");
        const auto count = head[0];
        if (count > capacity)
            return false;
        hits.resize(count);
        const auto copied = std::min<std::size_t>(count, first_hits);
        if (packed && count) {
            packed_hits.resize(count);
            std::copy_n(head.data() + 1, copied, packed_hits.begin());
            if (count > copied && !device.read(output, packed_hits.data() + copied, (count - copied) * sizeof(cl_uint), head_bytes))
                throw std::runtime_error("could not read GPU search hits");
            std::sort(packed_hits.begin(), packed_hits.end());
            for (std::size_t i = 0; i < count; ++i)
                hits[i] = {packed_hits[i] >> 1, packed_hits[i] & 1u};
        } else if (count) {
            for (std::size_t i = 0; i < copied; ++i)
                hits[i] = {head[1 + 2 * i], head[2 + 2 * i]};
            if (count > copied && !device.read(output, hits.data() + copied, (count - copied) * sizeof(Hit), head_bytes))
                throw std::runtime_error("could not read GPU search hits");
            std::sort(hits.begin(), hits.end());
        }
        return true;
    }
};
} // namespace dfa::search_detail
