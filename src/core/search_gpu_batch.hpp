#pragma once
#include "gpu_device.hpp"
#include "search_pattern.hpp"
#include <stdexcept>

namespace dfa::search_detail {
class GpuPatterns {
    gpu::Device &device;
    gpu::Buffer buckets, ids, terms, words, input, output;
    cl_uint two, fold;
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
        std::vector<cl_uint> offsets((two ? 65536 : 256) + 1), sorted(patterns.size());
        std::vector<std::array<cl_uint, 2>> metadata;
        std::vector<cl_ushort> encoded;
        auto key = [&](const Pattern &p) {
            auto k = p.keys();
            return two ? unsigned(k[0]) * 256 + k[1] : unsigned(k[0]);
        };
        for (auto *pattern : patterns) {
            if (encoded.size() > UINT32_MAX - pattern->size())
                throw std::length_error("GPU pattern table exceeds 32 bits");
            metadata.push_back({static_cast<cl_uint>(encoded.size()), static_cast<cl_uint>(pattern->size())});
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
    bool scan(std::span<const std::uint8_t> bytes, std::size_t begin, std::size_t end, std::vector<Hit> &hits) {
        if (begin >= end) {
            hits.clear();
            return true;
        }
        cl_uint count;
        if (bytes.size() > UINT32_MAX || !device.reserve(input, bytes.size(), CL_MEM_READ_ONLY) ||
            !device.write(input, bytes.data(), bytes.size()) || !device.fill(output, 0, sizeof(count)) ||
            !device.run(gpu::Task::Many, end - begin, input.value, static_cast<cl_uint>(begin),
                        static_cast<cl_uint>(bytes.size()), two, fold, buckets.value, ids.value, terms.value,
                        words.value, output.value, capacity) ||
            !device.read(output, &count, sizeof(count)))
            throw std::runtime_error("GPU multiple-pattern search failed");
        if (count > capacity)
            return false;
        hits.resize(count);
        if (count && !device.read(output, hits.data(), hits.size() * sizeof(Hit), sizeof(count)))
            throw std::runtime_error("could not read GPU search hits");
        std::sort(hits.begin(), hits.end());
        return true;
    }
};
} // namespace dfa::search_detail
