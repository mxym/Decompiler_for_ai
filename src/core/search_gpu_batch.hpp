#pragma once
#include "gpu_device.hpp"
#include "search_many.hpp"
#include <stdexcept>

namespace dfa::search_detail {
class GpuPatterns {
    gpu::Device &device;
    gpu::Buffer buckets, groups, ranges, ids, terms, words, input, output, staged;
    cl_uint prefix=0, flags=0;
    cl_uint short_lengths[2]{};
    cl_uint short_anchors[2]{};
    std::vector<cl_uint> packed_hits;
    std::vector<std::array<cl_uint,2>> second_hits;
    std::size_t lookahead=0;
    static constexpr cl_uint capacity = 4096;
    template <class T> bool upload(gpu::Buffer &buffer, const std::vector<T> &v) {
        const auto size = v.size() * sizeof(T);
        return device.reserve(buffer, size, CL_MEM_READ_ONLY) && device.write(buffer, v.data(), size);
    }

public:
    using Hit = std::array<cl_uint, 2>;
    GpuPatterns(gpu::Device &d, const std::vector<const Pattern *> &patterns, bool ignore_case,const ManyPatterns *many)
        : device(d), flags(ignore_case) {
        std::vector<cl_ushort> encoded;
        for (const auto *p:patterns) if (p->size()) lookahead=std::max(lookahead,p->size()-1);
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
        prefix=many->prefix;
        if (many->singles) flags|=2;
        std::vector<std::array<cl_uint, 4>> metadata;
        for (auto *pattern : patterns) {
            if (pattern->size() > UINT32_MAX || encoded.size() > UINT32_MAX - pattern->size())
                throw std::length_error("GPU pattern table exceeds 32 bits");
            metadata.push_back({static_cast<cl_uint>(encoded.size()), static_cast<cl_uint>(pattern->size()),
                                static_cast<cl_uint>(pattern->anchor_offset()), 0});
            pattern->append_gpu_word(encoded);
        }
        if (!upload(buckets,many->primary) || !upload(groups,many->groups) || !upload(ranges,many->ranges) ||
            !upload(ids,many->ids) || !upload(terms,metadata) || !upload(words,encoded) ||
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
        if (end>bytes.size() || bytes.size()>UINT32_MAX || bytes.size()>SIZE_MAX-15 || (packed && end>UINT32_MAX/2))
            return false;
        const auto padding=packed ? 15u : 0u;
        // The extra queue, kernel and readback cost more than they hide on
        // small tiles and on the lightweight packed kernel. Only overlap
        // bulk many-pattern uploads. The halo contains verification bytes
        // for the first kernel, never additional candidate starts.
        const auto split=end/2;
        const bool overlap=!packed && end>=(6u<<20) && lookahead<=(64u<<10) &&
            device.reserve(staged,bytes.size()-split+padding,CL_MEM_READ_ONLY);
        const auto cut=overlap ? split : end;
        const auto first_size=overlap ? split+std::min(lookahead,bytes.size()-split) : bytes.size();
        if (!device.reserve(input,first_size+padding,CL_MEM_READ_ONLY) ||
            !device.write(input,bytes.data(),first_size))
            throw std::runtime_error("could not upload GPU search window");
        launch(input,cut,static_cast<cl_uint>(first_size),packed);
        if (!overlap) return download(hits,packed);
        const auto next=bytes.subspan(split);
        gpu::Device::Upload pending(device);
        const bool queued=pending.start(staged,next.data(),next.size());
        const bool complete=download(hits,packed);
        if (!pending.wait()) throw std::runtime_error("GPU search upload failed");
        if (!complete) return false;
        if (!queued && !device.write(staged,next.data(),next.size()))
            throw std::runtime_error("could not upload GPU search window");
        launch(staged,end-split,static_cast<cl_uint>(next.size()),packed);
        if (!download(second_hits,packed) || second_hits.size()>capacity-hits.size()) return false;
        for (auto hit:second_hits) {
            hit[0]+=static_cast<cl_uint>(split);
            hits.push_back(hit);
        }
        return true;
    }
private:
    void launch(const gpu::Buffer &source,std::size_t end,cl_uint size,bool packed) {
        if (!device.fill(output,0,sizeof(cl_uint))) throw std::runtime_error("GPU search initialization failed");
        const bool launched = packed ?
            device.run(gpu::Task::Search, (end + 15) / 16, source.value, 0u, static_cast<cl_uint>(end), size,
                       words.value, short_lengths[0], short_lengths[1], short_anchors[0], short_anchors[1],
                       output.value, capacity) :
            device.run(gpu::Task::Many,end,source.value,size,prefix,flags,buckets.value,groups.value,ranges.value,
                       ids.value,terms.value,words.value,output.value,capacity);
        if (!launched) throw std::runtime_error("GPU search failed");
    }
    bool download(std::vector<Hit> &hits,bool packed) {
        // Fetch the count and the first hits together. Most matching windows
        // need just one device-to-host synchronization.
        constexpr std::size_t first_hits = 8;
        std::array<cl_uint, 1 + 2 * first_hits> head;
        const auto head_bytes = sizeof(cl_uint) + first_hits * (packed ? sizeof(cl_uint) : sizeof(Hit));
        if (!device.read(output, head.data(), head_bytes))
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
