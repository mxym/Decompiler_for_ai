#include "session_search.hpp"
#include "search_blocks.hpp"
#include "search_launch.hpp"
#include <stdexcept>
#ifdef _WIN32
#include <windows.h>
#else
#include <unistd.h>
#endif

namespace dfa {

std::size_t SessionSearch::literal_budget(ReadMode access) {
    // Cap the optional index against currently free memory. Larger
    // streaming jobs can avoid a second physical read of many GiB.
    using Mode=SessionSearch::ReadMode;
    const auto limit=(access==Mode::Disk || access==Mode::Buffered ? 512u : 128u)<<20;
#ifdef _WIN32
    MEMORYSTATUSEX info{};
    info.dwLength=sizeof(info);
    if (GlobalMemoryStatusEx(&info)) return std::min<std::uint64_t>(limit,info.ullAvailPhys/8);
#elif defined(_SC_AVPHYS_PAGES)
    const auto pages=sysconf(_SC_AVPHYS_PAGES),page_size=sysconf(_SC_PAGESIZE);
    if (pages>0 && page_size>0) return std::min<std::uint64_t>(limit,std::uint64_t(pages)*page_size/8);
#endif
    return 64u<<20;
}

SessionSearch::ReadMode SessionSearch::read_mode(std::size_t length) {
    if (length < tile_size)
        return ReadMode::Local;
#ifdef _WIN32
    MEMORYSTATUSEX memory{};
    memory.dwLength = sizeof(memory);
    if (GlobalMemoryStatusEx(&memory)) {
        if (length <= memory.ullAvailPhys / 2 && search_detail::search_workers() > 1)
            return ReadMode::Parallel;
        if (length >= memory.ullTotalPhys)
            return ReadMode::Disk;
    }
#elif defined(_SC_AVPHYS_PAGES)
    const auto pages = sysconf(_SC_AVPHYS_PAGES), page_size = sysconf(_SC_PAGESIZE);
    if (pages > 0 && page_size > 0 && length / static_cast<std::size_t>(page_size) < std::size_t(pages) / 2 &&
        search_detail::search_workers() > 1)
        return ReadMode::Parallel;
#ifdef _SC_PHYS_PAGES
    const auto total=sysconf(_SC_PHYS_PAGES);
    if (total>0 && page_size>0 && length/static_cast<std::size_t>(page_size)>=static_cast<std::size_t>(total))
        return ReadMode::Disk;
#endif
#endif
    return ReadMode::Buffered;
}

void SessionSearch::select_range(std::span<const std::uint8_t> bytes, std::size_t offset,
                                 const MappedFile *file, search_detail::BlockIndex *index, ReadMode read) {
    data = bytes;
    file_offset = offset;
    source = file;
    source_offset = file && !bytes.empty() ? static_cast<std::size_t>(bytes.data() - file->bytes().data()) : 0;
    access = read;
    block_index = index;
    input_begin = input_end = 0;
    active = false;
    const auto end = source_offset + bytes.size();
    if (file && ((!allocation_checked && bytes.size() >= (8u << 20)) ||
                 (allocated && (source_offset < allocation_begin || end > allocation_end)))) {
        allocated = file->allocated_ranges(source_offset, end);
        allocation_begin = source_offset;
        allocation_end = end;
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
    const auto first=cursor;
    bool full_page=false;
    while (cursor < end && cursor < delivery_end) {
        const auto stop = std::min(end, page_end(cursor));
        if (visit_hits(bytes, base, cursor, stop, [&](unsigned k, std::size_t at) { return emit(out, k, at, limit); })) {
            full_page=true;
            break;
        }
        cursor = stop;
    }
    observe(bytes,base,first,cursor);
    return full_page;
}

void SessionSearch::observe(std::span<const std::uint8_t> bytes,std::size_t base,std::size_t first,std::size_t end,bool parallel) {
    if ((!learning && !learning_literals) || first>=end) return;
    // Publish complete file blocks before offering them to the literal
    // workers. This lets a long mapped sweep prepare the next lookup
    // without waiting for a second pass through the same pages.
    if (learning) {
        const bool batch=parallel && end-first>=2*block_index->step;
        block_index->observe(bytes,file_offset+base,first-base,end-base,batch ? &pool() : nullptr);
        if (block_index->loaded()) learning=false;
    }
    if (learning_literals) {
        // A mapped window can expose its overlap without a second read.
        // With a streamed source use only bytes present in this buffer.
        const bool mapped=access==ReadMode::Parallel || access==ReadMode::Local;
        const bool defer=source && access==ReadMode::Parallel;
        if (defer && query_id==1 && end<tile_size) return;
        try {
            auto *jobs=!defer && parallel && end-first>=2*search_detail::LiteralIndex::step ? &pool() : nullptr;
            using Capture=search_detail::BlockIndex::Capture;
            if (mapped) block_index->observe_again(data,file_offset,first,end,jobs,
                                                    defer ? Capture::Mapped : Capture::Local,literal.kind);
            else block_index->observe_again(bytes,file_offset+base,first-base,end-base,jobs,
                                              parallel ? Capture::Streamed : Capture::Local,
                                              literal.kind);
        } catch (const std::bad_alloc &) { learning_literals=false; }
        catch (const std::system_error &) { learning_literals=false; }
    }
}

std::span<const std::uint8_t> SessionSearch::read_window(std::size_t at, std::size_t length) {
    const auto requested=length;
    if (learning || learning_literals) length+=std::min(search_detail::BlockIndex::prefix-1,data.size()-at-length);
    if (at >= input_begin && at + length <= input_end)
        return std::span(input).subspan(at - input_begin, requested);
    // A section can start inside a file-aligned literal block. Preserve
    // the beginning of that block when a contiguous read crosses it.
    const auto tail=(file_offset+at)%search_detail::LiteralIndex::step;
    const auto prefix=learning_literals && at>=input_begin && at<=input_end && tail<=at-input_begin ? tail : 0;
    const auto base=at-prefix;
    length+=prefix;
    const auto kept = base >= input_begin && base < input_end ? input_end - base : 0;
    if (kept)
        std::memmove(input.data(), input.data() + (base - input_begin), kept);
    if (input.size() < length)
        input.resize(length);
    if (!source->read_at(source_offset + base + kept, std::span(input).subspan(kept, length - kept))) {
        source = nullptr;
        input_end = input_begin = 0;
        return {};
    }
    input_begin = base;
    input_end = base + length;
    observe(std::span(input).first(length),base,at,at+requested,true);
    return std::span(input).subspan(prefix,requested);
}

std::span<const std::uint8_t> SessionSearch::window_bytes(std::size_t at, std::size_t length) {
    if (source && !filtered && (access == ReadMode::Buffered || access == ReadMode::Disk)) {
        const auto bytes = read_window(at, length);
        if (!bytes.empty()) return bytes;
    }
    return data.subspan(at, length);
}

std::span<const std::uint8_t> SessionSearch::witness(std::size_t offset) {
    const auto at = offset - file_offset;
    const auto size = tile_size + halo;
    if (access == ReadMode::Buffered && source) {
        // Comparing past mapped regions would fault them all into the process
        // working set. Retain only the last two examples for buffered inputs.
        if (witnesses[current_witness].offset != offset) current_witness ^= 1;
        auto &slot = witnesses[current_witness];
        if (slot.offset != offset) {
            slot.bytes.resize(size);
            slot.offset = source->read_at(source_offset + at, slot.bytes) ? offset : SIZE_MAX;
        }
        if (slot.offset == offset) return slot.bytes;
    }
    return data.subspan(at, size);
}

SessionSearch::WindowProof *SessionSearch::identify_window(std::size_t base) {
    const auto offset = file_offset + base;
    if (const auto it = windows.find(offset); it != windows.end()) return it->second.same;
    // A bounded directory stores offsets and proofs, never copies of the data.
    if (windows.size() >= 65536) return nullptr;
    const auto bytes = window_bytes(base, tile_size + halo);
    std::uint64_t signature = 0;
    for (unsigned i = 0; i < 8; ++i) {
        std::uint64_t value;
        std::memcpy(&value, bytes.data() + i * ((bytes.size() - sizeof(value)) / 7), sizeof(value));
        signature = (signature ^ value) * UINT64_C(0x9e3779b185ebca87);
    }
    auto &proof = windows[offset];
    auto &sample = samples[(signature ^ (signature >> 32)) % samples.size()];
    proof.same = &proof;
    if (sample.proof && sample.signature == signature && sample.offset >= file_offset &&
        sample.offset - file_offset <= data.size() - bytes.size()) {
        if (!std::memcmp(witness(sample.offset).data(), bytes.data(), bytes.size())) {
            sample.repeated = true;
            proof.same = sample.proof;
            return proof.same;
        }
        // An isolated changed window need not displace a recurring example.
        if (sample.repeated) return &proof;
    }
    sample = {signature, offset, &proof};
    return &proof;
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
bool SessionSearch::scan_disk(NativeAnswer &out, unsigned limit, gpu::Device *device,std::size_t end) {
    auto resume_at = source_offset + cursor;
    std::array<search_detail::BlockMask,2> masks;
    std::size_t mask_count=0;
    if (learning || learning_literals)
        for (const auto &p:patterns) if (p->size()) masks[mask_count++]=block_index->query_mask(*p);
    const search_detail::SearchLaunch launch;
    std::size_t candidate_starts = 0, interval=range_index;
    auto visit = [&](std::span<const std::uint8_t> bytes, std::size_t origin, std::size_t first, std::size_t last) {
        cursor = origin + first - source_offset;
        const auto base = cursor;
        const auto stop = std::min(end,origin + last - source_offset);
        if (cursor>=stop) return true;
        if (learning || learning_literals) {
            const auto start=std::max(origin,source_offset);
            const auto finish=std::min(origin+bytes.size(),source_offset+data.size());
            observe(bytes.subspan(start-origin,finish-start),start-source_offset,cursor,stop,true);
        }
        auto match=[&](std::size_t lo,std::size_t hi) {
            cursor=lo;
            if (cursor>=delivery_end) return true;
            const auto window=bytes.subspan(source_offset+lo-origin);
            // Count actual candidate starts. A single surviving block at the
            // far end of a file can finish entirely in the current disk read.
            if (!device && !failed && !words.empty()) {
                if (filtered)
                    while (interval<candidates.size() && candidates[interval].second<=lo) ++interval;
                const auto left=filtered && interval<candidates.size() ? candidates[interval].second : end;
                const bool start=mode==GpuMode::Auto && candidate_starts>=tile_size && out.hits.empty() &&
                    hi<left && launch.ready(candidate_starts,left-hi);
                device=gpu::Device::poll(mode,start);
                candidate_starts+=hi-lo;
            }
            if (device) {
                if (auto page=scan_tile(*device,out,lo,hi,limit,window)) {
                    if (*page || cursor>=delivery_end) return true;
                    if (cursor==hi) return false;
                    found_end=0;
                } else {
                    if (mode==GpuMode::On) throw std::runtime_error("GPU string search failed");
                    failed=true;
                    resident.clear();
                    resident_bytes=0;
                    device=nullptr;
                }
            }
            if (scan_bytes(out,window,lo,hi,limit)) {dense_end=hi;return true;}
            return cursor>=delivery_end;
        };
        // A newly observed disk block may already prove this word absent.
        // Intersect its candidate starts before paying for matching or upload.
        if (mask_count) {
            if (auto selected=block_index->select(std::span(masks).first(mask_count),file_offset+base,file_offset+stop,literal)) {
                for (auto [lo,hi]:selected->ranges)
                    if (match(base+lo,base+hi)) return true;
                cursor=stop;
                return cursor>=delivery_end || cursor>=end;
            }
        }
        return match(base,stop) || cursor>=end;
    };
    const auto ahead=learning || learning_literals ? std::max(lookahead,search_detail::BlockIndex::prefix-1) : lookahead;
    const auto visible=end+std::min(ahead,data.size()-end);
    std::span<const MappedFile::Ranges::value_type> spans;
    if (filtered && end==data.size() && range_index+1<candidates.size())
        spans=std::span(candidates).subspan(range_index);
    if (source->read_disk_windows(resume_at,source_offset+visible,ahead,visit,spans,source_offset))
        return out.limited;
    cursor = resume_at - source_offset;
    access = ReadMode::Buffered;
    return false;
}
#endif

search_detail::ParallelSearch &SessionSearch::pool() {
    if (!workers) workers = std::make_unique<search_detail::ParallelSearch>();
    return *workers;
}

void SessionSearch::sample_anchors(std::span<const std::uint8_t> bytes) {
#if defined(DFA_SEARCH_TARGET_AVX2)
    if (!anchors_sampled && bytes.size() >= 4096 && search_detail::has_search_avx2()) {
        anchors_sampled = true;
        std::array<unsigned, 256> counts{};
        for (const auto c : bytes.first(4096))
            ++counts[ignore_case ? search_detail::folded(c) : c];
        for (auto &p : patterns)
            p->choose_anchor(counts);
    }
#else
    (void)bytes;
#endif
}

std::optional<bool> SessionSearch::scan_tile(gpu::Device &device, NativeAnswer &out, std::size_t base, std::size_t end,
                                             unsigned limit, std::span<const std::uint8_t> streamed) {
    // An index hit can cover many MiB inside a tile. Start at the first
    // surviving byte and split that interval just like an unfiltered scan.
    const bool clipped = !streamed.empty() || (filtered && end - cursor < tile_size / 4);
    const bool shared = (!filtered || !clipped) && data.size() > tile_size;
    if (filtered || clipped) base = cursor;
    const auto owned = filtered || clipped ? end - base : std::min(tile_size, data.size() - base);
    // Keep a consistent prefix so later filtered queries can reuse uploads.
    // The disk reader delivers four-MiB windows in 256-KiB search blocks.
    const auto prefix = streamed.empty() ? read_size : read_size / 4;
    const auto split = base + (shared ? std::min(prefix, owned) : owned);
    const bool cacheable = !clipped && lookahead <= halo;
    const auto ahead = cacheable ? halo : lookahead;
    auto view = [&](std::size_t from, std::size_t last, std::size_t overlap, bool buffered) {
        const auto length = last - from + std::min(overlap, data.size() - last);
        if (!streamed.empty()) return streamed.subspan(from - base, length);
        return buffered ? window_bytes(from, length) : data.subspan(from, length);
    };

    // A cached upload can be read from the file view only if a dense tile
    // needs CPU replay. Its normal dispatch need not read the file again.
    const auto gpu_end = std::min(split, end);
    const auto upload_size = split - base + std::min(ahead, data.size() - split);
    const auto it = resident.find(file_offset + base);
    const bool uploaded = cacheable && it != resident.end() && it->second.size >= upload_size + 15;
    auto gpu_scan = [&] {
        return scan_gpu(device, out, base, gpu_end, limit, view(base, split, ahead, !uploaded), cacheable);
    };
    if (!shared || end <= split)
        return gpu_scan();

    // Workers own starts after the GPU prefix. Each side can inspect the
    // following bytes, so a match spanning the split is owned exactly once.
    const auto host = std::max(cursor, split);
    // If an upload is due, read both intervals together so read_window cannot
    // recycle the workers' input while dispatching the prefix.
    const auto first = cursor < split && !uploaded ? base : host;
    const auto bytes = view(first, end, lookahead, true);
    sample_anchors(bytes);
    std::optional<bool> result = false;
    const auto hit = pool().first(bytes, first, host - first, end - first, {&*patterns[0], &*patterns[1]}, next,
                                  ignore_case, [&] {
        if (cursor < split) {
            if (uploaded) result = gpu_scan();
            else {
                const auto gpu_bytes = bytes.first(std::min(bytes.size(), upload_size));
                result = scan_gpu(device, out, base, gpu_end, limit, gpu_bytes, cacheable);
            }
        }
        return !result || *result || cursor < host || cursor >= delivery_end;
    });
    if (!result || *result || cursor < host || cursor >= delivery_end) return result;
    cursor = std::min(first + hit, delivery_end);
    observe(bytes,first,host,cursor,true);
    return scan_bytes(out, bytes, first, end, limit);
}

std::optional<bool> SessionSearch::scan_gpu(gpu::Device &d, NativeAnswer &out, std::size_t base, std::size_t end,
                                            unsigned limit, std::span<const std::uint8_t> bytes, bool cacheable) {
    const auto available = bytes.size();
    gpu::Buffer *tile = &scratch;
    if (cacheable) {
        const auto key = file_offset + base;
        auto it = resident.find(key);
        if (it != resident.end() && it->second.size >= available + 15) {
            tile = &it->second;
        } else {
            const auto old_size = it == resident.end() ? 0 : it->second.size;
            if (available + 15 <= d.resident_budget - (resident_bytes - old_size) &&
                (old_size || resident.size() < d.resident_budget / read_size)) {
                if (it == resident.end()) it = resident.try_emplace(key).first;
                tile = &it->second;
                resident_bytes -= old_size;
                if (!d.reserve(*tile, available + 15, CL_MEM_READ_ONLY) || !d.write(*tile, bytes.data(), available)) {
                    resident.erase(it);
                    return {};
                }
                resident_bytes += tile->size;
            }
        }
    }
    if (tile == &scratch && (!d.reserve(scratch, available + 15, CL_MEM_READ_ONLY) ||
                             !d.write(scratch, bytes.data(), available)))
        return {};
    // The bytes are already on the host for a new upload. A resident tile
    // can answer without touching a previously evicted file mapping.
    if (tile==&scratch || access==ReadMode::Parallel)
        observe(bytes,base,cursor,end);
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

NativeAnswer SessionSearch::query(std::string_view word, std::uint32_t limit, bool resume, std::size_t occupied) {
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
    out = scan(word, limit, resume, entry ? entry->first : 0, occupied);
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

NativeAnswer SessionSearch::scan(std::string_view word, unsigned limit, bool resume, std::size_t start,
                                 std::size_t occupied) {
    NativeAnswer out;
    if (!resume) {
        ++query_id;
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
        parallel_candidates = false;
        range_index = 0;
        candidates.clear();
        if (!allocated && block_index && !block_index->loaded()) block_index->load();
        // A file without a stable disk-cache identity can still reuse masks
        // learned from the same open mapping throughout this session.
        learning=!allocated && block_index && !block_index->loaded() &&
            data.size()>=search_detail::BlockIndex::min_file;
        learning_literals=false;
        literal={};
        if (allocated && word.find_first_not_of('\0') != std::string_view::npos) {
            filtered = true;
            search_detail::SparseView{*allocated,source_offset}.candidates(candidates,data.size(),lookahead);
        } else if (!allocated && block_index) {
            literal=search_detail::LiteralQuery(word,*patterns[0],*patterns[1]);
            // Small mappings wait for a second query. For a large mapping
            // queue only completed blocks as the foreground moves on.
            // Streamed windows are available only during the current read.
            bool streaming=source && access==ReadMode::Buffered;
#ifdef _WIN32
            streaming|=source && access==ReadMode::Disk && lookahead<=read_size;
#endif
            const bool sweep=source && access==ReadMode::Parallel &&
                data.size()>=search_detail::ParallelSearch::window_size;
            learning_literals=literal.active() && (streaming || sweep || (query_id>1 && block_index->has_blocks()));
            if (learning_literals) {
                const auto budget=literal_budget(access);
                learning_literals=budget>occupied &&
                    block_index->prepare_literals(file_offset,file_offset+data.size(),budget-occupied,literal.kind);
            }
            std::array<search_detail::BlockMask, 2> masks;
            std::size_t count = 0;
            for (const auto &pattern : patterns)
                if (pattern->size())
                    masks[count++] = block_index->query_mask(*pattern);
            if (auto selected = block_index->select(std::span(masks).first(count), file_offset,
                                                    file_offset + data.size(),literal)) {
                // A large buffered artifact can have a much smaller surviving
                // set. Apply the normal memory budget to just these ranges.
                parallel_candidates=access==ReadMode::Buffered && read_mode(selected->bytes)==ReadMode::Parallel;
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
        auto first=cursor;
        if (filtered) {
            const auto interval=std::find_if(candidates.begin(),candidates.end(),[&](auto v){return v.second>cursor;});
            if (interval!=candidates.end()) first=std::max(first,interval->first);
        }
        probe_end=first+std::min(probe_size,data.size()-first);
        dense_end = found_end = 0;
    }
    // A first CPU-only lookup can stream straight to its answer. Start
    // proving repeated windows when a later request revisits this artifact.
    const bool reuse_buffered = saw_buffered_sweep;
    // On the first continuous buffered scan the next full tile is known.
    // Keep at most one extra tile in flight. A short query never starts it.
    std::vector<std::uint8_t> incoming;
    std::size_t incoming_at=0,incoming_prefix=0;
    auto read_next=[file=source,offset=source_offset,&incoming_at](std::uint8_t *dest,std::size_t count) {
        return file->read_at(offset+incoming_at,{dest,count});
    };
    std::optional<search_detail::NextRead<decltype(read_next)>> ahead;
    delivery_end = data.size();
    const search_detail::SearchLaunch launch;
    std::size_t searched = 0, previous = cursor;
    while (cursor < data.size()) {
        if (cursor > previous) searched += cursor-previous;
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
        previous = cursor;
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
        // Each page can finish on the host. Count only candidate bytes visited
        // for this reply, including when the next interval is far away.
        const auto host_window=access==ReadMode::Parallel || parallel_candidates ?
            search_detail::ParallelSearch::window_size : tile_size;
        const auto left=range_end-cursor;
        bool initialize=mode==GpuMode::Auto && out.hits.empty() && searched>=tile_size &&
            left>host_window && launch.ready(searched,left-host_window);
#ifdef _WIN32
        if (learning && access==ReadMode::Disk && source && lookahead<=read_size) initialize=false;
#endif
        auto *device = !words.empty() && !failed ? gpu::Device::poll(mode,initialize) : nullptr;
        const bool probe = !device && cursor < probe_end;
        search_detail::SparseView sparse;
        std::span<const std::uint8_t> fragment;
        if (allocated && filtered && end-cursor<=(256u<<10)) {
            if (probe) end=std::min(end,probe_end);
            sparse={*allocated,source_offset};
            fragment=sparse.read(data,cursor,end+std::min(lookahead,data.size()-end));
        }
        if (!device && !probe && !anchors_sampled)
            sample_anchors(fragment.empty() ? data.subspan(cursor, end-cursor) : fragment);
#ifdef _WIN32
        const bool scattered=filtered && !allocated && out.hits.empty() && range_index+1<candidates.size();
        if (!probe && access==ReadMode::Disk && source &&
            (scattered || range_end-cursor>=(filtered ? tile_size : read_size)) &&
            lookahead<=read_size && (!device || lookahead>halo || cursor>=read_size)) {
            if (scan_disk(out,limit,device,scattered ? data.size() : range_end))
                return out;
            continue;
        }
#endif
        // Request only the first logical page from the mapped/buffered reader.
        // A direct-I/O callback must consume every start in its delivered
        // interval unless pagination stops it before the next disk read.
        if (device && !filtered && !base && cursor < read_size && data.size() > tile_size)
            end = std::min(end, read_size);
        bool buffered_tile=false;
        if (access==ReadMode::Buffered && source && (learning || learning_literals) && !filtered && base && cursor==base &&
            end-base==tile_size && lookahead<=halo && out.hits.empty()) {
            if (ahead && ahead->finish() && incoming_at==base) {
                input.swap(incoming);
                input_begin=base-incoming_prefix;
                input_end=input_begin+input.size();
                buffered_tile=true;
            }
            if (data.size()-end>=tile_size) {
                if (!ahead) ahead.emplace(read_next);
                incoming_at=end;
                // The initial asynchronous read may have no predecessor
                // yet. Reserve its prefix space for subsequent buffer swaps.
                const auto tail=(file_offset+end)%search_detail::LiteralIndex::step;
                incoming_prefix=learning_literals && input_begin<=end-tail && input_end>=end ? tail : 0;
                const auto count=std::min(tile_size+halo+search_detail::BlockIndex::prefix-1,data.size()-end);
                incoming.reserve(count+tail);
                incoming.resize(incoming_prefix+count);
                if (incoming_prefix) std::memcpy(incoming.data(),input.data()+(end-tail-input_begin),tail);
                ahead->start(incoming.data()+incoming_prefix,count);
            } else ahead.reset();
            if (buffered_tile) observe(input,input_begin,base,end,true);
        }
        WindowProof *proof = nullptr;
        const bool first_buffered = !device && access == ReadMode::Buffered && !reuse_buffered;
        if (first_buffered && !filtered && base) saw_buffered_sweep = true;
        if (!first_buffered && !filtered && access != ReadMode::Disk && base && cursor == base && end - base == tile_size &&
            lookahead <= halo && data.size() - end >= halo && out.hits.empty() && next[0] <= base && next[1] <= base) {
            proof = identify_window(base);
            if (proof && proof->absent == query_id) {
                observe(data,0,cursor,end,true);
                cursor = end;
                continue;
            }
        }
        // Avoid a page fault or GPU round trip per short allocated extent.
        // Workers can only advance to the first unconsumed hit. The foreground
        // still owns ordering, both encoding cursors and the reply boundary.
        std::array<MappedFile::Ranges::value_type,64> batch;
        std::span<const MappedFile::Ranges::value_type> tail;
        if (filtered && !probe && out.hits.empty() && end==range_end) {
            if (!fragment.empty()) tail=search_detail::ParallelSearch::following_extents(candidates,range_index);
            else if (!allocated && end-cursor<tile_size/4 && (access==ReadMode::Parallel || parallel_candidates))
                tail=search_detail::ParallelSearch::following_mapped(candidates,range_index,batch);
        }
        if (device || !fragment.empty() || !tail.empty()) {
            std::optional<bool> page;
            auto foreground=[&] {
                if (device) page=scan_tile(*device,out,base,end,limit,fragment);
                else if (!fragment.empty()) page=scan_bytes(out,fragment,cursor,end,limit);
                else page=scan_bytes(out,data,0,end,limit);
                return !page || *page || !out.hits.empty() || cursor<end;
            };
            if (tail.empty()) foreground();
            else {
                const auto first=pool().first(data,0,tail.front().first,tail.back().second,
                    {&*patterns[0],&*patterns[1]},next,ignore_case,foreground,tail,sparse);
                if (page && !*page && out.hits.empty() && cursor==end) {
                    if (learning || learning_literals) {
                        for (auto [lo,hi]:tail) {
                            if (lo>=first) break;
                            observe(data,0,lo,std::min(first,hi));
                        }
                    }
                    cursor=first;
                }
            }
            if (page) {
                if (proof && cursor == end && out.hits.empty()) proof->absent = query_id;
                if (*page)
                    return out;
            } else {
                if (mode == GpuMode::On)
                    throw std::runtime_error("GPU string search failed");
                failed = true;
                resident.clear();
                resident_bytes = 0;
            }
            continue;
        }
        if (probe)
            end = std::min(end, probe_end);
        const bool bulk_cpu = !probe && !filtered;
        if (bulk_cpu && (proof || buffered_tile || (access == ReadMode::Buffered && reuse_buffered)) &&
            end - cursor >= (4u << 20)) {
            const auto bytes = window_bytes(cursor, end - cursor + std::min(lookahead, data.size() - end));
            const auto first = cursor;
            cursor += pool().first(bytes, first, 0, end - first, {&*patterns[0], &*patterns[1]}, next, ignore_case,
                                   [] { return false; });
            observe(bytes,first,first,cursor,true);
            if (proof && cursor == end) proof->absent = query_id;
            if (scan_bytes(out, bytes, first, end, limit)) return out;
            continue;
        }
        if (!probe && (access == ReadMode::Parallel || parallel_candidates) && range_end - cursor >= (4u << 20)) {
            // Search candidate starts independently, then emit in file order. Stop
            // at a bounded distance so an early match can be returned immediately.
            const auto stop = cursor + std::min(search_detail::ParallelSearch::window_size, range_end - cursor);
            const auto first=cursor;
            cursor = pool().first(data, 0, cursor, stop, {&*patterns[0], &*patterns[1]}, next, ignore_case,
                                  [] { return false; });
            observe(data,0,first,cursor,true);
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
