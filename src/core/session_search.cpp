#include "session_search.hpp"
#include "search_blocks.hpp"
#include "search_launch.hpp"
#include <stdexcept>
#ifdef _WIN32
#include <windows.h>
#include "search_disk_win.hpp"
#else
#include <unistd.h>
#endif

namespace dfa {

void SessionSearch::encoding(bool big,bool little) {
    if (big==big_only && little==little_only) return;
    big_only=big;
    little_only=little;
    // Query results and absence proofs belong to one byte-order policy.
    // The byte masks themselves are independent of that policy.
    active=false;
    saved={};
    saved_slot=saved_count;
    text_.reset();
    words_dirty=true;
}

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
#ifdef _WIN32
    // A writer already holding the file can keep changing this mapping
    // without changing its size or visible modification time. In that
    // case disable in-memory proofs too, including resident device tiles.
    if (file && (file!=source || !stable)) stable=file->pin_contents();
#endif
    source = file;
    source_offset = file && !bytes.empty() ? static_cast<std::size_t>(bytes.data() - file->bytes().data()) : 0;
    access = read;
    block_index = stable ? index : nullptr;
    input_begin = input_end = 0;
    active = false;
    const auto end = source_offset + bytes.size();
    if (stable && file && ((!allocation_checked && bytes.size() >= (8u << 20)) ||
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
    auto found=search_detail::TextHit{at,patterns[k]->size(),k};
    if (patterns[k]->projected()) {
        found=search_detail::wide_payload(data,at,patterns[k]->size(),
            search_detail::ByteOrder::detect(data,0,file_offset));
        if (!found || found.at<next[k]) return false;
    }
    if (out.hits.empty())
        delivery_end = page_end(found.at);
    next[k]=found.at+found.size;
    out.hits.push_back({file_offset+found.at,k ? found.encoding(true) : narrow_encoding,
                        false,static_cast<std::uint32_t>(found.size)});
    // A projected BE payload at the next page boundary can still
    // start on the final byte of this page.
    if (out.hits.size() < limit && at < delivery_end)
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
                               std::size_t end, unsigned limit,bool streamed,bool staged) {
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
    if (!staged) observe(bytes,base,first,cursor,streamed,streamed);
    return full_page;
}

void SessionSearch::observe(std::span<const std::uint8_t> bytes,std::size_t base,std::size_t first,std::size_t end,
                            bool parallel,bool streamed) {
    if ((!learning && !learning_literals) || first>=end) return;
    // Publish complete file blocks before offering them to the literal
    // workers. This lets a long mapped sweep prepare the next lookup
    // without waiting for a second pass through the same pages.
    if (learning) {
        const bool batch=parallel && end-first>=2*block_index->step;
        block_index->observe(bytes,file_offset+base,first-base,end-base,batch ? &pool() : nullptr,streamed);
        if (block_index->loaded()) learning=false;
    }
    if (learning_literals) {
        // A mapped window can expose its overlap without a second read.
        // With a streamed source use only bytes present in this buffer.
        const bool mapped=!streamed && (access==ReadMode::Parallel || access==ReadMode::Local);
        const bool defer=mapped && source && access==ReadMode::Parallel;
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
    if (const auto proof=windows.find(offset)) return proof->get();
    const auto bytes = window_bytes(base, tile_size + halo);
    std::uint64_t signature = 0;
    for (unsigned i = 0; i < 8; ++i) {
        std::uint64_t value;
        std::memcpy(&value, bytes.data() + i * ((bytes.size() - sizeof(value)) / 7), sizeof(value));
        signature = (signature ^ value) * UINT64_C(0x9e3779b185ebca87);
    }
    // Charge each offset, including aliases. The sample alone never keeps
    // an evicted proof alive. A full byte comparison precedes all sharing.
    constexpr std::size_t capacity=65536;
    const auto remember=[&](const std::shared_ptr<WindowProof> &proof) {
        *windows.replace(offset,1,capacity,capacity)=proof;
        return proof.get();
    };
    auto &sample = samples[(signature ^ (signature >> 32)) % samples.size()];
    if (const auto shared=sample.proof.lock(); shared && sample.signature == signature && sample.offset >= file_offset &&
        sample.offset - file_offset <= data.size() - bytes.size()) {
        if (!std::memcmp(witness(sample.offset).data(), bytes.data(), bytes.size())) {
            sample.repeated = true;
            return remember(shared);
        }
        // An isolated changed window need not displace a recurring example.
        if (sample.repeated) return remember(std::make_shared<WindowProof>());
    }
    auto proof=std::make_shared<WindowProof>();
    sample = {signature,offset,proof};
    return remember(proof);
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
// The first long session sweep also learns filters for subsequent words.
// A bounded group of file reads lets all three consumers share the same
// bytes, without faulting an entire large input into the process mapping.
bool SessionSearch::scan_parallel_file(NativeAnswer &out,unsigned limit,std::size_t end) {
    using namespace search_detail;
    constexpr auto step=BlockIndex::StreamLeaf::width;
    static_assert(2*step==read_size);
    constexpr unsigned lanes=tile_size/step;
    const auto length=data.size();
    const bool assisted=mode==GpuMode::On && !text_ && !words.empty() && !failed;
    if (!source || source_offset!=file_offset || source_offset>source->size() || length>source->size()-source_offset ||
        block_index->step!=BlockIndex::min_block || end-cursor<ParallelSearch::window_size ||
        lookahead>(64u<<10) || (assisted && (cursor%tile_size || lookahead>halo)))
        return false;
    const auto workers=std::min(search_worker_limit(),24u)&~1u;
    if (workers<2) return false;
    const auto count=assisted ? lanes : workers;
    const auto ahead=assisted ? halo : std::max(lookahead,BlockIndex::prefix-1);
    const auto wave=count*step;
    // Search pages and GPU prefixes are relative to the selection. Only
    // complete file-aligned leaves can publish evidence. A clipped first
    // reader also owns the leading fragment of an unaligned wave.
    const auto fragment=(step-source_offset%step)%step;
    const auto prefix_leaves=fragment ? 1u : 2u;
    // A pending forced device can overlap the negative prefix of the
    // host scan. Stop at the first possible hit, including in GPU ranges.
    // Only a pinned source may carry that proof through device startup.
    bool warming=assisted && !gpu::Device::poll(GpuMode::Auto,true) && gpu::Device::preparing();
    auto prepared=cursor;
    gpu::Device *device=nullptr;
    // Keep exactly one 1 MiB device prefix per 16 MiB tile. Its two
    // content leaves can be learned on the CPU while the GPU verifies
    // starts. Read the next prefix into a separate mapped host buffer.
    std::array<std::optional<gpu::Device::HostMemory>,2> staging;
    std::array<ParallelReadSlot,lanes> slots;
    for (unsigned i=assisted && !warming ? prefix_leaves : 0;i<count;++i)
        if (!slots[i].open(source->native_handle(),step+ahead+(i ? 0 : fragment))) return false;
    std::array<ParallelReadSlot,2> prefixes;
    auto *front=&prefixes[0],*spare=&prefixes[1];
    const auto read_prefix=[&](ParallelReadSlot *slot,std::size_t from) {
        return slot->read(from,from+std::min(read_size,length-from),length,0,ahead,source_offset);
    };
    std::optional<NextRead<decltype(read_prefix),ParallelReadSlot *>> prefetch;
    const auto start_device=[&] {
        device=gpu::Device::get(GpuMode::On);
        const auto open=[&](ParallelReadSlot &slot,unsigned i) {
            const auto capacity=read_size+ahead;
            auto &area=staging[i].emplace(*device,capacity);
            const auto bytes=area.data() ? std::span(area.data(),capacity) : std::span<std::uint8_t>{};
            return slot.open(source->native_handle(),capacity,bytes);
        };
        if (!open(*front,0)) return false;
        if (open(*spare,1)) {
            prefetch.emplace(read_prefix);
            prefetch->start(front,cursor);
        }
        return true;
    };
    const auto initial=cursor;
    const bool measure=!text_ && mode==GpuMode::Auto && !failed && !words.empty() &&
        end-cursor>(std::size_t{2}<<30);
    using Clock=std::chrono::steady_clock;
    double compute_ms=0;
    auto &jobs=pool();
    while (cursor<end) {
        if (warming && (prepared==end || !gpu::Device::preparing())) warming=false;
        if (assisted && !warming && !device && !start_device()) return false;
        const auto first=warming ? prepared : cursor;
        const auto base=first/read_size*read_size,stop=base+std::min(wave,end-base);
        const auto aligned=base+std::min(fragment,length-base);
        const auto n=aligned<stop ? 1+(stop-aligned-1)/step : 1;
        if (device) {
            if (prefetch) {
                if (!prefetch->finish()) return false;
                if (stop<end) prefetch->start(spare,stop);
            } else if (!read_prefix(front,base)) return false;
            if (base<prepared) {
                // Every device prefix is still uploaded and searched.
                // Only CPU tails already verified absent can be skipped.
                const auto page=scan_gpu(*device,out,base,base+front->end,limit,front->bytes,true,true);
                if (!page) throw std::runtime_error("GPU string search failed");
                if (*page) return true;
                if (cursor>=delivery_end) {out.limited=cursor<length;return true;}
                if (prefetch) std::swap(front,spare);
                cursor=stop;
                continue;
            }
        }
        const bool literals=block_index->stage_stream(file_offset+aligned,n,learning,learning_literals,literal.kind);
        std::array<BlockIndex::StreamLeaf,lanes> staged;
        // The foreground may commit device hits concurrently with these
        // reads. Probe with a snapshot and recheck in the ordered pass.
        const auto minimum=next;
        std::optional<bool> page=false;
        jobs.each_index(n,[&](std::size_t i) noexcept {
            const auto leaf=aligned+i*step,lo=i ? leaf : base;
            const auto hi=leaf<stop ? leaf+std::min(step,length-leaf) : stop;
            if (device && i<prefix_leaves) {
                if (leaf<hi)
                    block_index->build_stream(staged[i],front->bytes.subspan(leaf-base),file_offset+leaf,hi-leaf,
                                              learning,literals,literal.kind);
                return;
            }
            auto &slot=slots[i];
            if (!slot.read(lo,hi,length,0,ahead,source_offset)) return;
            const auto start=measure ? Clock::now() : Clock::time_point{};
            slot.first=std::min(hi,stop);
            const auto from=std::max(lo,device ? base+front->end : first);
            if (slot.first>from) {
                if (text_) {
                    // A tile lacks its neighbors' byte-order evidence. Keep
                    // every raw occurrence for ordered verification below.
                    if (text_->candidate(slot.bytes.subspan(from-lo),slot.first-from)) slot.first=from;
                } else visit_pair(slot.bytes,lo,from-lo,slot.first-lo,{&*patterns[0],&*patterns[1]},minimum,
                                  ignore_case,[&](unsigned,std::size_t pos) {
                    slot.first=lo+pos;
                    return true;
                });
            }
            if (measure) slot.compute_ms=std::chrono::duration<double,std::milli>(Clock::now()-start).count();
            if (leaf<hi)
                block_index->build_stream(staged[i],slot.bytes.subspan(leaf-lo),file_offset+leaf,hi-leaf,
                                          learning,literals,literal.kind);
        },[&] {
            if (!device) return false;
            page=scan_gpu(*device,out,base,base+front->end,limit,front->bytes,true,true);
            return !page || *page;
        });
        if (!page) throw std::runtime_error("GPU string search failed");
        if (*page) return true;
        if (prefetch) std::swap(front,spare);
        if (warming) {
            for (std::size_t i=0;i<n;++i) {
                const auto &slot=slots[i];
                if (slot.bytes.empty() || slot.first<std::min(stop,slot.base+slot.end)) {
                    warming=false;
                    break;
                }
            }
            if (!warming) continue;
        }
        for (std::size_t i=0;i<n;++i) {
            const auto leaf=aligned+i*step;
            block_index->commit_stream(staged[i],file_offset+leaf,std::min(step,length-leaf),
                                       learning,literals,literal.kind);
            if (block_index->loaded()) learning=false;
            if (device && i<prefix_leaves) {
                if ((i+1==prefix_leaves || i+1==n) && cursor>=delivery_end) {
                    out.limited=cursor<length;
                    return true;
                }
                continue;
            }
            const auto &slot=slots[i];
            if (slot.bytes.empty()) return false;
            const auto hi=std::min(slot.base+slot.end,stop);
            if (measure) compute_ms+=slot.compute_ms/n;
            if (warming) continue;
            cursor=std::min(delivery_end,std::max(cursor,slot.first));
            if (cursor<hi) {
                if (text_) {
                    while (cursor<hi && cursor<delivery_end)
                        if (scan_text_window(out,data,0,std::min(hi,page_end(cursor)),limit)) {
                            out.limited=cursor<length;
                            return true;
                        }
                } else if (scan_bytes(out,slot.bytes,slot.base,hi,limit,true)) return true;
            }
            if (!out.hits.empty() && cursor>=delivery_end) {
                out.limited=cursor<length;
                return true;
            }
        }
        if (warming) {prepared=stop;continue;}
        if (measure && SearchLaunch::profitable(compute_ms,cursor-initial,end-cursor) &&
            gpu::Device::poll(mode,true)) return false;
    }
    return cursor==length;
}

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
    // A small initial selection must not fix the number of workers for
    // all later whole-file sweeps in the session.
    const auto count=access==ReadMode::Parallel && data.size()>=search_detail::ParallelSearch::window_size ?
        std::min(search_detail::search_worker_limit(),24u) : search_detail::search_workers();
    if (worker_count<count) {
        workers=std::make_unique<search_detail::ParallelSearch>(count);
        worker_count=count;
    }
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
    const bool cacheable = stable && !clipped && lookahead <= halo;
    const auto ahead = cacheable ? halo : lookahead;
    const auto retained=learning || learning_literals ? std::max(lookahead,search_detail::BlockIndex::prefix-1) : lookahead;
    auto view = [&](std::size_t from, std::size_t last, std::size_t overlap, bool buffered) {
        const auto length = last - from + std::min(overlap, data.size() - last);
        if (!streamed.empty()) return streamed.subspan(from - base, length);
        return buffered ? window_bytes(from, length) : data.subspan(from, length);
    };

    // A cached upload can be read from the file view only if a dense tile
    // needs CPU replay. Its normal dispatch need not read the file again.
    const auto gpu_end = std::min(split, end);
    const auto upload_size = split - base + std::min(ahead, data.size() - split);
    const auto cached=cacheable ? resident.find(file_offset+base) : nullptr;
    const bool uploaded=cached && cached->size>=upload_size+15;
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
    const auto bytes = view(first, end, retained, true);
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
                                            unsigned limit, std::span<const std::uint8_t> bytes,bool cacheable,bool staged) {
    const auto available = bytes.size();
    gpu::Buffer *tile = &scratch;
    if (cacheable) {
        const auto key = file_offset + base;
        if (auto cached=resident.find(key); cached && cached->size>=available+15) tile=cached;
        else if (auto fresh=resident.replace(key,available+15,d.resident_budget,d.resident_budget/read_size)) {
            tile=fresh;
            if (!d.reserve(*tile,available+15,CL_MEM_READ_ONLY) || !d.write(*tile,bytes.data(),available)) {
                resident.erase(key);
                return {};
            }
        }
    }
    if (tile == &scratch && (!d.reserve(scratch, available + 15, CL_MEM_READ_ONLY) ||
                             !d.write(scratch, bytes.data(), available)))
        return {};
    // The bytes are already on the host for a new upload. A resident tile
    // can answer without touching a previously evicted file mapping.
    if (!staged && (tile==&scratch || access==ReadMode::Parallel))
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
        return scan_bytes(out,bytes,base,end,limit,staged,staged);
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
bool SessionSearch::SavedQuery::project(std::size_t begin,std::size_t end,bool current_bom,
                                        std::vector<NativeAnswer::Hit> &result) const {
    if (end-offset>verified) return false;
    // An endpoint can remove the adjacent byte that selected a UTF-16
    // spelling. Recheck affected wide hits in the clipped physical view.
    if (word.size()>=2) for (const auto &hit:hits) {
        if (hit.encoding!="utf16le" && hit.encoding!="utf16be") continue;
        constexpr auto n=search_detail::wide_context;
        if ((begin>offset && (has_bom || current_bom || (hit.offset<begin+n && hit.offset+hit.size+n>begin))) ||
            (end<offset+length && hit.offset<end+n && hit.offset+hit.size+n>end)) return false;
    }
    auto it=hits.begin();
    for (;it!=hits.end() && it->offset<begin;++it) {
        // Starting inside a greedy match can expose previously skipped,
        // overlapping matches of that encoding, even far beyond this boundary.
        if (begin-it->offset<it->size) return false;
    }
    result.clear();
    for (;it!=hits.end() && it->offset<end;++it)
        if (it->size<=end-it->offset) result.push_back(*it);
    return true;
}

NativeAnswer SessionSearch::query(std::string_view word, std::uint32_t limit, bool resume, std::size_t occupied) {
    NativeAnswer out;
    if (resume && !active) {
        out.error = "search-next requires a previous search";
        return out;
    }
#ifdef _WIN32
    if (!stable) {
        // Keep only the user's continuation offset and greedy cursors.
        // Even the original sparse extent list can now be out of date.
        input_begin=input_end=dense_end=found_end=0;
        allocated.reset();
        if (source && data.size()>=search_detail::BlockIndex::min_file) {
            BY_HANDLE_FILE_INFORMATION info{};
            if (GetFileInformationByHandle(source->native_handle(),&info) &&
                (info.dwFileAttributes&FILE_ATTRIBUTE_SPARSE_FILE))
                allocated=search_detail::sparse_ranges(source->native_handle(),source_offset,source_offset+data.size());
        }
        deferred_index=true;
    }
#endif
    if (!resume) {
        if (word.empty()) {
            out.error = "expected search text";
            return out;
        }
        active = true;
        text_.reset();
        if (big_only || little_only || !search_detail::ascii_text(word))
            text_.emplace(word,ignore_case,big_only,little_only);
        saved_slot = saved_count;
        replay_pos = 0;
        projected = false;
        if (stable && word.size() <= (16u << 10)) {
            const auto end=file_offset+data.size();
            const bool bom=search_detail::ByteOrder::detect(data).kind!=3;
            std::size_t start=0;
            for (std::size_t i=0;i<saved.size();++i) {
                const auto &entry=saved[i];
                if (entry.word!=word || entry.offset>file_offset || end-entry.offset>entry.length) continue;
                if (entry.offset==file_offset && entry.length==data.size()) {
                    saved_slot=i;
                    if (entry.complete) break;
                } else if (entry.project(file_offset,end,bom,subset)) {
                    saved_slot=i;
                    projected=true;
                    break;
                }
                const auto first=entry.offset+entry.first-(entry.first!=0);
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
                entry.has_bom=bom;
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
    if (text_) out=scan_text(word,limit,resume,entry ? entry->first : 0,occupied);
    else {
        out=scan(word,limit,resume,entry ? entry->first : 0,occupied);
        // Scans partition by the first printable byte of the shared
        // wide pattern. A BE occurrence at end-1 belongs to this page,
        // even though its printable bytes begin in the next interval.
        // Consume only that occurrence. A later LE match at end stays
        // eligible, and next[1] protects CPU/GPU replay from duplicates.
        const auto end=delivery_end;
        if (!out.hits.empty() && out.hits.size()<limit && end<data.size() &&
            patterns[1]->projected() && next[1]<end && patterns[1]->size()<=data.size()-end &&
            !data[end-1] && patterns[1]->matches(data.data()+end)) {
            const auto hit=search_detail::wide_payload(data,end,patterns[1]->size(),
            search_detail::ByteOrder::detect(data,0,file_offset));
            if (hit && hit.at==end-1) {
                next[1]=hit.at+hit.size;
                out.hits.push_back({file_offset+hit.at,"utf16be",false,static_cast<std::uint32_t>(hit.size)});
            }
        }
    }
    if (entry && entry->hits.size() <= saved_hit_limit) {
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

// A hit near this page's cursor requires no proof about the rest of the
// file. Delay a whole-file version check until a query really has to skip
// bytes. This probe never sets a suppression cursor or publishes a mask.
bool SessionSearch::nearby_hit(std::size_t first,std::size_t size) const {
    const auto end=first+std::min(size,data.size()-first);
    if (text_) return text_->visit(data,first,end,[](auto,auto,auto,auto){return true;},text_next_);
    return visit_hits(data,0,first,end,[&](unsigned k,std::size_t pos) {
        if (!patterns[k]->projected()) return true;
        const auto hit=search_detail::wide_payload(data,pos,patterns[k]->size(),
            search_detail::ByteOrder::detect(data,0,file_offset));
        return hit && hit.at>=next[k];
    });
}

void SessionSearch::prepare_index(std::string_view word,std::size_t occupied) {
    deferred_index=filtered=parallel_candidates=learning=learning_literals=false;
    range_index=0;
    candidates.clear();
    if (cursor>=data.size()) return;
    if (allocated) {
        if (word.find_first_not_of('\0')!=std::string_view::npos) {
            filtered=true;
            search_detail::SparseView{*allocated,source_offset}.candidates(candidates,data.size(),lookahead);
        }
        return;
    }
    if (!block_index) return;
    if (block_index->may_verify_contents()) {
        // Revalidating an entire artifact to search a small subsection
        // costs more I/O than visiting every byte of that subsection.
        if (source && data.size()<source->size()/8) return;
        if (nearby_hit(cursor,probe_size)) {
            deferred_index=true;
            return;
        }
    }
    // Three encodings, with up to four simple-fold spellings each.
    std::array<search_detail::BlockMask,3*search_detail::unicode::Variants::capacity> masks{};
    std::size_t count=0;
    if (text_) {
        text_->filters(block_index->prefix,[&](auto key){masks[count++]=search_detail::word_mask(key);});
    } else {
        for (const auto &p:patterns) if (p && p->size()) masks[count++]=block_index->query_mask(*p);
    }
    const auto interested=std::span(masks).first(count);
    const auto budget=literal_budget(access);
    const auto room=budget-std::min(budget,occupied);
    if (!block_index->loaded()) {
        const auto checked=cursor+std::min(probe_size,data.size()-cursor);
        const auto horizon=cursor+std::min({data.size()-cursor,data.size()/8,search_detail::ParallelSearch::window_size});
        std::size_t budget=read_size;
        block_index->load(interested,[&](std::size_t lo,std::size_t hi) {
            // A saved candidate is only an I/O hint. If its bytes match,
            // still scan from the original cursor for earlier hits.
            lo=std::max(lo,file_offset+checked);
            hi=std::min(hi,file_offset+horizon);
            if (!budget || lo>=hi) return false;
            const auto width=std::min(hi-lo,budget);
            budget-=width;
            deferred_index=nearby_hit(lo-file_offset,width);
            return deferred_index;
        },{&literal,literal.active() ? 1u : 0u},room);
    }
    // An unstable disk identity can still reuse masks learned in this
    // same open mapping. Only whole, aligned blocks may be published.
    learning=!block_index->loaded() && data.size()>=search_detail::BlockIndex::min_file;
    if (literal.active()) {
        // Small mappings wait for a second query. For a large mapping
        // queue only completed blocks as the foreground moves on.
        // Streamed windows are available only during the current read.
        bool streaming=source && access==ReadMode::Buffered;
#ifdef _WIN32
        streaming|=source && access==ReadMode::Disk && lookahead<=read_size;
#endif
        const bool sweep=source && access==ReadMode::Parallel &&
            data.size()>=search_detail::ParallelSearch::window_size;
        learning_literals=streaming || sweep || (query_id>1 && block_index->has_blocks());
        if (learning_literals) {
            learning_literals=block_index->prepare_literals(file_offset,file_offset+data.size(),room,literal.kind);
        }
    }
    if (auto selected=block_index->select(interested,file_offset,file_offset+data.size(),literal)) {
        // A large buffered artifact can have a much smaller surviving set.
        // Apply the normal memory budget to just these ranges.
        parallel_candidates=access==ReadMode::Buffered && read_mode(selected->bytes)==ReadMode::Parallel;
        candidates=std::move(selected->ranges);
        filtered=true;
    }
}

bool SessionSearch::scan_text_window(NativeAnswer &out,std::span<const std::uint8_t> bytes,std::size_t base,
                                     std::size_t end,unsigned limit) {
    auto eligible=text_next_;
    for (auto &at:eligible) at=std::max(at,base)-base;
    const auto filled=text_->visit(bytes,cursor-base,end-base,[&](auto pos,auto size,auto encoding,unsigned kind) {
        const auto at=base+pos;
        if (out.hits.empty()) delivery_end=page_end(at);
        out.hits.push_back({file_offset+at,encoding,false,static_cast<std::uint32_t>(size)});
        text_next_[kind]=at+size;
        if (kind) text_next_[3-kind]=at+size;
        if (out.hits.size()<limit) return false;
        cursor=at;
        return true;
    },eligible,search_detail::ByteOrder::detect(data,base,file_offset));
    if (!filled) cursor=end;
    return filled;
}

NativeAnswer SessionSearch::scan_text(std::string_view word,unsigned limit,bool resume,std::size_t start,
                                      std::size_t occupied) {
    NativeAnswer out;
    const auto &text=*text_;
    if (!resume) {
        ++query_id;
        text_next_={};
        cursor=start;
        lookahead=text.ahead();
        literal=search_detail::LiteralQuery(word,text);
    }
    if (!resume || deferred_index) {
        prepare_index(word,occupied);
        probe_end=cursor+std::min(probe_size,data.size()-cursor);
    }
    delivery_end=data.size();
#ifdef _WIN32
    bool tried_parallel_file=false;
#endif
    while (cursor<delivery_end) {
        auto end=delivery_end;
        if (filtered) {
            while (range_index<candidates.size() && candidates[range_index].second<=cursor) ++range_index;
            if (range_index==candidates.size()) {cursor=data.size();break;}
            cursor=std::max(cursor,candidates[range_index].first);
            end=std::min(end,candidates[range_index].second);
            if (cursor>=end) break;
        }
        // Independent starts let the CPU search variable-width encodings
        // without treating a word's UTF-8 byte count as its on-disk width.
        constexpr std::size_t step=512u<<10;
        const bool probing=cursor<probe_end;
        if (out.hits.empty() && !probing && !deferred_index && access==ReadMode::Parallel && search_detail::search_workers()>1 &&
            end-cursor>=8*step) {
#ifdef _WIN32
            if (!tried_parallel_file && !allocated && (learning || learning_literals) &&
                end-cursor>=search_detail::ParallelSearch::window_size) {
                if (scan_parallel_file(out,limit,end)) return out;
                tried_parallel_file=cursor<end;
                if (cursor>=end || !out.hits.empty() || end-cursor<8*step) continue;
            }
#endif
            std::array<std::size_t,32> earliest;
            const auto n=std::min<std::size_t>(earliest.size(),(end-cursor)/step);
            const auto stop=cursor+n*step;
            pool().each_index(n,[&](std::size_t i) noexcept {
                const auto lo=cursor+i*step;
                earliest[i]=stop;
                text.visit(data,lo,lo+step,[&](auto at,auto,auto,auto){earliest[i]=at;return true;},
                           {},search_detail::ByteOrder::detect(data,0,file_offset));
            });
            const auto first=*std::min_element(earliest.begin(),earliest.begin()+n);
            observe(data,0,cursor,first,true);
            cursor=first;
            if (cursor==stop) continue;
        }
        const auto start_at=cursor;
        const auto stop=std::min(probing ? std::min(end,probe_end) : end,page_end(start_at));
        const auto base=start_at-std::min(start_at,search_detail::wide_context);
        const auto available=data.size()-stop;
        const auto tail=std::min(lookahead,available);
        const auto bytes=window_bytes(base,stop-base+tail+std::min(search_detail::wide_context,available-tail));
        const auto filled=scan_text_window(out,bytes,base,stop,limit);
        observe(bytes,base,start_at,cursor);
        if (filled) break;
    }
    out.limited=cursor<data.size();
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
        patterns[1].emplace(word,ignore_case,true,true);
        std::size_t longest = 0;
        for (const auto &p : patterns)
            if (p->width()<=data.size())
                longest=std::max(longest,p->width());
        lookahead = longest ? longest - 1 : 0;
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
        literal=search_detail::LiteralQuery(word,*patterns[0],*patterns[1]);
    }
    if (!resume || deferred_index) {
        prepare_index(word,occupied);
        auto first=cursor;
        if (filtered) {
            const auto interval=std::find_if(candidates.begin(),candidates.end(),[&](auto v){return v.second>cursor;});
            if (interval!=candidates.end()) first=std::max(first,interval->first);
        }
        probe_end=first+std::min(probe_size,data.size()-first);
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
#ifdef _WIN32
    bool tried_parallel_file=false;
#endif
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
        // A filter can split the file into multiple long runs. Leave
        // only the two partial tiles of each run to the mapped path.
        const auto whole_end=range_end==data.size() ? range_end : range_end/tile_size*tile_size;
        if (!tried_parallel_file && mode==GpuMode::On && !failed && !words.empty() && !allocated &&
            out.hits.empty() && access==ReadMode::Parallel && (learning || learning_literals) &&
            cursor%tile_size==0 && lookahead<=halo && whole_end>=cursor &&
            whole_end-cursor>=search_detail::ParallelSearch::window_size) {
            if (scan_parallel_file(out,limit,whole_end)) return out;
            tried_parallel_file=cursor<whole_end;
            if (cursor!=previous) continue;
        }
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
        if (!tried_parallel_file && !probe && !device && !allocated && out.hits.empty() &&
            access==ReadMode::Parallel && (learning || learning_literals) &&
            range_end-cursor>=search_detail::ParallelSearch::window_size) {
            if (scan_parallel_file(out,limit,range_end)) return out;
            tried_parallel_file=cursor<range_end;
            // Fall back at the exact first unread start. The previous
            // tile bounds may be obsolete after a partial read.
            if (cursor!=previous) continue;
        }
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
        if (stable && !first_buffered && !filtered && access != ReadMode::Disk && base && cursor == base && end - base == tile_size &&
            lookahead <= halo && data.size() - end >= halo && out.hits.empty() && next[0] <= base && next[1] <= base) {
            proof = identify_window(base);
            // An ASCII payload at byte zero of a repeated tile can be a
            // complete UTF-16BE string only if the preceding tile ends in
            // zero. That byte was outside the comparison, so recheck it.
            if (proof && proof->absent == query_id &&
                (!patterns[1]->projected() || !patterns[1]->matches(data.data()+base))) {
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
