#pragma once
#include "dfa/minidump.hpp"
#include "search_parallel.hpp"
#include "search_selection.hpp"
#include "search_text.hpp"
#include <optional>

namespace dfa::search_detail {
// Count captured bytes, not gaps in the module. A chunk can contain several
// runs. CapturedWindow ends each comparison at a missing virtual address.
struct CapturedPlan {
    static constexpr std::size_t step=256u<<10, batch=64;
    struct Chunk {
        std::size_t index,skip,size;
        // Restore optional context to the left of the chunk, stopping
        // at a hole even when the records touch in the file.
        std::size_t seek(CapturedWindow &block,const SearchSelection &view,std::size_t before=0) const {
            block.index=index;
            auto prefix=std::min(skip,before);
            block.skip=skip-prefix;
            while (block.index && prefix<before) {
                const auto prior=block.index-1;
                const auto count=view.ranges[prior].second;
                if (view.rvas[prior]+count!=view.rvas[block.index]) break;
                block.index=prior;
                const auto n=std::min(count,before-prefix);
                block.skip=count-n;
                prefix+=n;
            }
            return prefix;
        }
    };
    std::vector<Chunk> chunks;
    std::size_t total=0,seen=0;
    bool consecutive=false;

    explicit CapturedPlan(const SearchSelection &view) {
        for (std::size_t i=0;i<view.ranges.size();++i) {
            const auto size=view.ranges[i].second;
            total+=size;
            for (std::size_t skip=0;skip<size;) {
                if (chunks.empty() || chunks.back().size==step) chunks.push_back({i,skip,0});
                auto &n=chunks.back().size;
                const auto count=std::min(size-skip,step-n);
                n+=count;
                skip+=count;
            }
        }
        if (view.ordered_runs) {
            const auto [last,size]=view.ranges.back();
            consecutive=view.ranges.front().first+total==last+size;
        }
    }

    struct Starts { std::size_t lo,hi; };
    // A worker can report an overlapping hit. The ordered scanner will
    // decide whether to keep it after committing the preceding starts.
    template<class Test>
    std::uint64_t candidates(std::optional<ParallelSearch> &pool,const SearchSelection &view,std::span<const std::uint8_t> data,
                             std::size_t ahead,std::size_t begin,bool first_only,Test test,
                             std::uint64_t eligible=UINT64_MAX,std::span<const Starts> bounds={}) const {
        if (!eligible) return 0;
        if (!pool) pool.emplace();
        std::atomic_uint64_t found=0;
        pool->each_index(std::min(batch,chunks.size()-begin),[&](std::size_t i) noexcept {
            const auto bit=UINT64_C(1)<<i;
            if (!(eligible&bit)) return;
            if (first_only && (found.load(std::memory_order_relaxed)&(bit-1))) return;
            // Each worker borrows its own small join buffer. Only the
            // offsets and lengths in the selection survive between jobs.
            static thread_local CapturedWindow scratch;
            const auto &chunk=chunks[begin+i];
            const auto [lo,hi]=bounds.empty() ? Starts{0,chunk.size} : bounds[i];
            // An isolated page need not start a fresh matcher. A negative
            // probe of the whole byte stream rules out every contained run.
            // Recheck positives below, since they can cross virtual holes.
            if (consecutive) {
                const auto pos=(begin+i)*step+lo;
                const auto n=hi-lo+std::min(ahead,total-pos-(hi-lo));
                if (!test(data.subspan(view.ranges.front().first+pos,n),hi-lo)) return;
            }
            chunk.seek(scratch,view);
            if (lo) scratch.advance(view,lo);
            try {
                for (auto left=hi-lo;left;) {
                    if (!scratch.read(view,data,ahead,left) || test(scratch.bytes,scratch.starts)) break;
                    left-=scratch.starts;
                    if (!left) return;
                }
            } catch (const std::bad_alloc &) {} // Retry in the ordered scan.
            found.fetch_or(bit,std::memory_order_relaxed);
        });
        return found.load(std::memory_order_relaxed);
    }
};

// Recover surrounding bytes in RVA order. A hit can cross several physical
// fragments, but must never skip a hole in virtual memory.
struct CapturedExcerpt {
    CapturedWindow block;
    std::size_t prefix=0;
    bool select(const SearchSelection &view,std::span<const std::uint8_t> data,
                std::size_t rva,std::size_t length,std::size_t radius) {
        const auto after=std::ranges::upper_bound(view.rvas,rva);
        if (after==view.rvas.begin() || !length) return false;
        const auto i=static_cast<std::size_t>(after-view.rvas.begin()-1);
        const auto within=rva-view.rvas[i];
        if (within>=view.ranges[i].second) return false;
        prefix=CapturedPlan::Chunk{i,within,1}.seek(block,view,radius);
        const auto extra=length-1;
        return block.read(view,data,extra+std::min(radius,SIZE_MAX-extra),prefix+1) &&
               block.bytes.size()>=prefix && length<=block.bytes.size()-prefix;
    }
};

// A run-wide BOM only applies up to the next virtual hole. Ordered hits
// can share this interval even when the capture uses one record per byte.
class CapturedOrder {
    std::size_t first_=0,end_=0;
    ByteOrder order_{};
public:
    ByteOrder at(const SearchSelection &view,unicode::Bytes data,std::size_t base) {
        if (base<first_ || base>=end_) {
            const auto after=std::ranges::upper_bound(view.rvas,base);
            if (after==view.rvas.begin()) return {3,false};
            const auto adjacent=[&](std::size_t i) {
                return view.rvas[i]+view.ranges[i].second==view.rvas[i+1];
            };
            auto i=static_cast<std::size_t>(after-view.rvas.begin()-1),j=i;
            while (i && adjacent(i-1)) --i;
            while (j+1<view.rvas.size() && adjacent(j)) ++j;
            first_=view.rvas[i];
            end_=view.rvas[j]+view.ranges[j].second;
            if (end_-first_<2) order_={3,false};
            else {
                const auto [file,n]=view.ranges[i];
                const auto other=n>1 ? file+1 : view.ranges[i+1].first;
                const std::array head{data[file],data[other]};
                order_=ByteOrder::detect(head);
            }
        }
        return {order_.kind,bool((base-first_)&1),bool(base&1)};
    }
};

// The filter uses positions in a stream of all captured bytes in RVA order.
// A selected section is a contiguous slice of this stream, even when it has
// holes. Concatenation can only add candidates across holes. CapturedWindow
// verifies the real boundaries before any offset can be returned.
struct CapturedLayout {
    std::span<const DumpRange> records;
    std::vector<std::uint32_t> starts;
    std::size_t total=0;
    explicit CapturedLayout(const DumpModule &module) : records(module.ranges) {
        starts.reserve(records.size());
        for (const auto &r:records) {
            starts.push_back(static_cast<std::uint32_t>(total));
            total+=r.size;
        }
    }
    std::size_t position(std::uint32_t rva) const {
        const auto after=std::ranges::upper_bound(records,rva,{},&DumpRange::rva);
        const auto i=std::size_t(after-records.begin())-1;
        return starts[i]+(rva-records[i].rva);
    }
    std::span<const std::uint8_t> filter_bytes(std::span<const std::uint8_t> data,
                                               std::size_t pos,std::size_t count) const noexcept {
        auto i=std::size_t(std::ranges::upper_bound(starts,pos)-starts.begin())-1;
        auto skip=pos-starts[i];
        // Memory64 streams often pack isolated pages back-to-back. Such a
        // contiguous slice needs no join buffer for a negative probe.
        const auto start=records[i].offset+skip;
        auto end=records[i].offset+records[i].size;
        for (auto j=i+1;end-start<count && j<records.size() && records[j].offset==end;++j)
            end+=records[j].size;
        if (end-start>=count) return data.subspan(start,count);
        static thread_local std::vector<std::uint8_t> buffer;
        if (buffer.size()<count) {
            try { buffer.resize(count); }
            catch (const std::bad_alloc &) { return {}; }
        }
        std::size_t copied=0;
        while (copied<count && i<records.size()) {
            const auto &r=records[i++];
            const auto n=std::min(r.size-skip,count-copied);
            std::copy_n(data.data()+r.offset+skip,n,buffer.data()+copied);
            copied+=n;
            skip=0;
        }
        return std::span(buffer).first(copied);
    }
};

// Remember only starts ruled out without using a previous match's cursor.
// A section and the whole module can share these positions in CapturedLayout.
// Keep the tail of a clipped selection eligible for longer, cross-section hits.
struct CapturedMisses {
    std::string word;
    std::vector<std::pair<std::size_t,std::size_t>> spans;
    explicit CapturedMisses(std::string_view text) : word(text) {}
    std::size_t through(std::size_t pos) const {
        const auto i=std::partition_point(spans.begin(),spans.end(),[&](auto r){return r.second<=pos;});
        return i!=spans.end() && i->first<=pos ? i->second : pos;
    }
    void remember(std::size_t lo,std::size_t hi,std::size_t end,std::size_t total,std::size_t ahead) {
        if (end<total) hi=std::min(hi,end-std::min(end,ahead));
        if (lo>=hi) return;
        auto first=std::partition_point(spans.begin(),spans.end(),[&](auto r){return r.second<lo;});
        if (first==spans.end() || first->first>hi) {
            if (spans.size()<256) spans.emplace(first,lo,hi);
            return;
        }
        first->first=std::min(first->first,lo);
        first->second=std::max(first->second,hi);
        auto last=first+1;
        while (last!=spans.end() && last->first<=first->second) {
            first->second=std::max(first->second,last->second);
            ++last;
        }
        spans.erase(first+1,last);
    }
};
} // namespace dfa::search_detail
