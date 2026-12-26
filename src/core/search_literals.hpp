#pragma once
#include "search_captured.hpp"
#include "search_literal_bits.hpp"
#include "search_parallel.hpp"
#include <deque>
#include <map>
#include <memory>

namespace dfa::search_detail {
enum class LiteralKind { Quads, Triples, BytePairs };

struct LiteralQuery {
    static constexpr std::size_t prefix=32;
    std::array<std::uint32_t,prefix-3> hashes{};
    LiteralKind kind=LiteralKind::Quads;
    std::size_t count=0;
    struct Pairs {
        std::array<std::uint16_t,2*prefix-1> keys{};
        std::size_t count=0;
    };
    Pairs narrow,wide;
    bool byte_pairs() const { return kind==LiteralKind::BytePairs; }
    bool active() const { return count || byte_pairs(); }

    LiteralQuery()=default;
    explicit LiteralQuery(std::string_view word) {
        const auto n=std::min(word.size(),prefix);
        if (n<3 || !std::all_of(word.begin(),word.end(),[](unsigned char c){return LiteralBits::printable(c);}))
            return;
        const auto *p=reinterpret_cast<const std::uint8_t *>(word.data());
        if (n==3) {
            kind=LiteralKind::Triples;
            hashes[count++]=LiteralBits::narrow<3>(p);
        } else for (std::size_t i=0;i+4<=n;++i) hashes[count++]=LiteralBits::narrow(p+i);
    }
    LiteralQuery(std::string_view word,const Pattern &utf8,const Pattern &utf16) : LiteralQuery(word) {
        if (count || std::ranges::all_of(word,[](unsigned char c){return c<128;})) return;
        narrow.count=utf8.fixed_pairs(narrow.keys);
        wide.count=utf16.fixed_pairs(wide.keys);
        if (narrow.count && wide.count) kind=LiteralKind::BytePairs;
    }
};

// Extra bits are private to the open mapping. A saved byte mask, a
// partial range, or an evicted page never implies these bits exist.
class LiteralIndex {
    static constexpr auto slot(LiteralKind kind) { return static_cast<std::size_t>(kind); }
    struct Block {
        std::unique_ptr<std::uint64_t[]> data;
        unsigned words=0;
        void build(std::span<const std::uint8_t> bytes,LiteralKind kind,bool small) noexcept {
            LiteralBits scratch;
            const bool pairs=kind==LiteralKind::BytePairs;
            if (pairs) scratch.pairs(bytes);
            else {
                const bool triples=kind==LiteralKind::Triples;
                std::size_t pos=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
                if (has_search_avx2()) pos=avx2_literal_bits(bytes.data(),bytes.size(),scratch,triples);
#endif
                if (triples) scratch.scalar<3>(bytes.subspan(pos));
                else scratch.scalar(bytes.subspan(pos));
            }
            // Fold rather than truncate. All the bits of every gram
            // survive, at a resolution chosen from this block's density.
            unsigned used=0;
            for (auto v:scratch.bits) used+=std::popcount(v);
            // Dense byte-pair blocks can contain both halves of most
            // folded buckets. Keep all 16 key bits in that case.
            unsigned n=1024;
            if (used<2500) n=128;
            else if (used<(small ? 8192 : pairs ? 9000 : 14600)) n=256;
            else if (pairs && used<17000) n=512;
            auto copy=std::unique_ptr<std::uint64_t[]>(new (std::nothrow) std::uint64_t[n]);
            if (!copy) return;
            for (unsigned i=0;i<n;++i) {
                auto value=scratch.bits[i];
                for (auto j=i+n;j<scratch.bits.size();j+=n) value|=scratch.bits[j];
                copy[i]=value;
            }
            data=std::move(copy);
            words=n;
        }
        bool includes(const LiteralQuery &key) const {
            if (!words) return true;
            auto present=[&](std::uint32_t k) { return data[(k>>6)&(words-1)]&(UINT64_C(1)<<(k&63)); };
            if (key.byte_pairs()) {
                // One encoding can be absent even when the other occurs.
                // Reject a start range only after excluding both.
                const auto possible=[&](const LiteralQuery::Pairs &pairs) {
                    return std::ranges::all_of(std::span(pairs.keys).first(pairs.count),present);
                };
                return possible(key.narrow) || possible(key.wide);
            }
            for (std::size_t i=0;i<key.count;++i) {
                const auto h=key.hashes[i];
                if (!present(h) || !present(h>>16)) return false;
            }
            return true;
        }
    };
    static constexpr std::size_t blocks=64;
    struct Page {
        std::array<Block,blocks> items;
        std::size_t bytes=sizeof(Page),width=0;
        unsigned count=0;
        LiteralKind kind=LiteralKind::Quads;
        std::uint64_t pending=0;  // Owned by the query thread.
        std::atomic<std::uint64_t> ready{0};
        bool busy(unsigned i) const { return (pending>>i)&1; }
    };
    // A queued job borrows the session mapping, never an I/O buffer.
    // Pages are stable map nodes and cannot be evicted while pending.
    struct Job {
        Page *page;
        std::span<const std::uint8_t> data;
        std::size_t origin,base,total;
        std::uint64_t mask;
        const CapturedLayout *capture;
        void build(unsigned i) const noexcept {
            const auto offset=(base+i)*page->width;
            const auto n=std::min(page->width+overlap,total-offset);
            const auto bytes=capture ? capture->filter_bytes(data,offset,n) : data.subspan(offset-origin,n);
            if (bytes.size()==n) page->items[i].build(bytes,page->kind,page->width<step);
        }
    };
    struct Background {
        std::deque<Job> queue;
        std::mutex mutex;
        std::condition_variable wake;
        bool stopping=false;
        std::vector<std::jthread> threads;
        void run() {
            std::unique_lock lock(mutex);
            for (;;) {
                wake.wait(lock,[&] {return stopping || !queue.empty();});
                if (stopping) return;
                auto job=queue.front();
                queue.pop_front();
                lock.unlock();
                for (auto bits=job.mask;bits;bits&=bits-1) job.build(std::countr_zero(bits));
                job.page->ready.fetch_or(job.mask,std::memory_order_release);
                lock.lock();
            }
        }
        Background() {
            const auto n=std::max(1u,search_workers()/2);
            threads.reserve(n);
            for (unsigned i=0;i<n;++i) {
                try { threads.emplace_back([this]{run();}); }
                catch (const std::system_error &) { break; }
                catch (const std::bad_alloc &) { break; }
            }
        }
        ~Background() {
            {
                std::lock_guard lock(mutex);
                stopping=true;
            }
            wake.notify_all();
            threads.clear();
        }
        bool submit(const Job &job) {
            if (threads.empty()) return false;
            {
                std::lock_guard lock(mutex);
                queue.push_back(job);
            }
            wake.notify_one();
            return true;
        }
    };
    // Keep triples separate. Using them for every printable query produces
    // more candidates for long words, particularly in text-heavy files.
    std::array<std::map<std::size_t,Page>,3> indexes;
    std::unique_ptr<Background> background;
    std::size_t used=0,outstanding=0;
    std::array<std::size_t,3> stored{};
    std::size_t pair_width=step;
    std::size_t width(LiteralKind kind) const { return kind==LiteralKind::BytePairs ? pair_width : step; }
    std::size_t allowance=0;
    static constexpr std::size_t reserve=sizeof(Page)+sizeof(LiteralBits)*blocks;
    void publish(Page &page,std::uint64_t mask) {
        for (;mask;mask&=mask-1) {
            const auto cost=page.items[std::countr_zero(mask)].words*sizeof(std::uint64_t);
            used+=cost;
            page.bytes+=cost;
            if (cost) { ++stored[slot(page.kind)]; ++page.count; }
        }
    }
public:
    static constexpr std::size_t step=256u<<10,span=blocks*step,overlap=2*LiteralQuery::prefix-1;
    bool complete(std::size_t total,LiteralKind kind=LiteralKind::Quads) const {
        return total && stored[slot(kind)]==1+(total-1)/width(kind);
    }
    std::size_t bytes() const { return used; }
    // Publish completed masks between requests. A query already in
    // progress sees a fixed set of candidates, including on search-next.
    void collect() {
        if (!outstanding) return;
        for (auto &pages:indexes) for (auto &[base,page]:pages) {
            if (!page.pending) continue;
            const auto done=page.ready.exchange(0,std::memory_order_acquire);
            page.pending&=~done;
            outstanding-=std::popcount(done);
            used-=std::popcount(done)*sizeof(LiteralBits);
            publish(page,done);
        }
    }
    // Do not churn the whole index during a sweep larger than the
    // allowance. A narrower selection can reclaim out-of-range pages.
    bool admit(std::size_t first,std::size_t last,std::size_t budget) {
        if (first>=last) return false;
        allowance=budget;
        // Raw byte pairs are common in ordinary binary data. Smaller blocks
        // keep unrelated occurrences from admitting a whole 256 KiB range.
        // An 8 KiB dense bitmap costs 1/8 of a 64 KiB block or 1/16
        // of a 128 KiB block. Choose the smallest grid that fits.
        // Fix the grid while any page is present, including pending jobs.
        if (indexes[slot(LiteralKind::BytePairs)].empty()) {
            const auto length=last-first-1;
            pair_width=length/8<budget ? step/4 : length/16<budget ? step/2 : step;
        }
        if (used+reserve<=allowance) return true;
        for (auto &pages:indexes) for (auto it=pages.begin();it!=pages.end();) {
            const auto page_size=blocks*it->second.width;
            if (it->second.pending || (it->first>=first/page_size && it->first<=(last-1)/page_size)) { ++it; continue; }
            used-=it->second.bytes;
            stored[slot(it->second.kind)]-=it->second.count;
            it=pages.erase(it);
        }
        return used+reserve<=allowance;
    }
    template<class Known>
    void observe(std::span<const std::uint8_t> bytes,std::size_t origin,std::size_t first,std::size_t end,
                 std::size_t total,Known known,ParallelSearch *workers,bool defer=false,LiteralKind kind=LiteralKind::Quads,
                 const CapturedLayout *capture=nullptr,std::size_t selected=0) {
        const auto length=capture ? selected : bytes.size();
        if (first>=end || end>length || origin>=total || length>total-origin) return;
        auto &pages=indexes[slot(kind)];
        const auto unit=width(kind);
        auto at=(origin+first)/unit;
        if (at*unit<origin) ++at;
        const auto visible=origin+length,finish=origin+end;
        const auto last=finish==total ? 1+(total-1)/unit :
            std::min(finish,visible==total ? visible : visible-std::min(visible,overlap))/unit;
        while (at<last && used+reserve<=allowance) {
            const auto group=at/blocks,base=group*blocks;
            const auto stop=std::min(last,base+blocks);
            auto it=pages.find(group);
            std::array<unsigned,blocks> ids;
            std::size_t count=0;
            std::uint64_t mask=0;
            for (;at<stop;++at) {
                const auto i=static_cast<unsigned>(at-base);
                if (it!=pages.end() && (it->second.busy(i) || it->second.items[i].words)) continue;
                if (!known(at*unit)) continue;
                ids[count++]=i;
                mask|=UINT64_C(1)<<i;
            }
            if (!count) continue;
            if (it==pages.end()) {
                it=pages.try_emplace(group).first;
                it->second.kind=kind;
                it->second.width=unit;
                used+=sizeof(Page);
            }
            auto &page=it->second;
            const Job job{&page,bytes,origin,base,total,mask,capture};
            if (defer) {
                if (!background) background=std::make_unique<Background>();
                if (background->submit(job)) {
                    page.pending|=mask;
                    outstanding+=count;
                    used+=count*sizeof(LiteralBits);
                    continue;
                }
            }
            auto build=[&](std::size_t j) noexcept {job.build(ids[j]);};
            if (workers && count>1) workers->each_index(count,build);
            else for (std::size_t i=0;i<count;++i) build(i);
            publish(page,mask);
        }
    }
    void observe_capture(std::span<const std::uint8_t> bytes,const CapturedLayout &layout,
                         std::size_t origin,std::size_t length,std::size_t first,std::size_t end,
                         LiteralKind kind,bool defer=true) {
        observe(bytes,origin,first,end,layout.total,[](auto){return true;},nullptr,defer,kind,&layout,length);
    }
    template<class Include>
    void select(const LiteralQuery &key,std::size_t first,std::size_t last,Include include) const {
        const auto &pages=indexes[slot(key.kind)];
        if (!key.active() || pages.empty()) return include(first,last);
        const auto unit=width(key.kind),page_size=blocks*unit;
        auto start=first;
        for (auto it=pages.lower_bound(first/page_size);it!=pages.end() && it->first*page_size<last;++it) {
            auto pos=std::max(first,it->first*page_size);
            auto i=pos%page_size/unit;
            for (;i<blocks && pos<last;++i) {
                const auto end=pos+std::min(last-pos,unit-pos%unit);
                if (!it->second.busy(static_cast<unsigned>(i)) && !it->second.items[i].includes(key)) {
                    if (start<pos) include(start,pos);
                    start=end;
                }
                pos=end;
            }
        }
        if (start<last) include(start,last);
    }
};
} // namespace dfa::search_detail
