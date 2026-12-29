#pragma once
#include "search_captured.hpp"
#include "search_literal_bits.hpp"
#include "search_parallel.hpp"
#include "search_period.hpp"
#include "search_text.hpp"
#include <deque>
#include <map>
#include <memory>
#include <vector>

namespace dfa::search_detail {
enum class LiteralKind { Quads, Triples, BytePairs };

struct LiteralQuery {
    static constexpr std::size_t prefix=32;
    std::array<std::uint32_t,prefix-3> hashes{};
    LiteralKind kind=LiteralKind::Quads;
    std::size_t count=0;
    std::array<std::uint16_t,prefix-2> triples{};
    std::size_t triple_count=0;
    struct Pairs {
        std::array<std::uint16_t,2*prefix-1> keys{};
        std::size_t count=0;
    };
    std::vector<Pairs> spellings;
    bool byte_pairs() const { return kind==LiteralKind::BytePairs; }
    bool active() const { return count || !spellings.empty(); }
    template<class Present>
    bool possible(Present present) const {
        // A spelling can start on either alignment. Reject a range
        // only after excluding every spelling of the logical term.
        if (!spellings.empty()) return std::ranges::any_of(spellings,[&](const Pairs &form) {
            return std::ranges::all_of(std::span(form.keys).first(form.count),present);
        });
        return std::ranges::all_of(std::span(triples).first(triple_count),present);
    }

    LiteralQuery()=default;
    explicit LiteralQuery(std::string_view word) {
        const auto n=std::min(word.size(),prefix);
        if (n<3 || !std::all_of(word.begin(),word.end(),[](unsigned char c){return LiteralBits::printable(c);}))
            return;
        const auto *p=reinterpret_cast<const std::uint8_t *>(word.data());
        for (std::size_t i=0;i+3<=n;++i) triples[triple_count++]=LiteralBits::compact_key(p+i);
        if (n==3) {
            kind=LiteralKind::Triples;
            hashes[count++]=LiteralBits::narrow<3>(p);
        } else for (std::size_t i=0;i+4<=n;++i) hashes[count++]=LiteralBits::narrow(p+i);
    }
    LiteralQuery(std::string_view word,const Pattern &utf8,const Pattern &utf16) : LiteralQuery(word) {
        if (count || std::ranges::all_of(word,[](unsigned char c){return c<128;})) return;
        spellings.resize(2);
        spellings[0].count=utf8.fixed_pairs(spellings[0].keys);
        spellings[1].count=utf16.fixed_pairs(spellings[1].keys);
        if (spellings[0].count && spellings[1].count) kind=LiteralKind::BytePairs;
        else spellings.clear();
    }
    LiteralQuery(std::string_view word,const TextQuery &text) : LiteralQuery(word) {
        if (count || text.ascii()) return;
        // Dense text masks include all byte triples. A spelling without
        // three fixed bytes disables exclusion for the whole query.
        const auto fixed=text.compact_forms([&](auto bytes) {
            const auto n=std::min(bytes.size(),2*prefix);
            auto &form=spellings.emplace_back();
            for (std::size_t i=0;i+3<=n;++i) form.keys[form.count++]=LiteralBits::compact_key(bytes.data()+i);
        });
        if (!fixed) spellings.clear();
        else if (!spellings.empty()) kind=LiteralKind::Triples;
    }
};

// Extra bits are private to the open mapping. A saved byte mask, a
// partial range, or an evicted page never implies these bits exist.
class LiteralIndex {
    static constexpr auto slot(LiteralKind kind) { return static_cast<std::size_t>(kind); }
public:
    struct Block {
        std::unique_ptr<std::uint64_t[]> data;
        unsigned words=0;
        bool compact=false;
        static bool dense_text(std::span<const std::uint8_t> bytes) {
            if (bytes.size()<4096) return false;
            const auto sample=bytes.first(1024);
            if (std::count_if(sample.begin(),sample.end(),LiteralBits::printable)>700) return true;
            // Dense multibyte text often has few printable ASCII bytes.
            // A near-uniform alphabet would saturate a raw triple table.
            std::array<bool,256> seen{};
            unsigned high=0,distinct=0;
            for (auto c:sample) {
                high+=c>>7;
                if (!seen[c]) {seen[c]=true;++distinct;}
            }
            return high>=128 && distinct<200;
        }
        void build(std::span<const std::uint8_t> bytes,LiteralKind kind,bool small) noexcept {
            LiteralBits scratch;
            // A proven repeat contains every possible seven-byte gram
            // within one period and the six bytes joining the next one.
            if (const auto period=verified_period(bytes)) bytes=bytes.first(period+6);
            const bool pairs=kind==LiteralKind::BytePairs;
            if (pairs) scratch.pairs(bytes);
            else {
                const bool triples=kind==LiteralKind::Triples;
                std::size_t pos=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
                if (has_search_avx2()) {
                    compact=dense_text(bytes);
                    if (compact) {
                        avx2_compact_bits(bytes,scratch);
                        pos=bytes.size();
                    } else pos=avx2_literal_bits(bytes.data(),bytes.size(),scratch,triples);
                }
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
            else if (used<(small ? 8192 : pairs ? 9000 : compact ? 4300 : 14600)) n=256;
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
            if (compact || key.byte_pairs()) return key.possible(present);
            if (!key.spellings.empty()) return true;
            for (std::size_t i=0;i<key.count;++i) {
                const auto h=key.hashes[i];
                if (!present(h) || !present(h>>16)) return false;
            }
            return true;
        }
    };
private:
    static constexpr std::size_t blocks=64;
    struct Page {
        std::array<Block,blocks> items;
        std::size_t bytes=sizeof(Page),width=0;
        unsigned count=0,compact_count=0;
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
    // Sparse blocks benefit from separate triples and quads. Dense text
    // already has every folded triple, usable by either query length.
    std::array<std::map<std::size_t,Page>,3> indexes;
    std::unique_ptr<Background> background;
    std::size_t used=0,outstanding=0;
    std::array<std::size_t,3> stored{};
    std::array<std::size_t,3> compact{};
    std::size_t pair_width=step;
    std::size_t width(LiteralKind kind) const { return kind==LiteralKind::BytePairs ? pair_width : step; }
    std::size_t allowance=0;
    static constexpr std::size_t reserve=sizeof(Page)+sizeof(LiteralBits)*blocks;
    static LiteralKind alternate(LiteralKind kind) {
        return kind==LiteralKind::Quads ? LiteralKind::Triples : LiteralKind::Quads;
    }
    bool shared(LiteralKind kind) const {
        return kind!=LiteralKind::BytePairs && compact[slot(alternate(kind))];
    }
    const Block *available(LiteralKind kind,std::size_t id) const {
        const auto &pages=indexes[slot(kind)];
        const auto it=pages.find(id/blocks);
        const auto i=static_cast<unsigned>(id%blocks);
        if (it==pages.end() || it->second.busy(i)) return nullptr;
        const auto &item=it->second.items[i];
        return item.words ? &item : nullptr;
    }
    bool covered(LiteralKind kind,std::size_t id) const {
        if (!shared(kind)) return false;
        const auto *other=available(alternate(kind),id);
        return other && other->compact;
    }
    void publish(Page &page,std::uint64_t mask) {
        for (;mask;mask&=mask-1) {
            const auto &item=page.items[std::countr_zero(mask)];
            const auto cost=item.words*sizeof(std::uint64_t);
            used+=cost;
            page.bytes+=cost;
            if (cost) { ++stored[slot(page.kind)]; ++page.count; }
            if (cost && item.compact) { ++compact[slot(page.kind)]; ++page.compact_count; }
        }
    }
public:
    static constexpr std::size_t step=256u<<10,span=blocks*step,overlap=2*LiteralQuery::prefix-1;
    bool complete(std::size_t total,LiteralKind kind=LiteralKind::Quads) const {
        if (!total) return false;
        const auto count=1+(total-1)/width(kind);
        if (stored[slot(kind)]==count) return true;
        if (!shared(kind)) return false;
        const auto extra=compact[slot(alternate(kind))];
        if (extra==count) return true;
        if (extra+stored[slot(kind)]<count) return false;
        // Queued workers may have covered overlapping ranges. A sum
        // alone does not establish coverage after mixed observations.
        for (std::size_t i=0;i<count;++i)
            if (!available(kind,i) && !covered(kind,i)) return false;
        return true;
    }
    std::size_t bytes() const { return used; }
    std::size_t remaining() const { return used<allowance ? allowance-used : 0; }
    const Block *compact_block(std::size_t id) const {
        for (auto kind:{LiteralKind::Triples,LiteralKind::Quads})
            if (const auto *block=available(kind,id);block && block->compact) return block;
        return nullptr;
    }
    // A read worker can prepare a full block in its own buffer. Its
    // result occupies a bounded staging slot until the foreground
    // publishes and charges it, or discards the unconsumed suffix.
    bool can_stage(std::size_t count,LiteralKind kind) const {
        return width(kind)==step && used<=allowance && count<=(allowance-used)/(sizeof(LiteralBits)+sizeof(Page));
    }
    bool needs(std::size_t offset,LiteralKind kind) const {
        const auto &pages=indexes[slot(kind)];
        const auto id=offset/step;
        const auto it=pages.find(id/blocks);
        const auto i=static_cast<unsigned>(id%blocks);
        return (it==pages.end() || (!it->second.busy(i) && !it->second.items[i].words)) && !covered(kind,id);
    }
    void commit(std::size_t offset,LiteralKind kind,Block &&block) {
        if (!block.words || used+reserve>allowance) return;
        const auto id=offset/step;
        const auto i=static_cast<unsigned>(id%blocks);
        auto [it,inserted]=indexes[slot(kind)].try_emplace(id/blocks);
        auto &page=it->second;
        if (inserted) {
            page.kind=kind;
            page.width=step;
            used+=sizeof(Page);
        }
        if (page.width!=step || page.busy(i) || page.items[i].words) return;
        page.items[i]=std::move(block);
        publish(page,UINT64_C(1)<<i);
    }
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
            compact[slot(it->second.kind)]-=it->second.compact_count;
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
                if (!known(at*unit) || covered(kind,at)) continue;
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
        if (!shared(key.kind)) return filter(key,first,last,false,include);
        filter(key,first,last,false,[&](auto lo,auto hi) {filter(key,lo,hi,true,include);});
    }
private:
    template<class Include>
    void filter(const LiteralQuery &key,std::size_t first,std::size_t last,bool other,const Include &include) const {
        const auto &pages=indexes[slot(other ? alternate(key.kind) : key.kind)];
        if (!key.active() || pages.empty()) return include(first,last);
        const auto unit=width(key.kind),page_size=blocks*unit;
        auto start=first;
        for (auto it=pages.lower_bound(first/page_size);it!=pages.end() && it->first*page_size<last;++it) {
            auto pos=std::max(first,it->first*page_size);
            auto i=pos%page_size/unit;
            for (;i<blocks && pos<last;++i) {
                const auto end=pos+std::min(last-pos,unit-pos%unit);
                const auto &item=it->second.items[i];
                if (!it->second.busy(static_cast<unsigned>(i)) && (!other || item.compact) && !item.includes(key)) {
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
