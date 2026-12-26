#pragma once
#include "search_captured.hpp"
#include "search_literal_bits.hpp"
#include "search_parallel.hpp"
#include <deque>
#include <map>
#include <memory>

namespace dfa::search_detail {
struct LiteralQuery {
    static constexpr std::size_t prefix=32;
    std::array<std::uint32_t,prefix-3> hashes{};
    std::size_t count=0;
    struct Pairs {
        std::array<std::uint16_t,2*prefix-1> keys{};
        std::size_t count=0;
    };
    Pairs narrow,wide;
    bool byte_pairs() const { return narrow.count && wide.count; }
    bool active() const { return count || byte_pairs(); }

    LiteralQuery()=default;
    explicit LiteralQuery(std::string_view word) {
        const auto n=std::min(word.size(),prefix);
        if (n<4 || !std::all_of(word.begin(),word.end(),[](unsigned char c){return LiteralBits::printable(c);}))
            return;
        const auto *p=reinterpret_cast<const std::uint8_t *>(word.data());
        for (std::size_t i=0;i+4<=n;++i) hashes[count++]=LiteralBits::narrow(p+i);
    }
    LiteralQuery(std::string_view word,const Pattern &utf8,const Pattern &utf16) : LiteralQuery(word) {
        if (count || std::ranges::all_of(word,[](unsigned char c){return c<128;})) return;
        narrow.count=utf8.fixed_pairs(narrow.keys);
        wide.count=utf16.fixed_pairs(wide.keys);
    }
};

// Extra bits are private to the open mapping. A saved byte mask, a
// partial range, or an evicted page never implies these bits exist.
class LiteralIndex {
    struct Block {
        std::unique_ptr<std::uint64_t[]> data;
        unsigned words=0;
        void build(std::span<const std::uint8_t> bytes,bool pairs) noexcept {
            LiteralBits scratch;
            if (pairs) scratch.pairs(bytes);
            else {
                std::size_t pos=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
                if (has_search_avx2()) pos=avx2_literal_bits(bytes.data(),bytes.size(),scratch);
#endif
                scratch.scalar(bytes.subspan(pos));
            }
            // Fold rather than truncate. All the bits of every gram
            // survive, at a resolution chosen from this block's density.
            unsigned used=0;
            for (auto v:scratch.bits) used+=std::popcount(v);
            unsigned n=1024;
            if (used<2500) n=128;
            else if (used<(pairs ? 9000 : 14600)) n=256;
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
        std::size_t bytes=sizeof(Page);
        unsigned count=0;
        bool pairs=false;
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
            static_assert(step==CapturedPlan::step);
            const auto offset=(base+i)*step;
            const auto n=std::min(step+overlap,total-offset);
            const auto bytes=capture ? capture->filter_bytes(data,offset,n) : data.subspan(offset-origin,n);
            if (bytes.size()==n) page->items[i].build(bytes,page->pairs);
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
    // ASCII character grams and raw byte pairs have different meanings.
    // Share the budget and worker queue, never their coverage or masks.
    std::array<std::map<std::size_t,Page>,2> indexes;
    std::unique_ptr<Background> background;
    std::size_t used=0,outstanding=0;
    std::array<std::size_t,2> stored{};
    std::size_t allowance=0;
    static constexpr std::size_t reserve=sizeof(Page)+sizeof(LiteralBits)*blocks;
    void publish(Page &page,std::uint64_t mask) {
        for (;mask;mask&=mask-1) {
            const auto cost=page.items[std::countr_zero(mask)].words*sizeof(std::uint64_t);
            used+=cost;
            page.bytes+=cost;
            if (cost) { ++stored[page.pairs]; ++page.count; }
        }
    }
public:
    static constexpr std::size_t step=256u<<10,span=blocks*step,overlap=2*LiteralQuery::prefix-1;
    bool complete(std::size_t total,bool pairs=false) const { return total && stored[pairs]==1+(total-1)/step; }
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
        if (used+reserve<=allowance) return true;
        for (auto &pages:indexes) for (auto it=pages.begin();it!=pages.end();) {
            if (it->second.pending || (it->first>=first/span && it->first<=(last-1)/span)) { ++it; continue; }
            used-=it->second.bytes;
            stored[it->second.pairs]-=it->second.count;
            it=pages.erase(it);
        }
        return used+reserve<=allowance;
    }
    template<class Known>
    void observe(std::span<const std::uint8_t> bytes,std::size_t origin,std::size_t first,std::size_t end,
                 std::size_t total,Known known,ParallelSearch *workers,bool defer=false,bool pairs=false,
                 const CapturedLayout *capture=nullptr,std::size_t selected=0) {
        const auto length=capture ? selected : bytes.size();
        if (first>=end || end>length || origin>=total || length>total-origin) return;
        auto &pages=indexes[pairs];
        auto at=(origin+first)/step;
        if (at*step<origin) ++at;
        const auto visible=origin+length,finish=origin+end;
        const auto last=finish==total ? 1+(total-1)/step :
            std::min(finish,visible==total ? visible : visible-std::min(visible,overlap))/step;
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
                if (!known(at*step)) continue;
                ids[count++]=i;
                mask|=UINT64_C(1)<<i;
            }
            if (!count) continue;
            if (it==pages.end()) {
                it=pages.try_emplace(group).first;
                it->second.pairs=pairs;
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
                         bool pairs,bool defer=true) {
        observe(bytes,origin,first,end,layout.total,[](auto){return true;},nullptr,defer,pairs,&layout,length);
    }
    template<class Include>
    void select(const LiteralQuery &key,std::size_t first,std::size_t last,Include include) const {
        const auto &pages=indexes[key.byte_pairs()];
        if (!key.active() || pages.empty()) return include(first,last);
        auto start=first;
        for (auto it=pages.lower_bound(first/span);it!=pages.end() && it->first*span<last;++it) {
            auto pos=std::max(first,it->first*span);
            auto i=pos%span/step;
            for (;i<blocks && pos<last;++i) {
                const auto end=pos+std::min(last-pos,step-pos%step);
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
