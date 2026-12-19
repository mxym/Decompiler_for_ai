#pragma once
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

    LiteralQuery()=default;
    explicit LiteralQuery(std::string_view word) {
        const auto n=std::min(word.size(),prefix);
        if (n<4 || !std::all_of(word.begin(),word.end(),[](unsigned char c){return LiteralBits::printable(c);}))
            return;
        const auto *p=reinterpret_cast<const std::uint8_t *>(word.data());
        for (std::size_t i=0;i+4<=n;++i) hashes[count++]=LiteralBits::narrow(p+i);
    }
};

// Extra bits are private to the open mapping. A saved byte mask, a
// partial range, or an evicted page never implies these bits exist.
class LiteralIndex {
    struct Block {
        std::unique_ptr<std::uint64_t[]> data;
        unsigned words=0;
        void build(std::span<const std::uint8_t> bytes) noexcept {
            LiteralBits scratch;
            std::size_t pos=0;
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (has_search_avx2()) pos=avx2_literal_bits(bytes.data(),bytes.size(),scratch);
#endif
            scratch.scalar(bytes.subspan(pos));
            // Fold rather than truncate. All the bits of every gram
            // survive, at a resolution chosen from this block's density.
            unsigned used=0;
            for (auto v:scratch.bits) used+=std::popcount(v);
            const unsigned n=used<2500 ? 128 : used<14600 ? 256 : 1024;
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
            for (std::size_t i=0;i<key.count;++i) {
                const auto h=key.hashes[i];
                if (!(data[(h>>6)&(words-1)]&(UINT64_C(1)<<(h&63)))) return false;
                if (!(data[(h>>22)&(words-1)]&(UINT64_C(1)<<((h>>16)&63)))) return false;
            }
            return true;
        }
    };
    static constexpr std::size_t blocks=64;
    struct Page {
        std::array<Block,blocks> items;
        std::size_t bytes=sizeof(Page);
        unsigned count=0;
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
        void build(unsigned i) const noexcept {
            const auto offset=(base+i)*step;
            page->items[i].build(data.subspan(offset-origin,std::min(step+overlap,total-offset)));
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
    std::map<std::size_t,Page> pages;
    std::unique_ptr<Background> background;
    std::size_t used=0,stored=0,outstanding=0;
    std::size_t allowance=0;
    static constexpr std::size_t reserve=sizeof(Page)+sizeof(LiteralBits)*blocks;
    void publish(Page &page,std::uint64_t mask) {
        for (;mask;mask&=mask-1) {
            const auto cost=page.items[std::countr_zero(mask)].words*sizeof(std::uint64_t);
            used+=cost;
            page.bytes+=cost;
            if (cost) { ++stored; ++page.count; }
        }
    }
public:
    static constexpr std::size_t step=256u<<10,span=blocks*step,overlap=2*LiteralQuery::prefix-1;
    bool complete(std::size_t total) const { return total && stored==1+(total-1)/step; }
    std::size_t bytes() const { return used; }
    // Publish completed masks between requests. A query already in
    // progress sees a fixed set of candidates, including on search-next.
    void collect() {
        if (!outstanding) return;
        for (auto &[base,page]:pages) {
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
        for (auto it=pages.begin();it!=pages.end();) {
            if (it->second.pending || (it->first>=first/span && it->first<=(last-1)/span)) { ++it; continue; }
            used-=it->second.bytes;
            stored-=it->second.count;
            it=pages.erase(it);
        }
        return used+reserve<=allowance;
    }
    template<class Known>
    void observe(std::span<const std::uint8_t> bytes,std::size_t origin,std::size_t first,std::size_t end,
                 std::size_t total,Known known,ParallelSearch *workers,bool defer=false) {
        if (first>=end || end>bytes.size() || origin>=total || bytes.size()>total-origin) return;
        auto at=(origin+first)/step;
        if (at*step<origin) ++at;
        const auto visible=origin+bytes.size(),finish=origin+end;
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
                used+=sizeof(Page);
            }
            auto &page=it->second;
            const Job job{&page,bytes,origin,base,total,mask};
            if (defer) {
                if (!background) background=std::make_unique<Background>();
                if (background->submit(job)) {
                    page.pending|=mask;
                    outstanding+=count;
                    used+=count*sizeof(LiteralBits);
                    continue;
                }
            }
            auto capture=[&](std::size_t j) noexcept {job.build(ids[j]);};
            if (workers && count>1) workers->each_index(count,capture);
            else for (std::size_t i=0;i<count;++i) capture(i);
            publish(page,mask);
        }
    }
    template<class Include>
    void select(const LiteralQuery &key,std::size_t first,std::size_t last,Include include) const {
        if (!key.count || pages.empty()) return include(first,last);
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
