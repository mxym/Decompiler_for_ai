#pragma once
#include "native_switch.hpp"
#include "native_decode.hpp"
#include "native_xref_request.hpp"
#include <algorithm>
#include <atomic>
#include <future>
#include <map>
#include <thread>

namespace dfa::native::xref {
inline std::size_t table_cost(const SwitchTable &t) {
    return sizeof(SwitchTable)+8*sizeof(void *)+t.selector.capacity()+
        (t.targets.capacity()+t.other_local.capacity()+t.case_pages.capacity())*sizeof(std::uint32_t)+
        t.aliases.capacity()*sizeof(SwitchTable::Destination);
}

// The end PC plus instruction lengths identifies every PC in a suffix
// without relying on a hash to establish equality.
struct SwitchPath {
    std::uint32_t jump=0,version=0;
    std::uint8_t count=0;
    std::array<std::uint8_t,std::tuple_size_v<SwitchSequence>-1> lengths{};
    bool matches(std::span<const std::uint32_t> ips,std::uint32_t graph) const {
        if (!count || count!=ips.size() || jump!=ips.back() || version!=graph) return false;
        for (std::size_t i=1;i<ips.size();++i)
            if (ips[i]-ips[i-1]!=lengths[i-1]) return false;
        return true;
    }
    void record(std::span<const std::uint32_t> ips,std::uint32_t graph) {
        jump=ips.back();
        version=graph;
        count=static_cast<std::uint8_t>(ips.size());
        for (std::size_t i=1;i<ips.size();++i)
            lengths[i-1]=static_cast<std::uint8_t>(ips[i]-ips[i-1]);
    }
};

// A deferred retry may need another whole-function bound walk. Collect
// independent, read-only probes against one frozen graph. Only the ordered
// foreground pass may add a table, verify a label or enqueue a target.
class SwitchBatch {
public:
    using Tables=std::map<std::uint32_t,SwitchTable>;
    struct Probe {
        SwitchSequence sequence;
        std::uint32_t first,last,version,count;
        bool has_owner,ready=false;
        std::optional<SwitchTable> table;
        std::span<const std::uint32_t> addresses() const { return std::span(sequence).last(count); }
        bool matches(std::uint32_t start,std::uint32_t end,std::uint32_t revision,
                     const Tables *known,std::span<const std::uint32_t> ips) const {
            // Rebuilding a graph after eviction always assigns a fresh
            // revision. Never consult a pointer to a prior owner's map.
            return ready && start==first && end==last && revision==version && bool(known)==has_owner &&
                   std::ranges::equal(addresses(),ips);
        }
    };
    static constexpr std::size_t width=2048;
private:
    struct Job {
        Probe *probe;
        const Tables *known;
    };
    std::vector<Probe> probes;
    std::vector<Job> jobs;
    std::size_t total=0;

    // A worker may need both ordinary and extended data-flow workspaces.
    // Keep large walks on the calling thread with its existing capacity.
    static constexpr std::size_t worker_extent=48u<<10;
    static constexpr std::size_t answer_budget=4u<<20;

public:
    void reset(std::size_t count) {
        probes.clear();
        probes.resize(count);
        jobs.clear();
        jobs.reserve(count);
        total=0;
    }
    Probe *get(std::size_t i) { return i<probes.size() ? &probes[i] : nullptr; }
    void add(std::size_t i,std::uint32_t start,std::uint32_t end,std::uint32_t revision,
             const Tables *known,std::span<const std::uint32_t> ips) {
        auto &p=probes[i];
        p.first=start;
        p.last=end;
        p.version=revision;
        p.has_owner=known!=nullptr;
        p.count=static_cast<std::uint32_t>(ips.size());
        std::ranges::copy(ips,p.sequence.end()-p.count);
        jobs.push_back({&p,known});
        total+=end-start;
    }

    bool evaluate(const Image &image,SwitchFacts &foreground,unsigned count) {
        if (jobs.size()<64 || total<(2u<<20) || count<2) return false;
        // Nearby branches of a very large function were paying for
        // the same decoder state on several workers. Group only probes
        // sharing one immutable owner and graph revision. Result slots
        // still belong to the original, ordered commit pass.
        std::sort(jobs.begin(),jobs.end(),[](const Job &x,const Job &y) {
            const auto &a=*x.probe,&b=*y.probe;
            if (a.last-a.first!=b.last-b.first) return a.last-a.first>b.last-b.first;
            return a.first!=b.first ? a.first<b.first : x.probe<y.probe;
        });
        struct Group {std::size_t first,end;};
        std::vector<Group> groups;
        std::size_t serial=0;
        for (std::size_t i=0;i<jobs.size();) {
            const auto &a=*jobs[i].probe;
            auto end=i+1;
            while (end<jobs.size() && jobs[end].probe->first==a.first && jobs[end].probe->last==a.last &&
                   jobs[end].known==jobs[i].known && jobs[end].probe->version==a.version) ++end;
            groups.push_back({i,end});
            if (a.last-a.first>worker_extent) ++serial;
            i=end;
        }
        count=std::min(count,1u+static_cast<unsigned>(groups.size()-serial));
        // Bound answer storage regardless of the worker that finishes first.
        const auto allowance=answer_budget/jobs.size();
        foreground.prepare_memo();
        std::atomic_size_t next{serial};
        const auto stop=Request::token();
        auto work=[&](bool lead) {
            DecoderScope decode;
            Request context(stop);
            SwitchFacts local;
            local.memo=foreground.memo;
            auto &facts=lead ? foreground : local;
            auto large=lead ? std::size_t{} : serial;
            while (!stop.stop_requested()) {
                const auto k=large<serial ? large++ : next.fetch_add(1,std::memory_order_relaxed);
                if (k>=groups.size()) return;
                auto [first,end]=groups[k];
                facts.clear_walk();
                for (auto j=first;j<end;++j) {
                    if (stop.stop_requested()) return;
                    auto &p=*jobs[j].probe;
                    facts.version=p.version;
                    auto table=read_switch(image,p.addresses(),p.first,p.last,SwitchView::Destinations,jobs[j].known,&facts);
                    if (table) {
                        if (table_cost(*table)>allowance) continue;
                        p.table=std::move(table);
                    }
                    p.ready=true;
                }
            }
        };
        std::vector<std::future<void>> workers;
        workers.reserve(count-1);
        for (unsigned i=1;i<count;++i) {
            try { workers.push_back(std::async(std::launch::async,work,false)); }
            catch (const std::system_error &) { break; }
        }
        work(true);
        for (auto &thread:workers) thread.get();
        jobs.clear();
        foreground.clear_walk();
        Request::check();
        return true;
    }
    void release() {
        probes.clear();
        jobs.clear();
    }
};
} // namespace dfa::native::xref
