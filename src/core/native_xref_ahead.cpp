#include "native_xref_ahead.hpp"
#include "native_pdata.hpp"
#include "native_xref_linear.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_indirect.hpp"
#include <cstring>
#include <list>
#include <mutex>
#include <unordered_map>

namespace dfa::native::xref {
bool SwitchPlan::take(Key trail,std::size_t known,std::span<const Word> ips,
                      std::optional<SwitchTable> &answer,Key &ticket) {
    // Matching the table count alone is insufficient. A nonzero trail
    // certifies that every earlier insertion was supplied by this plan.
    if (ips.empty() || !id || (known && trail!=id)) return false;
    const auto row=std::ranges::lower_bound(paths,ips.back(),{},&SwitchPath::jump);
    if (row==paths.end() || known!=row->version || !row->matches(ips,row->version)) return false;
    row->count=0;
    const auto table=tables.find(ips.back());
    if (table!=tables.end()) {
        answer.emplace(std::move(table->second));
        ticket=id;
    } else {
        answer.reset();
        ticket=0;
    }
    return true;
}

struct SwitchAhead::State {
    using Word=std::uint32_t;
    using Key=std::uint64_t;
    const Image &image;
    RuntimeTable directory;
    std::shared_ptr<SwitchFacts::Memo> memo;
    std::mutex lock;
    std::list<SwitchPlan> plans;
    std::unordered_map<Key,decltype(plans)::iterator> index;
    std::size_t used=0;
    Key serial=0;
    std::array<std::atomic_size_t,3> next{};
    std::atomic_bool done{false};
    std::vector<std::future<void>> jobs;
    static constexpr std::size_t capacity=16u<<20;
    static constexpr unsigned small_extent=32u<<10;
    explicit State(const Image &im):image(im),directory(im) {}
    ~State() {
        done=true;
        for (auto &job:jobs) if (job.valid()) job.wait();
    }

    // A complete read_switch pays the original proof cost, even on a
    // memo hit. Eviction or rejection runs the ordinary proof in place.
    void publish(SwitchPlan &plan) {
        if (plan.paths.empty() || plan.storage()>capacity || done.load(std::memory_order_relaxed)) return;
        plan.seal();
        plan.reserved=plan.storage();
        std::lock_guard guard(lock);
        if (index.contains(plan.owner)) return;
        while (used>capacity-plan.reserved) {
            const auto &drop=plans.back();
            index.erase(drop.owner);
            used-=drop.reserved;
            plans.pop_back();
        }
        plan.id=++serial;
        auto where=plans.emplace(plans.begin(),std::move(plan));
        try {
            index.emplace(where->owner,where);
        } catch (...) {
            plans.erase(where);
            throw;
        }
        used+=where->reserved;
    }
    struct Worker {
        std::vector<std::uint8_t> visited;
        std::vector<Word> pending,path;
        SwitchFacts small;
        void predict(State &queue,Word first,Word last,std::span<const std::uint8_t> bytes) {
            // Follow the local fall-through, direct edges and predicted
            // arms only. Cross-function discovery stays on the main thread.
            const auto &image=queue.image;
            SwitchPlan p;
            p.owner=(Key{first}<<32)|last;
            SwitchFacts large;
            auto &facts=bytes.size()>small_extent ? large : small;
            facts.memo=queue.memo;
            visited.assign(last-first,0);
            pending.clear();
            auto add=[&](std::int64_t ip) {
                if (ip>=first && ip<last && !visited[ip-first] && (pending.empty() || pending.back()!=ip))
                    pending.push_back(static_cast<Word>(ip));
            };
            add(first);
            const auto &decoder=intel_decoder().decoder;
            auto branch=[&](Word ip,unsigned n,std::int64_t disp,Kind kind) {
                if (kind==Jump || kind==Conditional) add(std::int64_t(ip)+n+disp);
            };
            auto ignore=[](Word,Word,Kind){};
            while (!pending.empty()) {
                if (queue.done.load(std::memory_order_relaxed) || Request::stopped()) return;
                Word ip=pending.back();
                pending.pop_back();
                path.clear();
                while (ip<last && !visited[ip-first]) {
                    visited[ip-first]=1;
                    path.push_back(ip);
                    const auto code=bytes.subspan(ip-first);
                    if (code.size()>=15) {
                        const TraceOpcode opcode(code.data());
                        if (const auto len=opcode.linear_length()) {
                            ip+=len;
                            continue;
                        }
                        auto step=opcode.transfer();
                        if (!step.length) step=common_step(code.first<15>());
                        if (!step.length) step=extra_step(code.first<15>());
                        if (step.length) {
                            branch(ip,step.length,step.displacement,step.kind);
                            if (step.kind==Return || step.kind==Trap || step.kind==Jump) break;
                            ip+=step.length;
                            continue;
                        }
                    }
                    const auto ins=decode_step(image,decoder,code,ip,branch,ignore);
                    if (!ins.length || ins.length>last-ip) break;
                    if (ins.unresolved==IndirectJump && !ins.slot && path.size()>=3) {
                        if (queue.done.load(std::memory_order_relaxed) || Request::stopped()) return;
                        const auto ips=std::span(path).last(std::min(path.size(),SwitchSequence{}.size()));
                        const auto n=p.tables.size();
                        if (!n) facts.clear_walk();
                        // Only immutable image queries may share a result. Local table
                        // counts are not generations of the foreground owner graph.
                        facts.version=0;
                        p.paths.emplace_back().record(ips,static_cast<Word>(n));
                        auto table=read_switch(image,ips,first,last,SwitchView::Destinations,n ? &p.tables : nullptr,&facts);
                        if (table) {
                            p.table_bytes+=table_cost(*table);
                            // A single oversized prediction must not displace
                            // the whole lookahead. The main walk has no such limit.
                            if (p.table_bytes>(1u<<20)) return;
                            facts.adding(*table);
                            for (auto dest:table->targets) add(dest);
                            p.tables.emplace(ip,std::move(*table));
                        }
                    }
                    if (ins.terminal) break;
                    ip+=ins.length;
                }
            }
            queue.publish(p);
        }
    };
    static bool possible(std::span<const std::uint8_t> code) {
        while (code.size()>1) {
            const auto *where=static_cast<const std::uint8_t *>(std::memchr(code.data(),0xff,code.size()-1));
            if (!where) break;
            if ((where[1]&0x38)==0x20 && where[1]!=0x25) return true;
            code=code.subspan(where-code.data()+1);
        }
        return false;
    }
    void run(std::stop_token stop,unsigned id,unsigned n) {
        // Limit simultaneous large data-flow workspaces. Directory rows
        // are cheap to scan, the code for each row is read by one band.
        constexpr unsigned edges[]{512,small_extent,80u<<10,(192u<<10)+1};
        constexpr unsigned batch=16;
        const unsigned groups=std::min(3u,n-1);
        const auto band=id<groups ? groups-1-id : 0;
        const auto bottom=edges[band],top=edges[band+1==groups ? 3 : band+1];
        DecoderScope decode;
        Request context(stop);
        Worker worker;
        for (;;) {
            const auto base=next[band].fetch_add(batch,std::memory_order_relaxed);
            if (base>=directory.count()) break;
            for (std::size_t i=base;i<std::min(directory.count(),base+batch);++i) {
                if (done.load(std::memory_order_relaxed) || stop.stop_requested()) return;
                const auto *row=directory.row(i);
                const auto first=load_word<Word>(row),last=load_word<Word>(row+4);
                if (!first || first>=last || last>image.pe.image_size ||
                    last-first<bottom || last-first>=top) continue;
                // A repeated or overlapping runtime row cannot provide
                // an independent owner. Leave it to the ordinary scan.
                if (i && load_word<Word>(directory.row(i-1)+4)>first) continue;
                auto bytes=image.at(first,true);
                if (bytes.size()<last-first || !possible(bytes.first(last-first))) continue;
                const auto owner=image.function_range(first);
                if (owner && owner->first==first && owner->second==last)
                    worker.predict(*this,first,last,bytes.first(last-first));
            }
        }
    }
};

SwitchAhead::SwitchAhead()=default;
SwitchAhead::~SwitchAhead()=default;

void SwitchAhead::start(const Image &image,SwitchFacts &facts) {
    if (closed || state || image.symbols || image.dump || image.windows ||
        image.pe.exception.size<4096u*12 || (image.coff && image.coff->has_go_section)) return;
    const auto n=std::min(6u,std::thread::hardware_concurrency()/3u);
    if (n<2) return;
    const auto stop=Request::token();
    try {
        state=std::make_unique<State>(image);
        facts.prepare_memo();
        state->memo=facts.memo;
        state->jobs.reserve(n);
        for (unsigned i=0;i<n;++i) {
            state->jobs.push_back(std::async(std::launch::async,[pool=state.get(),stop,i,n] {
                try { pool->run(stop,i,n); }
                catch (const Cancelled &) {}
                catch (const std::bad_alloc &) {}
            }));
        }
    } catch (const std::bad_alloc &) { state.reset(); }
      catch (const std::system_error &) { state.reset(); }
}

void SwitchAhead::finish() {
    closed=true;
    auto pool=std::move(state);
    if (!pool) return;
    pool->done=true;
    for (auto &job:pool->jobs) job.get();
}

bool SwitchAhead::take(std::uint64_t owner,std::uint64_t trail,std::size_t known,
                       std::span<const std::uint32_t> ips,std::optional<SwitchTable> &out,std::uint64_t &ticket) {
    if (!state || ips.size()<3 || (known && !trail)) return false;
    std::lock_guard guard(state->lock);
    const auto found=state->index.find(owner);
    if (found==state->index.end() || !found->second->take(trail,known,ips,out,ticket)) return false;
    // A moved table remains charged to the reservation until eviction.
    state->plans.splice(state->plans.begin(),state->plans,found->second);
    return true;
}
} // namespace dfa::native::xref
