#pragma once
#include "native_xref_flow.hpp"
#include <algorithm>
#include <bit>
#include <type_traits>

namespace dfa::native::xref {
// Exact states and masked arrivals share stable storage. Reset the
// reached set between projections, retaining only its allocation.
template<class Point,unsigned Max,unsigned Inline,unsigned Heads,unsigned block=128>
class ProofQueue {
    static_assert(std::is_trivially_destructible_v<Point> && Inline<=Max && Max<=UINT16_MAX);
    static_assert(std::has_single_bit(Heads));
    union Slot { Point value; Slot() {} };
    std::array<Slot,Inline> first;
    std::array<std::unique_ptr<Slot[]>,(Max-Inline+block-1)/block> extra;
    std::array<std::uint16_t,Heads> small;
    using Dense=std::array<std::uint16_t,4096>;
    std::unique_ptr<Dense> large;
    std::span<std::uint16_t> heads{small};
    const unsigned limit;
    Slot &slot(unsigned n) {
        if constexpr (Max>Inline) if (n>=Inline) {
            n-=Inline;
            return extra[n/block][n%block];
        }
        return first[n];
    }
public:
    unsigned size=0,cursor=0;
    explicit ProofQueue(unsigned capacity=Max,bool many=false):limit(std::min(capacity,Max)) {
        if (many) {
            large=std::make_unique<Dense>();
            heads=*large;
        } else small.fill(0);
    }
    void reset() { std::ranges::fill(heads,0); size=cursor=0; }
    const Point &operator[](unsigned i) { return slot(i).value; }
    const Point *next() {return cursor<size ? &slot(cursor++).value : nullptr;}
    // The optional per-IP cap is independent of hash collisions.
    // Only a newly admitted point invokes build, in first-visit order.
    template<unsigned PerIP=UINT32_MAX,class Match,class Build>
    bool admit(std::uint32_t ip,unsigned hash,Match match,Build build) {
        auto &head=heads[hash&(heads.size()-1)];
        unsigned rank=0;
        for (auto n=head;n;) {
            const auto &p=slot(n-1).value;
            n=p.link;
            if (p.ip!=ip) continue;
            if (match(p)) return true;
            ++rank;
        }
        if (size==limit || rank>=PerIP) return false;
        if constexpr (Max>Inline) if (size>=Inline) {
            auto &page=extra[(size-Inline)/block];
            if (!page) page=std::make_unique_for_overwrite<Slot[]>(block);
        }
        std::construct_at(&slot(size).value,build(head,rank));
        head=static_cast<std::uint16_t>(++size);
        return true;
    }
    template<class Match,class Build>
    bool offer(std::uint32_t ip,std::uint32_t flags,unsigned hash,Match match,Build build) {
        return admit(ip,hash,[&](const Point &p) {
            if (!match(p,flags)) return false;
            flags&=~p.flags;
            return !flags;
        },[&](auto head,unsigned){return build(flags,head);});
    }
};

enum class TransferStep { Advance, Done, Reject };
struct TransferSite { std::uint32_t ip,begin,end; };

// First visits outrank repeated loop contexts. Within a priority we
// consume the last alternative first. Most walks have only one rank.
template<class Job,unsigned Levels=1>
class TransferFrontier {
    static_assert(Levels && Levels<=64);
    std::array<std::vector<Job>,Levels> pending;
    std::uint64_t ready=0;
public:
    Job active{};
    Job &schedule(const Job &job,unsigned rank=0) {
        if constexpr (Levels>1) ready|=UINT64_C(1)<<rank;
        return pending[rank].emplace_back(job);
    }
    bool empty() const { return Levels==1 ? pending[0].empty() : !ready; }
    void clear() {
        if constexpr (Levels==1) pending[0].clear();
        else for (;ready;ready&=ready-1) pending[std::countr_zero(ready)].clear();
    }
    bool resume() {
        if (empty()) return false;
        auto &next=pending[Levels==1 ? 0 : std::countr_zero(ready)];
        active=std::move(next.back());
        next.pop_back();
        if constexpr (Levels>1) if (next.empty()) ready&=ready-1;
        return true;
    }
    template<class Apply>
    bool drive(Apply advance) {
        bool first=true;
        for (;;) {
            const auto step=advance(first);
            if (step==TransferStep::Reject) return false;
            first=step==TransferStep::Done;
            if (first && !resume()) return true;
        }
    }

    // Locate charges the active job before any decode. The domain
    // decides whether a failed read also rules out pending witnesses.
    template<unsigned Budget=0,class Locate,class Apply>
    bool run(const Image &image,TransferDecode *decoded,Locate locate,Apply apply) {
        unsigned left=Budget;
        return drive([&](bool) {
            if constexpr (Budget) if (!left--) return TransferStep::Reject;
            const auto site=locate(active);
            if (!site) return TransferStep::Reject;
            const auto [ip,begin,end]=*site;
            TransferDecode::Data scratch;
            const TransferDecode::Data *at=nullptr;
            if (ip>=begin && ip<end) {
                at=decoded ? decoded->read(ip,image.at(ip,true),scratch) :
                             TransferDecode::once(image.at(ip,true),scratch);
                if (at && (!at->ins.length || at->ins.length>end-ip)) at=nullptr;
            }
            return apply(ip,at);
        });
    }
};
} // namespace dfa::native::xref
