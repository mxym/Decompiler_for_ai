#pragma once
#include "native_value_bits.hpp"

namespace dfa::native::fixed_width {

// A positive count is an exhaustive set, a negative one is a list of
// exclusions. Zero drops the refinement, not the independent interval.
// Empty domains are represented by Facts::bottom(), never a zero count.
template<class T,unsigned Capacity=16>
struct SmallConstSet {
    static_assert(Capacity>0 && Capacity<=16);
    std::array<T,Capacity> items{};
    int count=0;
    bool operator==(const SmallConstSet &) const = default;
    unsigned size() const { return static_cast<unsigned>(count<0 ? -count : count); }
    bool allows(T x) const {
        if (!count) return true;
        return std::binary_search(items.begin(),items.begin()+size(),x)==(count>0);
    }
    // Intersect a hull with the retained alternatives without walking
    // the entire interval. A negative set lists only excluded endpoints.
    bool trim(T &first,T &last) const {
        if (first>last) return false;
        if (count>0) {
            const auto begin=std::lower_bound(items.begin(),items.begin()+size(),first);
            const auto stop=std::upper_bound(begin,items.begin()+size(),last);
            if (begin==stop) return false;
            first=*begin;
            last=stop[-1];
        } else if (count<0) {
            while (!allows(first)) {
                if (first==last) return false;
                ++first;
            }
            while (!allows(last)) {
                if (first==last) return false;
                --last;
            }
        }
        return true;
    }
    bool insert(T x,bool exclude=false) {
        if (count && (count<0)!=exclude) return false;
        const auto end=items.begin()+size();
        auto at=std::lower_bound(items.begin(),end,x);
        if (at!=end && *at==x) return true;
        if (end==items.end()) return false;
        std::move_backward(at,end,end+1);
        *at=x;
        count+=exclude ? -1 : 1;
        return true;
    }
    SmallConstSet join(const SmallConstSet &other) const {
        if (count>0 && other.count>0) {
            auto both=*this;
            for (unsigned i=0;i<other.size();++i) if (!both.insert(other.items[i])) return {};
            return both;
        }
        SmallConstSet common;
        const auto &excluded=count<0 ? *this : other;
        if (excluded.count<0) for (unsigned i=0;i<excluded.size();++i) {
            const auto x=excluded.items[i];
            if (!allows(x) && !other.allows(x)) common.insert(x,true);
        }
        return common;
    }
    // A many-to-one map (a byte projection, for example) may reintroduce
    // an excluded value from a different input.
    SmallConstSet project(const auto &map,bool bijective=false) const {
        if (count<0 && !bijective) return {};
        SmallConstSet out;
        for (unsigned i=0;i<size();++i) out.insert(map(items[i]),count<0);
        return out;
    }
};

// Keep hot forward states in their compact Facts form. A demanded
// register can additionally retain sparse values across joins, even
// when they cannot be expressed by a bit mask and a single interval.
struct KnownFacts : Facts {
    using Set=SmallConstSet<U64>;
    Set alternatives;
    // Preserve both halves of a signed interval without making a
    // 32-bit comparison imply a write to the high half of the GPR.
    struct Projection {
        unsigned width=0,shift=0;
        Facts positive,negative;
        bool operator==(const Projection &) const = default;
    } lane;
    KnownFacts(Facts bits={}) : Facts(bits) {}
    bool operator==(const KnownFacts &) const = default;
    static KnownFacts bottom() { return Facts::bottom(); }
    static KnownFacts top() { return {}; }
    static KnownFacts exact(U64 n) { return Facts::exact(n); }
    static KnownFacts bits(U64 k,U64 v) { return Facts::bits(k,v); }

    bool is_top() const { return !alternatives.count && !lane.width && Facts::is_top(); }
    bool empty() const { return is_bottom() || is_top(); }
    unsigned stride_shift() const { return std::countr_one(known); }
    Set domain() const {
        if (is_bottom()) return {};
        if (full()) return {{value},1};
        if (alternatives.count) return alternatives;
        // Enumerate only small projections. On a sparse 64-bit interval
        // the known-bit successor skips holes without scanning the hull.
        if (((hi-lo)>>stride_shift())>=16 && std::popcount(~known)>4) return {};
        Set out;
        for (auto i=lo;;) {
            if (!out.insert(i)) return {};
            if (i==hi) break;
            i=next(i+1,known,value);
            if (i>hi || (i&known)!=value) break;
        }
        return out;
    }
    static KnownFacts finite(const Set &set) {
        if (set.count<=0) return bottom();
        auto hull=Facts::exact(set.items[0]);
        for (unsigned i=1;i<set.size();++i) hull=hull.join(Facts::exact(set.items[i]));
        KnownFacts out(hull);
        if (set.count>1) out.alternatives=set;
        return out;
    }
    KnownFacts join(const KnownFacts &b) const {
        if (is_bottom()) return b;
        if (b.is_bottom()) return *this;
        KnownFacts out(Facts::join(b));
        if (!out.full() && !is_top() && !b.is_top()) {
            out.alternatives=domain().join(b.domain());
            if (lane.width && lane.width==b.lane.width && lane.shift==b.lane.shift)
                out.lane={lane.width,lane.shift,lane.positive.join(b.lane.positive),lane.negative.join(b.lane.negative)};
        }
        return out;
    }
    KnownFacts slice(unsigned width,unsigned shift=0) const {
        if (width==64 && !shift) return *this;
        if (alternatives.count)
            return finite(alternatives.project([&](U64 x){ return (x>>shift)&low(width); }));
        if (width!=lane.width || shift!=lane.shift) return Facts::slice(width,shift);
        KnownFacts out=KnownFacts(lane.positive).join(KnownFacts(lane.negative));
        if (!out.full() && !out.is_bottom()) out.lane={width,0,lane.positive,lane.negative};
        return out;
    }
    KnownFacts extend(unsigned width,bool sign,unsigned shift=0) const {
        if (!sign) return slice(width,shift);
        if (alternatives.count)
            return finite(alternatives.project([&](U64 x){ return Facts::exact(x).extend(width,true,shift).value; }));
        if (width!=lane.width || shift!=lane.shift) return Facts::extend(width,true,shift);
        return KnownFacts(lane.positive.extend(width,true)).join(KnownFacts(lane.negative.extend(width,true)));
    }
    KnownFacts refine(const Bound &guard) const {
        if (alternatives.count) {
            Set out;
            for (unsigned i=0;i<alternatives.size();++i) {
                const auto n=alternatives.items[i];
                if (!guard.apply(Facts::exact(n)).is_bottom()) out.insert(n);
            }
            return finite(out);
        }
        if (is_bottom() || full()) return guard.apply(*this);
        const auto width=guard.width,shift=guard.shift;
        const auto mask=low(width);
        Projection prior=lane;
        if (width!=prior.width || shift!=prior.shift) {
            const auto sign=U64{1}<<(width-1);
            const auto part=Facts::slice(width,shift);
            prior={width,shift,part.range(0,sign-1),part.range(sign,mask)};
        }
        auto local=guard;
        local.shift=0;
        Projection refined{width,shift,local.apply(prior.positive),local.apply(prior.negative)};
        if (refined==prior) return *this;
        const auto part=refined.positive.join(refined.negative);
        if (part.is_bottom()) return bottom();
        auto physical=constrain((part.known&mask)<<shift,part.value<<shift);
        if (!shift) physical=physical.restrict_low(width,part.lo,part.hi);
        KnownFacts out(physical);
        if (!out.full() && !out.is_bottom()) out.lane=refined;
        return out;
    }
    KnownFacts insert(unsigned width,unsigned shift,const KnownFacts &part) const {
        auto combined=Facts::insert(width,shift,part);
        if (combined.full() || combined.is_bottom()) return combined;
        const auto mask=low(width)<<shift;
        if (!(~known&~mask)) {
            const auto pieces=part.domain();
            if (pieces.count) return finite(pieces.project([&](U64 n){return (value&~mask)|((n<<shift)&mask);}));
        }
        if (part.full() && alternatives.count)
            return finite(alternatives.project([&](U64 n){return (n&~mask)|((part.value<<shift)&mask);}));
        return combined;
    }
    static KnownFacts arithmetic(ZydisMnemonic op,unsigned width,const KnownFacts &x,const KnownFacts &y) {
        if (x.is_bottom() || y.is_bottom()) return bottom();
        if (!x.full() || !y.full()) {
            const auto a=x.domain(),b=y.domain();
            if (a.count && b.count && a.size()*b.size()<=16) {
                Set out;
                for (unsigned i=0;i<a.size();++i) for (unsigned j=0;j<b.size();++j) {
                    const auto n=fold(op,width,a.items[i],b.items[j]);
                    if (!n) return top();
                    out.insert(*n);
                }
                return finite(out);
            }
        }
        // Rounding a guarded nonnegative count down to a multiple of
        // a power of two is monotone. Preserve both its signed lane and
        // the rounded lower bound. Clearing an unknown sign bit does not
        // establish that the input was a positive count.
        if (op==ZYDIS_MNEMONIC_AND && y.full() && width>=8 && x.lane.width==width &&
            !x.lane.shift && x.lane.negative.is_bottom() && !x.lane.positive.is_bottom()) {
            const auto positive=low(width-1),mask=y.value&positive;
            if (mask && (mask|(mask-1))==positive) {
                const auto &part=x.lane.positive;
                const auto aligned=Facts::arithmetic(op,width,part,y).range(part.lo&mask,part.hi&mask);
                KnownFacts out(aligned);
                if (!out.full() && !out.is_bottom()) out.lane={width,0,aligned,Facts::bottom()};
                return out;
            }
        }
        return Facts::arithmetic(op,width,x,y);
    }
};
} // namespace dfa::native::fixed_width
