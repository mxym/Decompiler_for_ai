#pragma once

#include "native_integer.hpp"
#include <algorithm>

namespace dfa::native::fixed_width {

// Facts about a physical GPR, always in its original 64-bit coordinates.
// Only the bits selected by known have a value. [lo,hi] is an unsigned
// enclosure. Neither an empty intersection nor an unfinished walk supplies
// a literal. A use can still prove a narrower projection on its own.
struct Facts {
    using U64=std::uint64_t;
    U64 known=0,value=0,lo=0,hi=UINT64_MAX;

    static constexpr Facts exact(U64 v) { return {UINT64_MAX,v,v,v}; }
    static constexpr Facts bits(U64 k,U64 v) { return {k,k&v,k&v,v|~k}; }
    constexpr bool full() const { return known==UINT64_MAX; }
    constexpr bool empty() const { return !known && !lo && hi==UINT64_MAX; }

    // Smallest integer >= x matching (n & k) == v. At the highest
    // disagreement, a forced one wins immediately. A forced zero needs
    // a carry into the nearest higher free zero. No bit-by-bit loop.
    static constexpr U64 next(U64 x,U64 k,U64 v) {
        const auto diff=(x^v)&k;
        if (!diff) return x;
        auto bit=std::bit_floor(diff);
        if (x&bit) {
            const auto free=~(k|x|(bit-1));
            if (!free) return UINT64_MAX;
            bit=free&(~free+1);
        }
        return (x&~(bit-1))|bit|v;
    }

    constexpr Facts range(U64 first,U64 last) const {
        first=std::max(first,lo);
        last=std::min(last,hi);
        if ((first^value)&known) first=next(first,known,value);
        if ((last^value)&known) last=~next(~last,known,known^value);
        if (first>last || ((first^value)&known) || ((last^value)&known)) return {};
        if (first==last) return exact(first);
        const auto prefix=~(2*std::bit_floor(first^last)-1);
        return {known|prefix,value|(first&prefix),first,last};
    }

    constexpr Facts constrain(U64 k,U64 v) const {
        if ((v^value)&known&k) return {};
        return bits(known|k,value|(v&k)).range(lo,hi);
    }

    constexpr Facts join(Facts b) const {
        if (empty() || b.empty()) return {};
        const auto common=known&b.known&~(value^b.value);
        return bits(common,value).range(std::min(lo,b.lo),std::max(hi,b.hi));
    }

    constexpr Facts slice(unsigned width,unsigned shift=0) const {
        if (width==64 && !shift) return *this;
        const auto mask=low(width);
        const auto out=bits((known>>shift)|~mask,(value>>shift)&mask);
        if (((lo^hi)>>shift)&~mask) return out;
        return out.range((lo>>shift)&mask,(hi>>shift)&mask);
    }

    // Adding a bound to a subregister never implies an upper-half write.
    // Preserve the interval as well if its upper part is already fixed.
    constexpr Facts restrict_low(unsigned width,U64 first,U64 last) const {
        const auto mask=low(width);
        if (!((lo^hi)&~mask))
            return range((lo&~mask)|first,(lo&~mask)|last);
        const auto part=slice(width).range(first,last);
        return constrain(part.known&mask,part.value);
    }

    constexpr Facts extend(unsigned width,bool sign,unsigned shift=0) const {
        const auto v=slice(width,shift);
        if (!sign || width==64) return v;
        const auto high=~low(width),top=U64{1}<<(width-1);
        if (!(v.known&top)) return bits(v.known&~high,v.value);
        return v.value&top ? Facts{v.known,v.value|high,v.lo|high,v.hi|high} : v;
    }

    // Match the low contiguous known bits of modular arithmetic. Higher
    // bits can depend on carries from the first unknown bit.
    static constexpr Facts arithmetic(ZydisMnemonic op,unsigned width,Facts x,Facts y) {
        const auto mask=low(width);
        if (x.full() && y.full()) {
            if (const auto result=fold(op,width,x.value,y.value)) return exact(*result);
            return {};
        }
        x=x.slice(width);
        y=y.slice(width);
        const auto common=x.known&y.known;
        const auto a=x.value,b=y.value;
        switch (op) {
        case ZYDIS_MNEMONIC_AND:
            return bits(common|(x.known&~a)|(y.known&~b),a&b);
        case ZYDIS_MNEMONIC_OR:
            return bits(common|a|b,a|b);
        case ZYDIS_MNEMONIC_XOR:
            return bits(common,a^b);
        case ZYDIS_MNEMONIC_ADD:
        case ZYDIS_MNEMONIC_SUB:
        case ZYDIS_MNEMONIC_IMUL: {
            auto k=(common&~(common+1))|~mask;
            if (op==ZYDIS_MNEMONIC_IMUL) {
                const auto zeros=std::countr_zero(a|~x.known)+std::countr_zero(b|~y.known);
                if (zeros) k|=low(std::min(64,zeros));
                auto result=bits(k,(a*b)&mask);
                if (!x.hi || !y.hi) return exact(0);
                if (x.hi<=mask/y.hi) result=result.range(x.lo*y.lo,x.hi*y.hi);
                return result;
            }
            if (op==ZYDIS_MNEMONIC_ADD) {
                const auto result=bits(k,(a+b)&mask);
                return x.hi<=mask-y.hi ? result.range(x.lo+y.lo,x.hi+y.hi) : result;
            }
            const auto result=bits(k,(a-b)&mask);
            return x.lo>=y.hi ? result.range(x.lo-y.hi,x.hi-y.lo) : result;
        }
        case ZYDIS_MNEMONIC_SHL:
        case ZYDIS_MNEMONIC_SHR:
        case ZYDIS_MNEMONIC_SAR: {
            const auto count=width-1;
            if ((y.known&count)!=count) return bits(~mask,0);
            const auto n=static_cast<unsigned>(b&count);
            if (!n) return x;
            if (op==ZYDIS_MNEMONIC_SHR)
                return bits((x.known>>n)|~low(width-n),a>>n).range(x.lo>>n,x.hi>>n);
            if (op==ZYDIS_MNEMONIC_SAR)
                return bits(*fold(op,width,x.known,n)|~mask,*fold(op,width,a,n));
            const auto result=bits((x.known<<n)|low(n)|~mask,(a<<n)&mask);
            return x.hi<=mask>>n ? result.range(x.lo<<n,x.hi<<n) : result;
        }
        default:return {};
        }
    }
};
} // namespace dfa::native::fixed_width
