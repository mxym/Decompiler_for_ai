#pragma once
#include <bit>
#include <cstdint>
#include <optional>

namespace dfa::native {
// The sign correction turns floor(x*m/S) into trunc(x/d) only when
// 0 < x*(d*m-S)/(d*S) < 1/d for positive magnitudes. A positive
// reciprocal can reach equality at INT_MIN: 1-ceil(|x|*m/S) still
// gives the right result there. A negative reciprocal cannot.
constexpr std::optional<std::uint32_t> signed_high_divisor(std::uint64_t m,unsigned shift,bool negative) {
    if (!m || m>UINT32_MAX || shift<32 || shift>=64) return {};
    const auto scale=UINT64_C(1)<<shift;
    const auto d=(scale+m-1)/m;
    if (d<2 || d>INT32_MAX) return {};
    const auto error=d*m-scale;
    const auto limit=scale>>31;
    if (!error || error>limit || (negative && error==limit)) return {};
    return static_cast<std::uint32_t>(d);
}

// u = x >> pre, h = high64(u * m). The only admitted numerators are
// h and h + ((u-h) >> 1), with full-width unsigned operands throughout.
constexpr std::optional<std::uint64_t> high_divisor(std::uint64_t m,unsigned shift,
                                                    unsigned pre=0,bool average=false) {
    if (!m || shift>=64 || pre>=64 || (!average && m<=(UINT64_C(1)<<shift))) return {};
    // B=2^64. Averaging gives floor(u*(B+m)/(2*B)) without overflow.
    // Maintain d=ceil(B*2^i/M), e=d*M-B*2^i, 0<=e<M, M=average*B+m.
    // The residual e is kept as hi*B+lo, including one extra bit.
    const unsigned top=average, k=shift+top;
    std::uint64_t d=average ? 1 : UINT64_MAX/m+1;
    std::uint64_t lo=average ? m : m-1-UINT64_MAX%m;
    unsigned hi=0;
    for (unsigned i=0;i<k;++i) {
        hi=2*hi+unsigned(lo>>63);
        lo<<=1;
        const bool subtract=hi>top || (hi==top && lo>=m);
        if (subtract) {
            hi-=top+(lo<m);
            lo-=m;
        }
        if (d-subtract>UINT64_MAX-d) return {};
        d+=d-subtract;
    }
    if (d<2 || d>(UINT64_MAX>>pre)) return {};
    // u < B/2^pre. If e <= 2^(pre+k), then u*e < B*2^k and the
    // excess over u/d is strictly less than 1/d, too small to carry.
    const unsigned bits=pre+k;
    if (bits<64 ? hi || lo>(UINT64_C(1)<<bits) : bits==64 && hi && lo) return {};
    return d<<pre;
}

// Keep a small symbolic value for each register after an unsigned MUL.
// Only a proved quotient or the exact remainder x - q*d can be published.
struct Reciprocal {
    using U64=std::uint64_t;
    U64 multiplier;
    unsigned pre;
    struct Term {
        enum Kind { Unknown,Input,High,Gap,Half,Average,Multiple,Remainder } kind=Unknown;
        unsigned shift=0;
        U64 divisor=0,factor=1;
        explicit operator bool() const {return kind!=Unknown;}
    };
    Term resolve(Term value) const {
        if (value.kind!=Term::High && value.kind!=Term::Average) return value;
        const auto divisor=high_divisor(multiplier,value.shift,pre,value.kind==Term::Average);
        if (!divisor) return {};
        return {Term::Multiple,0,*divisor};
    }
    Term right(Term a,unsigned n) const {
        if (!n) return a;
        if (a.kind==Term::Gap && n==1) return {Term::Half};
        if ((a.kind==Term::High || a.kind==Term::Average) && a.shift+n<64) {
            a.shift+=n;
            return a;
        }
        return {};
    }
    Term scale(Term a,U64 n) const {
        if (n==1) return a;
        a=resolve(a);
        if (a.kind!=Term::Multiple) return {};
        a.factor*=n;
        return a;
    }
    Term mask(Term a,U64 bits) const {
        // Truncating low bits is a shift pair only for a contiguous mask.
        if (!bits) return {};
        const unsigned n=std::countr_zero(bits);
        if (bits!=(UINT64_MAX<<n)) return {};
        return scale(right(a,n),UINT64_C(1)<<n);
    }
    Term combine(Term a,Term b,bool sub=false) const {
        const auto high=[](Term t){return t.kind==Term::High && !t.shift;};
        if (!pre && sub && a.kind==Term::Input && high(b)) return {Term::Gap};
        if (!sub && ((high(a) && b.kind==Term::Half) || (high(b) && a.kind==Term::Half)))
            return {Term::Average};
        a=resolve(a);
        b=resolve(b);
        if (!sub && b.kind==Term::Input && a.kind==Term::Multiple) return combine(b,a,false);
        if (b.kind!=Term::Multiple) return {};
        if (a.kind==Term::Input && b.factor==(sub ? b.divisor : U64(0)-b.divisor))
            return {Term::Remainder,0,b.divisor};
        if (a.kind!=Term::Multiple || a.divisor!=b.divisor) return {};
        a.factor+=sub ? U64(0)-b.factor : b.factor;
        return a;
    }
};
} // namespace dfa::native
