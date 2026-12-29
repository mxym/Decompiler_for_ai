#pragma once
#include <bit>
#include <cstdint>
#include <initializer_list>
#include <optional>

namespace dfa::native {
struct ConstantDivisor {
    std::uint64_t magnitude;
    bool negative;
};
// With a proved zero/sign high word, these are the only remaining
// divide errors: a zero divisor or INT_MIN divided by negative one.
constexpr std::optional<ConstantDivisor> safe_divisor(unsigned bits,std::uint64_t value,bool sign) {
    if ((bits!=32 && bits!=64) || !value) return {};
    const auto mask=UINT64_MAX>>(64-bits);
    if (value>mask || (sign && value==mask)) return {};
    const bool negative=sign && value>(mask>>1);
    return ConstantDivisor{negative ? mask-value+1 : value,negative};
}

struct RemainderClass {
    std::uint64_t divisor,residue;
    bool signed_input,negative=false;
};

// Invert rotr(x*m + bias, r) <= t as a *set* of inputs. For odd m
// multiplication is a permutation modulo B=2^width. Since t<<r fits,
// the inverse image is exactly t+1 equally spaced words, starting at
// -bias/m with step 2^r/m (all arithmetic modulo B). Require the first
// AND last member of a complete residue class in the input domain.
constexpr std::optional<RemainderClass> remainder_class(unsigned width,std::uint64_t m,
        std::uint64_t bias,unsigned r,std::uint64_t t) {
    using U64=std::uint64_t;
    if ((width!=32 && width!=64) || r>=width || !(m&1) || !t) return {};
    const U64 mask=UINT64_MAX>>(64-width),half=U64{1}<<(width-1);
    if (t>(mask>>r)) return {};
    // Newton lifting doubles the number of correct low bits per step.
    U64 inv=1;
    for (unsigned n=1;n<width;n*=2) inv*=2-m*inv;
    const auto step=(inv<<r)&mask;
    const auto base=((0-bias)*inv)&mask;
    for (const bool descending:{false,true}) {
        const auto d=descending ? (0-step)&mask : step;
        const auto first=descending ? (base+t*step)&mask : base;
        if (d<2) continue;
        if (first<d && t==(mask-first)/d)
            return RemainderClass{d,first,false};
        if (d>=half) continue;
        // Signed remainder has the dividend's sign. Only zero spans
        // both halves. Work with magnitudes, including |INT_MIN|.
        const auto below=half/d;
        if (first==((0-below*d)&mask) && t==below+(half-1)/d)
            return RemainderClass{d,0,true};
        if (first && first<d && t==(half-1-first)/d)
            return RemainderClass{d,first,true};
        if (first>=half) {
            const auto a=(0-first)&mask;
            if (a>half-d && a%d && t==a/d)
                return RemainderClass{d,a%d,true,true};
        }
    }
    return {};
}

// floor(x*m / 2^shift), with a full 32-by-32 product. For a corrected
// high word, h + ((x-h)>>1) = floor(x*(2^32+m) / 2^33).
// Write d*m = scale + excess, 0 <= excess < m. The last input just
// before a quotient change is n*d-1. Its product must be < n*scale,
// i.e. n*excess < m. Earlier boundaries have smaller n. The trailing
// partial interval ends at most at (n+1)*d-2, which is safe since
// (n+1)*excess < 2*m. This also admits large divisors where a bound
// based solely on maximum*excess would discard an exact quotient.
constexpr std::optional<std::uint32_t> unsigned_divisor(std::uint64_t m,unsigned shift,
        std::uint64_t maximum=UINT32_MAX,bool average=false) {
    if (!m || m>UINT32_MAX || maximum>UINT32_MAX || shift>63 || (average && shift>31)) return {};
    if (average) {
        m+=UINT64_C(1)<<32;
        shift+=33;
    }
    // scale_minus_one also handles an effective shift of exactly 64.
    const auto scale_minus_one=shift==64 ? UINT64_MAX : (UINT64_C(1)<<shift)-1;
    const auto d=scale_minus_one/m+1;
    if (d<2 || d>maximum) return {};
    const auto excess=m-1-scale_minus_one%m;
    // At most 2^31 boundaries and less than 2^33 excess per boundary.
    if (((maximum+1)/d)*excess>=m) return {};
    return static_cast<std::uint32_t>(d);
}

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

// Let m be the raw immediate multiplier. For an unsigned corrected
// high word the effective numerator is (2^64 + m), and the scale doubles.
// Keep the ceiling and its residual together. This avoids native 128-bit
// division, including on MSVC, and shares the exact proof with signed MUL.
struct ScaledReciprocal {
    std::uint64_t d,lo;
    unsigned hi;
};
constexpr std::optional<ScaledReciprocal> scaled_reciprocal64(std::uint64_t m,unsigned shift,bool average) {
    if (!m || shift>=64 || (!average && m<=(UINT64_C(1)<<shift))) return {};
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
    return ScaledReciprocal{d,lo,hi};
}

// u = x >> pre, h = high64(u * m). The only admitted numerators are
// h and h + ((u-h) >> 1), with full-width unsigned operands throughout.
constexpr std::optional<std::uint64_t> high_divisor(std::uint64_t m,unsigned shift,
                                                    unsigned pre=0,bool average=false) {
    const auto qd=scaled_reciprocal64(m,shift,average);
    if (!qd || pre>=64) return {};
    const auto [d,lo,hi]=*qd;
    const unsigned k=shift+unsigned(average);
    if (d<2 || d>(UINT64_MAX>>pre)) return {};
    // u < B/2^pre. If e <= 2^(pre+k), then u*e < B*2^k and the
    // excess over u/d is strictly less than 1/d, too small to carry.
    const unsigned bits=pre+k;
    if (bits<64 ? hi || lo>(UINT64_C(1)<<bits) : bits==64 && hi && lo) {
        // Use the exact boundary criterion above only when the cheap
        // bound fails. Form floor((maximum+1)/d) without wrapping.
        const auto maximum=UINT64_MAX>>pre;
        const auto n=maximum/d+unsigned(maximum%d==d-1);
        if (hi) {
            // M and the excess are both 65-bit, with excess < M.
            if (!average || n>1) return {};
        } else if (!average) {
            if (n>(m-1)/lo) return {};
        } else {
            // n*lo <= (2^64-1)+m. Divide both summands separately
            // and carry at most one from the two remainders.
            const auto q=UINT64_MAX/lo;
            if (n>q && n-q>m/lo+unsigned(m%lo>=lo-UINT64_MAX%lo)) return {};
        }
    }
    return d<<pre;
}

// Sign correction truncates toward zero. As in signed_high_divisor,
// the only admissible equality is at the negative endpoint of a positive
// reciprocal. An exact product (zero error) would overcorrect multiples.
constexpr std::optional<std::uint64_t> signed_reciprocal64(std::uint64_t m,unsigned shift,bool negative) {
    const auto q=scaled_reciprocal64(m,shift,false);
    if (!q || q->d<2 || q->d>INT64_MAX || !q->lo || q->hi) return {};
    if (shift<63 && q->lo>(UINT64_C(2)<<shift)-unsigned(negative)) return {};
    return q->d;
}

// Classify values in registers after the implicit EDX:EAX or RDX:RAX
// product. No arithmetic on the unobserved low half is incorporated.
// Factors on proved quotients are in the ring of the destination width.
struct Reciprocal {
    using U64=std::uint64_t;
    U64 multiplier;
    unsigned pre, width;
    bool sign;
    U64 mask_bits() const { return width==32 ? UINT32_MAX : UINT64_MAX; }
    bool negative_m() const { return (multiplier>>(width-1))!=0; }

    struct Term {
        enum Kind { Unknown,Input,High,Gap,Half,Average,SignBit,SignMask,Multiple,Remainder } kind=Unknown;
        unsigned shift=0;
        U64 divisor=0,factor=1;
        bool negative=false;
        explicit operator bool() const {return kind!=Unknown;}
    };
    Term high() const {return {Term::High,0,0,1,sign && negative_m()};}
    Term resolve(Term value) const {
        if (value.kind!=Term::High && value.kind!=Term::Average) return value;
        if (sign) return {}; // a signed high word still needs truncation
        const bool average=value.kind==Term::Average;
        if (width==32) {
            const auto divisor=unsigned_divisor(multiplier,value.shift+(average ? 0u : 32u),
                                                UINT32_MAX>>pre,average);
            if (!divisor) return {};
            return {Term::Multiple,0,U64(*divisor)<<pre};
        }
        const auto divisor=high_divisor(multiplier,value.shift,pre,average);
        if (!divisor) return {};
        return {Term::Multiple,0,*divisor};
    }
    Term truncate(Term high,bool reverse) const {
        const auto m=high.negative ? (U64(0)-multiplier)&mask_bits() : multiplier;
        std::optional<U64> d;
        if (width==32) d=signed_high_divisor(m,32+high.shift,high.negative);
        else d=signed_reciprocal64(m,high.shift,high.negative);
        if (!d) return {};
        return {Term::Multiple,0,*d,reverse!=high.negative ? mask_bits() : U64(1)};
    }
    Term right(Term a,unsigned n,bool arithmetic=false) const {
        if (!n) return a;
        if (sign && n==width-1 && (a.kind==Term::High || a.kind==Term::Input))
            return {arithmetic ? Term::SignMask : Term::SignBit,0,0,1,a.negative};
        if (arithmetic!=sign) return {};
        if (a.kind==Term::Gap && n==1) return {Term::Half};
        if ((a.kind==Term::High || a.kind==Term::Average) && a.shift+n<width) {
            a.shift+=n;
            return a;
        }
        return {};
    }
    Term scale(Term a,U64 n) const {
        if (n==1) return a;
        a=resolve(a);
        if (a.kind!=Term::Multiple) return {};
        a.factor=a.factor*n & mask_bits();
        return a;
    }
    Term mask(Term a,U64 bits) const {
        // Truncating low bits is a shift pair only for a contiguous mask.
        bits&=mask_bits();
        if (!bits || sign) return {};
        const unsigned n=std::countr_zero(bits);
        if (bits!=((UINT64_MAX<<n)&mask_bits())) return {};
        return scale(right(a,n),UINT64_C(1)<<n);
    }
    Term combine(Term a,Term b,bool sub=false) const {
        const auto raw=[](Term t){return t.kind==Term::High && !t.shift;};
        if (sign && (a.kind==Term::High || b.kind==Term::High)) {
            // Adding x to high(x*m) is exact when m is negative. It
            // replaces m by m+B. Subtracting x from a positive high
            // word replaces m by m-B. Both results fit the signed word.
            const bool reverse=a.kind!=Term::High;
            if (reverse) { auto t=a; a=b; b=t; }
            if (b.kind==Term::Input && raw(a) && multiplier && a.negative==negative_m() &&
                (!reverse || !sub) && a.negative!=sub) {
                a.negative=!a.negative;
                return a;
            }
            // A sign bit taken before SAR is just as good as one taken
            // after it. The sign of the original input is usable only
            // for a positive effective multiplier.
            if (a.negative!=b.negative || b.kind!=(sub ? Term::SignMask : Term::SignBit)) return {};
            return truncate(a,sub && reverse);
        }
        if (!pre && sub && a.kind==Term::Input && raw(b)) return {Term::Gap};
        if (!sub && ((raw(a) && b.kind==Term::Half) || (raw(b) && a.kind==Term::Half)))
            return {Term::Average};
        a=resolve(a);
        b=resolve(b);
        if (!sub && b.kind==Term::Input && a.kind==Term::Multiple) return combine(b,a,false);
        if (b.kind!=Term::Multiple) return {};
        if (a.kind==Term::Input && b.factor==(sub ? b.divisor : (U64(0)-b.divisor)&mask_bits()))
            return {Term::Remainder,0,b.divisor};
        if (a.kind!=Term::Multiple || a.divisor!=b.divisor) return {};
        a.factor=(a.factor+(sub ? U64(0)-b.factor : b.factor))&mask_bits();
        return a;
    }
};
} // namespace dfa::native
