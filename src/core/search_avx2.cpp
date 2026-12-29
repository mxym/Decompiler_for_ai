#include "search_avx2.hpp"
#include "search_literal_bits.hpp"
#include <bit>

#if (defined(_MSC_VER) && defined(_M_X64) && !defined(_M_ARM64EC)) ||                                                  \
    (defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)))
#include <immintrin.h>

namespace dfa::search_detail {
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
static inline unsigned masked_candidates(const std::uint8_t *data,std::size_t &pos,std::size_t end,
                                         MaskedByte first,MaskedByte second) {
    const auto a = _mm256_set1_epi8(static_cast<char>(first.value));
    const auto b = _mm256_set1_epi8(static_cast<char>(second.value));
    const auto fold_a = _mm256_set1_epi8(static_cast<char>(first.varying));
    const auto fold_b = _mm256_set1_epi8(static_cast<char>(second.varying));
    for (; end - pos >= 32; pos += 32) {
        const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(data + pos + first.offset));
        const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(data + pos + second.offset));
        const auto xs = _mm256_cmpeq_epi8(_mm256_or_si256(x, fold_a), a);
        const auto ys = _mm256_cmpeq_epi8(_mm256_or_si256(y, fold_b), b);
        const auto mask = static_cast<unsigned>(_mm256_movemask_epi8(_mm256_and_si256(xs, ys)));
        if (mask)
            return mask;
    }
    return 0;
}
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
unsigned avx2_masked_candidates(const std::uint8_t *data,std::size_t &pos,std::size_t end,
                               MaskedByte first,MaskedByte second) {
    return masked_candidates(data,pos,end,first,second);
}
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
unsigned avx2_candidates(const std::uint8_t *data,std::size_t &pos,std::size_t end,std::size_t anchor,
                         std::uint8_t first,std::uint8_t second,bool ignore_case) {
    const auto fold=[ignore_case](unsigned c)->std::uint8_t { return ignore_case && c>='a' && c<='z' ? 32 : 0; };
    return masked_candidates(data,pos,end,{0,first,fold(first)},{anchor,second,fold(second)});
}
// Scan the narrow and UTF-16LE anchors in one memory pass. For ASCII first
// bytes both encodings share a comparison. Verify candidate lanes on the host.
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
unsigned
avx2_pair_candidates(const std::uint8_t *data, std::size_t &pos, std::size_t end, SearchAnchors a, SearchAnchors b,
                     bool fold) {
    const auto mask = [fold](unsigned c) -> char { return fold && c >= 'a' && c <= 'z' ? 32 : 0; };
    const auto a0 = _mm256_set1_epi8(a.first), a1 = _mm256_set1_epi8(a.second);
    const auto b0 = _mm256_set1_epi8(b.first), b1 = _mm256_set1_epi8(b.second);
    if (!fold && a.first == b.first) {
        auto compare = [&](const std::uint8_t *p)
#if !defined(_MSC_VER)
                           __attribute__((target("avx2"), always_inline))
#endif
        -> __m256i {
#if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
            __m256i first, narrow, wide;
            __asm__("vpcmpeqb %[p], %[a0], %[first]\n\t"
                    "vpcmpeqb %[pa], %[a1], %[narrow]\n\t"
                    "vpcmpeqb %[pb], %[b1], %[wide]\n\t"
                    "vpor %[narrow], %[wide], %[wide]\n\t"
                    "vpand %[first], %[wide], %[wide]"
                    : [first] "=&x"(first), [narrow] "=&x"(narrow), [wide] "=&x"(wide)
                    : [a0] "x"(a0), [a1] "x"(a1), [b1] "x"(b1), [p] "m"(*reinterpret_cast<const __m256i_u *>(p)),
                      [pa] "m"(*reinterpret_cast<const __m256i_u *>(p + a.offset)),
                      [pb] "m"(*reinterpret_cast<const __m256i_u *>(p + b.offset)));
            return wide;
#else
            const auto first = _mm256_cmpeq_epi8(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(p)), a0);
            const auto narrow =
                _mm256_cmpeq_epi8(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(p + a.offset)), a1);
            const auto wide =
                _mm256_cmpeq_epi8(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(p + b.offset)), b1);
            return _mm256_and_si256(first, _mm256_or_si256(narrow, wide));
#endif
        };
        // Skip 128 candidate starts with one vector-to-scalar branch. On a hit,
        // return the lowest 32-lane group first to preserve file-offset ordering.
        for (; end - pos >= 128; pos += 128) {
            const auto x = compare(data + pos), y = compare(data + pos + 32);
            const auto z = compare(data + pos + 64), w = compare(data + pos + 96);
            const auto any = _mm256_or_si256(_mm256_or_si256(x, y), _mm256_or_si256(z, w));
            if (_mm256_testz_si256(any, any))
                continue;
            if (auto m = _mm256_movemask_epi8(x))
                return static_cast<unsigned>(m);
            pos += 32;
            if (auto m = _mm256_movemask_epi8(y))
                return static_cast<unsigned>(m);
            pos += 32;
            if (auto m = _mm256_movemask_epi8(z))
                return static_cast<unsigned>(m);
            pos += 32;
            return static_cast<unsigned>(_mm256_movemask_epi8(w));
        }
        for (; end - pos >= 32; pos += 32)
            if (auto m = _mm256_movemask_epi8(compare(data + pos)))
                return static_cast<unsigned>(m);
        return 0;
    }
    const auto ma0 = _mm256_set1_epi8(mask(a.first)), ma1 = _mm256_set1_epi8(mask(a.second));
    const auto mb0 = _mm256_set1_epi8(mask(b.first)), mb1 = _mm256_set1_epi8(mask(b.second));
    for (; end - pos >= 32; pos += 32) {
        const auto *p = data + pos;
        const auto first = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p));
        const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p + a.offset));
        const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p + b.offset));
        const auto am = _mm256_cmpeq_epi8(_mm256_or_si256(first, ma0), a0);
        const auto bm = a.first == b.first ? am : _mm256_cmpeq_epi8(_mm256_or_si256(first, mb0), b0);
        const auto ax = _mm256_cmpeq_epi8(_mm256_or_si256(x, ma1), a1);
        const auto by = _mm256_cmpeq_epi8(_mm256_or_si256(y, mb1), b1);
        const auto bits = _mm256_or_si256(_mm256_and_si256(am, ax), _mm256_and_si256(bm, by));
        const auto lanes = static_cast<unsigned>(_mm256_movemask_epi8(bits));
        if (lanes)
            return lanes;
    }
    return 0;
}
#if !defined(_MSC_VER)
#define DFA_BLOCK_AVX2 __attribute__((target("avx2")))
#else
#define DFA_BLOCK_AVX2
#endif
// A bit denotes a group of byte pairs. A matching pair must have a bit
// in common across all four nibbles. False positives are checked by the caller.
struct GramMasks { __m256i al,ah,bl,bh; };
DFA_BLOCK_AVX2 static inline GramMasks load_masks(const GramFilter &f) {
    return {
        _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.a_low.data()))),
        _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.a_high.data()))),
        _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.b_low.data()))),
        _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.b_high.data())))};
}
DFA_BLOCK_AVX2 static inline __m256i gram_matches(const std::uint8_t *p,const GramMasks &m) {
    const auto nibble = _mm256_set1_epi8(15);
    const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p));
    const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(p + 1));
    const auto a = _mm256_and_si256(_mm256_shuffle_epi8(m.al, _mm256_and_si256(x, nibble)),
                                    _mm256_shuffle_epi8(m.ah, _mm256_and_si256(_mm256_srli_epi16(x, 4), nibble)));
    const auto b = _mm256_and_si256(_mm256_shuffle_epi8(m.bl, _mm256_and_si256(y, nibble)),
                                    _mm256_shuffle_epi8(m.bh, _mm256_and_si256(_mm256_srli_epi16(y, 4), nibble)));
    return _mm256_and_si256(a,b);
}
DFA_BLOCK_AVX2 unsigned avx2_gram_candidates(const std::uint8_t *tails,std::size_t &pos,std::size_t end,
                                              const GramFilter &f) {
    const auto masks=load_masks(f);
    for (; end - pos >= 32; pos += 32) {
        const auto empty = _mm256_cmpeq_epi8(gram_matches(tails+pos,masks), _mm256_setzero_si256());
        const unsigned candidates = ~static_cast<unsigned>(_mm256_movemask_epi8(empty));
        if (candidates)
            return candidates;
    }
    return 0;
}
DFA_BLOCK_AVX2 unsigned avx2_prefix_candidates(const std::uint8_t *bytes,std::size_t &pos,std::size_t end,
                                               const PrefixFilter &f) {
    const auto a=load_masks(f.first),b=load_masks(f.second);
    for (;end-pos>=32;pos+=32) {
        const auto hits=_mm256_and_si256(gram_matches(bytes+pos,a),gram_matches(bytes+pos+2,b));
        const auto empty=_mm256_cmpeq_epi8(hits,_mm256_setzero_si256());
        const unsigned candidates=~static_cast<unsigned>(_mm256_movemask_epi8(empty));
        if (candidates) return candidates;
    }
    return 0;
}
DFA_BLOCK_AVX2 static inline __m256i fold_vector(__m256i v) {
    const auto upper = _mm256_and_si256(_mm256_cmpgt_epi8(v,_mm256_set1_epi8('A'-1)),
                                        _mm256_cmpgt_epi8(_mm256_set1_epi8('Z'+1),v));
    return _mm256_or_si256(v,_mm256_and_si256(upper,_mm256_set1_epi8(32)));
}
DFA_BLOCK_AVX2 static inline __m256i missing_bits(__m256i key, __m256i lo, __m256i hi, __m256i bits) {
    const auto nibble=_mm256_set1_epi8(15);
    const auto low=_mm256_and_si256(key,nibble);
    const auto high=_mm256_and_si256(_mm256_srli_epi16(key,4),nibble);
#if (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
    __m256i allowed_low, allowed_high, wanted;
    __asm__("vpshufb %[low], %[lo], %[a]\n\t"
            "vpshufb %[low], %[hi], %[b]\n\t"
            "vpshufb %[high], %[bits], %[w]"
            : [a] "=&x"(allowed_low), [b] "=&x"(allowed_high), [w] "=x"(wanted)
            : [low] "x"(low), [high] "x"(high), [lo] "x"(lo), [hi] "x"(hi), [bits] "x"(bits));
#else
    const auto allowed_low = _mm256_shuffle_epi8(lo,low);
    const auto allowed_high = _mm256_shuffle_epi8(hi,low);
    const auto wanted = _mm256_shuffle_epi8(bits,high);
#endif
    return _mm256_andnot_si256(_mm256_blendv_epi8(allowed_low,allowed_high,key),wanted);
}

// Learn only the unseen lanes. A periodic record with a changing identifier
// does not need another scalar walk and a new 512-key table at each identifier.
DFA_BLOCK_AVX2 void avx2_complete_mask(const std::uint8_t *data,std::size_t pos,std::size_t size,
                                        std::array<std::uint64_t,8> &known,const std::array<std::uint64_t,8> &full) {
    alignas(16) std::uint8_t tables[4][16]{};
    auto add_table=[&](unsigned k,unsigned n) {
        tables[2*k+n/128][n%16]|=static_cast<std::uint8_t>(1u<<((n/16)%8));
    };
    for (unsigned word=0;word<known.size();++word) {
        for (auto value=known[word];value;value&=value-1)
            add_table(word/4,(word%4)*64+std::countr_zero(value));
    }
    const auto folded_byte=[](unsigned n){return n>='A' && n<='Z' ? n+32 : n;};
    auto mark=[&](std::size_t at) {
        const auto value=folded_byte(data[at]);
        const auto pair=(folded_byte(data[at-1])&0xf0)|(value>>4);
        known[value/64]|=UINT64_C(1)<<(value%64);
        known[4+pair/64]|=UINT64_C(1)<<(pair%64);
        add_table(0,value);
        add_table(1,pair);
    };
    const auto bits=_mm256_broadcastsi128_si256(_mm_setr_epi8(1,2,4,8,16,32,64,-128,1,2,4,8,16,32,64,-128));
    while (size-pos>=32) {
        const auto a=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[0])));
        const auto b=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[1])));
        const auto c=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[2])));
        const auto d=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[3])));
        while (size-pos>=32) {
            const auto x=fold_vector(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(data+pos)));
            const auto prev=fold_vector(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(data+pos-1)));
            const auto pair=_mm256_or_si256(_mm256_and_si256(prev,_mm256_set1_epi8(-16)),
                                            _mm256_and_si256(_mm256_srli_epi16(x,4),_mm256_set1_epi8(15)));
            const auto missing=_mm256_or_si256(missing_bits(x,a,b,bits),missing_bits(pair,c,d,bits));
            const auto start=pos;
            pos+=32;
            if (_mm256_testz_si256(missing,missing)) continue;
            auto lanes=~static_cast<unsigned>(_mm256_movemask_epi8(_mm256_cmpeq_epi8(missing,_mm256_setzero_si256())));
            while (lanes) { mark(start+std::countr_zero(lanes)); lanes&=lanes-1; }
            if (known==full) return;
            break;
        }
    }
    for (;pos<size;++pos) mark(pos);
}
// Two masks per vector find ASCII and unaligned UTF-16 payloads.
// The upper vector supplies lookahead for starts in the lower one.
template<unsigned N>
DFA_BLOCK_AVX2 static std::size_t printable_bits(const std::uint8_t *data,std::size_t size,LiteralBits &out) {
    std::uint64_t ascii=0,zero=0;
    std::size_t pos=0;
    for (;size-pos>=32;pos+=32) {
        const auto v=_mm256_loadu_si256(reinterpret_cast<const __m256i *>(data+pos));
        const auto printable=_mm256_cmpgt_epi8(_mm256_set1_epi8(-33),_mm256_add_epi8(v,_mm256_set1_epi8(96)));
        const auto nulls=_mm256_cmpeq_epi8(v,_mm256_setzero_si256());
        ascii=(ascii>>32)|(std::uint64_t(unsigned(_mm256_movemask_epi8(printable)))<<32);
        zero=(zero>>32)|(std::uint64_t(unsigned(_mm256_movemask_epi8(nulls)))<<32);
        if (!pos) continue;
        const auto *p=data+pos-32;
        const auto a=ascii&(ascii>>1);
        for (auto mask=unsigned(a&((N==3 ? ascii : a)>>2));mask;mask&=mask-1)
            out.mark(LiteralBits::narrow<N>(p+std::countr_zero(mask)));
        const auto pairs=ascii&(zero>>1);
        const auto b=pairs&(pairs>>2);
        const auto wide=b&((N==3 ? ascii : pairs)>>4)&(ascii>>(2*N-2));
        for (auto mask=unsigned(wide);mask;mask&=mask-1)
            out.mark(LiteralBits::wide<N>(p+std::countr_zero(mask)));
    }
    return pos ? pos-32 : 0;
}
DFA_BLOCK_AVX2 std::size_t avx2_literal_bits(const std::uint8_t *data,std::size_t size,LiteralBits &out,bool triples) {
    return triples ? printable_bits<3>(data,size,out) : printable_bits<4>(data,size,out);
}

// Dense text offers a possible gram on almost every byte. Set a byte
// per folded triple and pack after the pass. This avoids a bitwise
// read/modify/write chain on every repeated word. Extra binary triples
// only admit additional candidates to the exact scan.
DFA_BLOCK_AVX2 void avx2_compact_bits(std::span<const std::uint8_t> data,LiteralBits &out) {
    alignas(32) std::uint8_t seen[65536]{};
    std::size_t pos=0;
    for (;data.size()-pos>=11;pos+=8) {
        for (unsigned i=0;i<8;++i) {
            std::uint32_t letters;
            std::memcpy(&letters,data.data()+pos+i,4);
            seen[LiteralBits::compact_key(letters)]=128;
        }
    }
    for (;data.size()-pos>=3;++pos) seen[LiteralBits::compact_key(data.data()+pos)]=128;
    if (data.size()>=5 && std::memchr(data.data(),0,data.size())) {
        pos=0;
        for (;data.size()-pos>=36;pos+=32) {
            const auto *p=data.data()+pos;
            const auto first=_mm256_loadu_si256(reinterpret_cast<const __m256i *>(p+1));
            const auto second=_mm256_loadu_si256(reinterpret_cast<const __m256i *>(p+3));
            const auto zero=_mm256_cmpeq_epi8(_mm256_or_si256(first,second),_mm256_setzero_si256());
            for (auto b=unsigned(_mm256_movemask_epi8(zero));b;b&=b-1)
                seen[LiteralBits::compact_key<2>(p+std::countr_zero(b))]=128;
        }
        for (;data.size()-pos>=5;++pos) if (!data[pos+1] && !data[pos+3])
            seen[LiteralBits::compact_key<2>(data.data()+pos)]=128;
    }
    for (std::size_t i=0;i<out.bits.size();++i) {
        const auto *p=reinterpret_cast<const __m256i *>(seen+i*64);
        const auto low=unsigned(_mm256_movemask_epi8(_mm256_load_si256(p)));
        const auto high=unsigned(_mm256_movemask_epi8(_mm256_load_si256(p+1)));
        out.bits[i]=low|(std::uint64_t(high)<<32);
    }
}
#undef DFA_BLOCK_AVX2
} // namespace dfa::search_detail
#endif
