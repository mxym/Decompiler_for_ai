#include "search_avx2.hpp"

#if (defined(_MSC_VER) && defined(_M_X64) && !defined(_M_ARM64EC)) ||                                                  \
    (defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)))
#include <immintrin.h>

namespace dfa::search_detail {
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
unsigned avx2_candidates(const std::uint8_t *data, std::size_t &pos, std::size_t end, std::size_t anchor,
                         std::uint8_t first, std::uint8_t second, bool ignore_case) {
    const auto a = _mm256_set1_epi8(static_cast<char>(first));
    const auto b = _mm256_set1_epi8(static_cast<char>(second));
    const auto fold_a = _mm256_set1_epi8(ignore_case && first >= 'a' && first <= 'z' ? 32 : 0);
    const auto fold_b = _mm256_set1_epi8(ignore_case && second >= 'a' && second <= 'z' ? 32 : 0);
    for (; end - pos >= 32; pos += 32) {
        const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(data + pos));
        const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(data + pos + anchor));
        const auto xs = _mm256_cmpeq_epi8(_mm256_or_si256(x, fold_a), a);
        const auto ys = _mm256_cmpeq_epi8(_mm256_or_si256(y, fold_b), b);
        const auto mask = static_cast<unsigned>(_mm256_movemask_epi8(_mm256_and_si256(xs, ys)));
        if (mask)
            return mask;
    }
    return 0;
}
// A bit denotes a group of byte pairs. A matching pair must have a bit
// in common across all four nibbles. False positives are checked by the caller.
#if !defined(_MSC_VER)
__attribute__((target("avx2")))
#endif
unsigned avx2_gram_candidates(const std::uint8_t *tails, std::size_t &pos, std::size_t end, const GramFilter &f) {
    const auto al = _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.a_low.data())));
    const auto ah = _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.a_high.data())));
    const auto bl = _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.b_low.data())));
    const auto bh = _mm256_broadcastsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i *>(f.b_high.data())));
    const auto nibble = _mm256_set1_epi8(15);
    for (; end - pos >= 32; pos += 32) {
        const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(tails + pos));
        const auto y = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(tails + pos + 1));
        const auto a = _mm256_and_si256(_mm256_shuffle_epi8(al, _mm256_and_si256(x, nibble)),
                                        _mm256_shuffle_epi8(ah, _mm256_and_si256(_mm256_srli_epi16(x, 4), nibble)));
        const auto b = _mm256_and_si256(_mm256_shuffle_epi8(bl, _mm256_and_si256(y, nibble)),
                                        _mm256_shuffle_epi8(bh, _mm256_and_si256(_mm256_srli_epi16(y, 4), nibble)));
        const auto empty = _mm256_cmpeq_epi8(_mm256_and_si256(a, b), _mm256_setzero_si256());
        const unsigned candidates = ~static_cast<unsigned>(_mm256_movemask_epi8(empty));
        if (candidates)
            return candidates;
    }
    return 0;
}
#if !defined(_MSC_VER)
#define DFA_BLOCK_AVX2 __attribute__((target("avx2")))
#else
#define DFA_BLOCK_AVX2
#endif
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

// After a scalar prefix learns the block's alphabet and transitions, confirm
// 32 more of each with parallel table lookups. Stop at the first unknown lane
// group so the scalar builder can add the missing bits.
DFA_BLOCK_AVX2 std::size_t avx2_known_blocks(const std::uint8_t *data,std::size_t pos,std::size_t size,
                                              const std::array<std::uint64_t,8> &known) {
    alignas(16) std::uint8_t tables[4][16]{};
    for(unsigned k=0;k<2;++k) {
        for(unsigned n=0;n<256;++n)
            if(known[k*4+n/64] & (UINT64_C(1)<<(n%64)))
                tables[2*k+n/128][n%16] |= static_cast<std::uint8_t>(1u<<((n/16)%8));
    }
    const __m256i a=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[0])));
    const __m256i b=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[1])));
    const __m256i c=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[2])));
    const __m256i d=_mm256_broadcastsi128_si256(_mm_load_si128(reinterpret_cast<const __m128i *>(tables[3])));
    const auto bits=_mm256_broadcastsi128_si256(_mm_setr_epi8(1,2,4,8,16,32,64,-128,1,2,4,8,16,32,64,-128));
    for (;size-pos>=32;pos+=32) {
        const auto x=fold_vector(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(data+pos)));
        const auto prev=fold_vector(_mm256_loadu_si256(reinterpret_cast<const __m256i *>(data+pos-1)));
        const auto pair=_mm256_or_si256(_mm256_and_si256(prev,_mm256_set1_epi8(-16)),
                                        _mm256_and_si256(_mm256_srli_epi16(x,4),_mm256_set1_epi8(15)));
        const auto missing=_mm256_or_si256(missing_bits(x,a,b,bits),missing_bits(pair,c,d,bits));
        if(!_mm256_testz_si256(missing,missing)) break;
    }
    return pos;
}
#undef DFA_BLOCK_AVX2
} // namespace dfa::search_detail
#endif
