#pragma once
#include <array>
#include <cstddef>
#include <cstdint>

#if defined(_MSC_VER) && defined(_M_X64) && !defined(_M_ARM64EC)
#include <windows.h>
#define DFA_SEARCH_TARGET_AVX2 1
#elif defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#define DFA_SEARCH_TARGET_AVX2 1
#endif

namespace dfa::search_detail {
#if defined(DFA_SEARCH_TARGET_AVX2)
inline bool has_search_avx2() {
#ifdef _MSC_VER
    static const bool enabled = IsProcessorFeaturePresent(PF_AVX2_INSTRUCTIONS_AVAILABLE) != FALSE;
#else
    static const bool enabled = __builtin_cpu_supports("avx2");
#endif
    return enabled;
}
#endif

// pos advances by complete vectors with no candidates. A nonzero mask covers
// the 32 possible starts at pos. The caller verifies the original bytes.
unsigned avx2_candidates(const std::uint8_t *data, std::size_t &pos, std::size_t end, std::size_t anchor,
                         std::uint8_t first, std::uint8_t second, bool ignore_case);
struct MaskedByte {
    std::size_t offset=0;
    std::uint8_t value=0,varying=0;
    bool accepts(const std::uint8_t *p) const {return (p[offset]|varying)==value;}
};
unsigned avx2_masked_candidates(const std::uint8_t *data,std::size_t &pos,std::size_t end,
                               MaskedByte first,MaskedByte second);
struct SearchAnchors { std::size_t offset; std::uint8_t first, second; };
unsigned avx2_pair_candidates(const std::uint8_t *data,std::size_t &pos,std::size_t end,
                              SearchAnchors a,SearchAnchors b,bool fold);
struct GramFilter {
    std::array<std::uint8_t, 16> a_low{}, a_high{}, b_low{}, b_high{};
};
struct PrefixFilter { GramFilter first,second; };
void avx2_complete_mask(const std::uint8_t *data,std::size_t pos,std::size_t size,
                        std::array<std::uint64_t,8> &known,const std::array<std::uint64_t,8> &full);
unsigned avx2_gram_candidates(const std::uint8_t *tails, std::size_t &pos, std::size_t end, const GramFilter &filter);
unsigned avx2_prefix_candidates(const std::uint8_t *bytes, std::size_t &pos, std::size_t end, const PrefixFilter &filter);
} // namespace dfa::search_detail
