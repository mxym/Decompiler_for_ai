#include "miniz.h"
#include <array>
#include <cstdint>
#if (defined(_MSC_VER) && defined(_M_X64) && !defined(_M_ARM64EC)) ||                                                  \
    (defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)))
#define DFA_CRC_CLMUL 1
#include <immintrin.h>
#ifdef _MSC_VER
#include <intrin.h>
#endif
#endif

namespace {
constexpr auto crc_table = [] {
    std::array<std::array<std::uint32_t, 256>, 16> table{};
    for (unsigned n = 0; n < 256; ++n) {
        auto value = static_cast<std::uint32_t>(n);
        for (unsigned k = 0; k < 8; ++k)
            value = (value >> 1) ^ ((0u - (value & 1)) & 0xedb88320u);
        table[0][n] = value;
    }
    for (unsigned k = 1; k < table.size(); ++k)
        for (unsigned n = 0; n < 256; ++n) {
            const auto value = table[k - 1][n];
            table[k][n] = (value >> 8) ^ table[0][value & 255];
        }
    return table;
}();

#if defined(DFA_CRC_CLMUL)
bool has_clmul() {
#ifdef _MSC_VER
    int regs[4];
    __cpuid(regs, 1);
    return (regs[2] & 2) != 0;
#else
    return __builtin_cpu_supports("pclmul");
#endif
}

#ifndef _MSC_VER
__attribute__((target("pclmul")))
#endif
__m128i fold(__m128i crc, __m128i polynomial, __m128i next) {
    const auto low = _mm_clmulepi64_si128(crc, polynomial, 0x00);
    const auto high = _mm_clmulepi64_si128(crc, polynomial, 0x11);
    return _mm_xor_si128(next, _mm_xor_si128(low, high));
}

// Multipliers for the reflected IEEE polynomial, advancing by 64 or 16 bytes.
// Keep four independent lanes and use the same scalar finalizer for the tail.
#ifndef _MSC_VER
__attribute__((target("pclmul")))
#endif
std::uint32_t fold_blocks(std::uint32_t crc, const mz_uint8 *&p, size_t &size) {
    const auto by64 = _mm_set_epi64x(0x1c6e41596LL, 0x154442bd4LL);
    const auto by16 = _mm_set_epi64x(0xccaa009eLL, 0x1751997d0LL);
    __m128i lane[4];
    for (unsigned i = 0; i < 4; ++i)
        lane[i] = _mm_loadu_si128(reinterpret_cast<const __m128i *>(p + i * 16));
    lane[0] = _mm_xor_si128(lane[0], _mm_cvtsi32_si128(static_cast<int>(crc)));
    p += 64;
    size -= 64;
    while (size >= 64) {
        for (unsigned i = 0; i < 4; ++i)
            lane[i] = fold(lane[i], by64, _mm_loadu_si128(reinterpret_cast<const __m128i *>(p + i * 16)));
        p += 64;
        size -= 64;
    }
    auto last = lane[0];
    for (unsigned i = 1; i < 4; ++i)
        last = fold(last, by16, lane[i]);
    while (size >= 16) {
        last = fold(last, by16, _mm_loadu_si128(reinterpret_cast<const __m128i *>(p)));
        p += 16;
        size -= 16;
    }
    alignas(16) mz_uint8 tail[16];
    _mm_store_si128(reinterpret_cast<__m128i *>(tail), last);
    crc = 0;
    for (unsigned i = 0; i < 16; ++i)
        crc ^= crc_table[15 - i][tail[i]];
    return crc;
}
#endif
} // namespace

// ZIP uses IEEE CRC-32. Independent table lookups remove the per-byte
// dependency chain and support incremental calls from the inflate callback.
extern "C" mz_ulong mz_crc32(mz_ulong previous, const mz_uint8 *p, size_t size) {
    auto crc = ~static_cast<std::uint32_t>(previous);
#if defined(DFA_CRC_CLMUL)
    static const bool accelerated = has_clmul();
    if (accelerated && size >= 256) crc = fold_blocks(crc, p, size);
#endif
    while (size >= 16) {
        crc = crc_table[15][(crc ^ p[0]) & 255] ^ crc_table[14][((crc >> 8) ^ p[1]) & 255] ^
              crc_table[13][((crc >> 16) ^ p[2]) & 255] ^ crc_table[12][(crc >> 24) ^ p[3]] ^ crc_table[11][p[4]] ^
              crc_table[10][p[5]] ^ crc_table[9][p[6]] ^ crc_table[8][p[7]] ^ crc_table[7][p[8]] ^ crc_table[6][p[9]] ^
              crc_table[5][p[10]] ^ crc_table[4][p[11]] ^ crc_table[3][p[12]] ^ crc_table[2][p[13]] ^
              crc_table[1][p[14]] ^ crc_table[0][p[15]];
        p += 16;
        size -= 16;
    }
    while (size--)
        crc = (crc >> 8) ^ crc_table[0][(crc ^ *p++) & 255];
    return ~crc;
}
