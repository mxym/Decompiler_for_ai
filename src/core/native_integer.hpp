#pragma once
#include "native_decode.hpp"
#include <bit>

namespace dfa::native::fixed_width {
struct BitUpdate {
    ZydisMnemonic operation;
    std::uint64_t mask;
};

// An immediate register bit offset is reduced to the destination width.
// The corresponding memory operation and flag result are separate effects.
constexpr std::optional<BitUpdate> bit_update(ZydisMnemonic op,unsigned width,std::uint64_t index) {
    if (width!=32 && width!=64) return {};
    const auto bit=std::uint64_t{1}<<(index&(width-1u));
    if (op==ZYDIS_MNEMONIC_BTS) return BitUpdate{ZYDIS_MNEMONIC_OR,bit};
    if (op==ZYDIS_MNEMONIC_BTR) return BitUpdate{ZYDIS_MNEMONIC_AND,(UINT64_MAX>>(64-width))&~bit};
    return {};
}

// Scalar widths are 1..64. The decoder supplies sign-extended immediates.
// Truncate both inputs *before* a right shift and truncate the result of
// each instruction before feeding the next one.
constexpr std::uint64_t low(unsigned width) {
    return UINT64_MAX>>(64-width);
}

constexpr std::optional<std::uint64_t> fold(ZydisMnemonic m,unsigned width,
                                            std::uint64_t x,std::uint64_t y) {
    const auto mask=low(width);
    const auto a=x&mask,b=y&mask;
    const auto shift=b&(width==64 ? 63 : 31);
    switch (m) {
    case ZYDIS_MNEMONIC_ADD: return (a+b)&mask;
    case ZYDIS_MNEMONIC_SUB: return (a-b)&mask;
    case ZYDIS_MNEMONIC_IMUL: return (a*b)&mask;
    case ZYDIS_MNEMONIC_AND: return a&b;
    case ZYDIS_MNEMONIC_OR: return a|b;
    case ZYDIS_MNEMONIC_XOR: return a^b;
    case ZYDIS_MNEMONIC_SHL: return (a<<shift)&mask;
    case ZYDIS_MNEMONIC_SHR: return a>>shift;
    case ZYDIS_MNEMONIC_SAR: {
        const auto extended=(a&(std::uint64_t{1}<<(width-1))) ? a|~mask : a;
        return std::uint64_t(std::bit_cast<std::int64_t>(extended)>>shift)&mask;
    }
    default: return {};
    }
}

// An AND after a logical shift may only clear bits already known zero.
// In the opposite order, all bits reaching the output must pass the AND.
// SAR replicates the sign bit so only the latter direction applies.
constexpr bool redundant_mask(ZydisMnemonic shift,unsigned width,std::uint64_t count,
                              std::uint64_t mask,bool before) {
    if (count>=width) return false;
    const auto all=low(width);
    const bool left=shift==ZYDIS_MNEMONIC_SHL;
    if (!left && shift!=ZYDIS_MNEMONIC_SHR && !(before && shift==ZYDIS_MNEMONIC_SAR)) return false;
    const auto required=left==before ? all>>count : (all<<count)&all;
    return !(required&~mask);
}
} // namespace dfa::native::fixed_width
