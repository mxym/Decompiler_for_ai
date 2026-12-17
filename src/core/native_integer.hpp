#pragma once
#include "native_decode.hpp"
#include <bit>

namespace dfa::native::fixed_width {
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

// A full architectural GPR definition from an immediate or a zeroing
// arithmetic identity. Both dword and qword writes define the high half.
constexpr std::optional<std::uint64_t> full_literal(const ZydisDecodedInstruction &ins,
                                                     const ZydisDecodedOperand *v) {
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
        ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (v[0].size!=32 && v[0].size!=64)) return {};
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return v[1].imm.value.u&low(v[0].size);
    if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
        v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==v[0].reg.value) return 0;
    return {};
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
