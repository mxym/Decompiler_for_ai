#pragma once
#include "native_decode.hpp"
#include <array>
#include <bit>
#include <cstdint>

namespace dfa::native::xref::conditions {
// Each bit represents one of the 32 assignments to CF, PF, ZF, SF, OF.
constexpr std::array<std::uint32_t,5> flag_sets{0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000};
constexpr auto cf=flag_sets[0], pf=flag_sets[1], zf=flag_sets[2], sf=flag_sets[3], of=flag_sets[4];
constexpr std::array<std::uint32_t,8> true_sets{of,cf,zf,cf|zf,sf,pf,sf^of,zf|(sf^of)};
constexpr std::uint32_t condition_set(unsigned cc) {
    const auto yes=true_sets[(cc&15)/2];
    return cc&1 ? ~yes : yes;
}
constexpr std::array<ZyanU32,5> flag_names{ZYDIS_CPUFLAG_CF,ZYDIS_CPUFLAG_PF,ZYDIS_CPUFLAG_ZF,ZYDIS_CPUFLAG_SF,ZYDIS_CPUFLAG_OF};
constexpr std::uint32_t flip(std::uint32_t states,unsigned flag) {
    const unsigned shift=1u<<flag;
    return ((states&flag_sets[flag])>>shift) | ((states&~flag_sets[flag])<<shift);
}
constexpr std::uint32_t forget(std::uint32_t states,ZyanU32 changed) {
    for (unsigned i=0;i<flag_names.size();++i)
        if (changed&flag_names[i]) states|=flip(states,i);
    return states;
}
constexpr std::uint32_t matching(ZyanU32 known,ZyanU32 bits) {
    std::uint32_t possible=UINT32_MAX;
    for (unsigned i=0;i<flag_names.size();++i)
        if (known&flag_names[i]) possible &= bits&flag_names[i] ? flag_sets[i] : ~flag_sets[i];
    return possible;
}
constexpr ZyanU32 result_flags(std::uint64_t value,std::uint64_t sign) {
    return (value==0 ? ZYDIS_CPUFLAG_ZF : 0) | (value&sign ? ZYDIS_CPUFLAG_SF : 0) |
           (std::popcount(static_cast<std::uint8_t>(value))%2==0 ? ZYDIS_CPUFLAG_PF : 0);
}
// Preserve correlations between flags from a single comparison. The operands
// are the bit patterns at the comparison width, including immediate extension.
constexpr std::uint32_t known_flags(unsigned width,std::uint64_t left,std::uint64_t right,bool bitwise) {
    const auto sign=std::uint64_t{1}<<(width-1);
    const auto value=(bitwise ? left&right : left-right)&(UINT64_MAX>>(64-width));
    const bool c=!bitwise && left<right,z=!value,s=(value&sign)!=0;
    const bool o=!bitwise && ((left^right)&(left^value)&sign)!=0;
    const bool p=(std::popcount(static_cast<std::uint8_t>(value))%2)==0;
    return std::uint32_t{1}<<(unsigned(c) | (p<<1) | (z<<2) | (s<<3) | (o<<4));
}
// Constraints that hold for every value of the unknown operand. The
// caller must establish operand equality using physical register IDs.
inline std::uint32_t binary_states(std::uint32_t possible,ZydisMnemonic m,unsigned width,
                                  const ZydisDecodedOperand &b,bool same) {
    if (width!=8 && width!=16 && width!=32 && width!=64) return possible;
    const auto mask=UINT64_MAX>>(64-width),sign=std::uint64_t{1}<<(width-1);
    const bool sub=m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB;
    const bool bit_and=m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_TEST;
    if (same && (sub || m==ZYDIS_MNEMONIC_XOR)) return known_flags(width,0,0,false);
    // SBB r,r is either 0 or -1, depending solely on carry-in.
    if (same && m==ZYDIS_MNEMONIC_SBB) return possible&~of&pf&~(cf^sf)&(cf^zf);
    if (bit_and || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)
        possible&=~(of|cf|(zf&(sf|~pf)));
    if (b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return possible;
    const auto value=b.imm.value.u&mask;
    if (sub || m==ZYDIS_MNEMONIC_ADD) {
        if (!value) possible&=~(cf|of);
        if (!sub && value==sign) possible&=sf^of;
        if (sub) {
            // The minimum and maximum in each ordering exclude one outcome.
            if (value==mask) possible&=cf|zf;
            if (value==sign) possible&=~(sf^of);
            if (value==sign-1) possible&=zf|(sf^of);
        }
    } else if (bit_and) {
        if (!value) return known_flags(width,0,0,true);
        if (!(value&sign)) possible&=~sf;
        if (!(value&255)) possible&=pf;
    } else if (m==ZYDIS_MNEMONIC_OR) {
        if (value) possible&=~zf;
        if (value&sign) possible&=sf;
        if ((value&255)==255) possible&=pf;
    }
    return possible;
}
inline bool flag_branch(const ZydisDecodedInstruction &ins) {
    return ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative &&
        ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
         (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
}
}
