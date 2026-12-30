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

// Jcc, CMOVcc and SETcc use the same low four opcode bits. Keep the
// decoder's mnemonic layout out of the analysis (SETcc is not contiguous).
struct FlagForm {
    ZydisMnemonic jump,move,set;
    const char *compact,*description;
};
inline constexpr unsigned invalid_cc=16;
inline constexpr FlagForm forms[]={
    {ZYDIS_MNEMONIC_JO,   ZYDIS_MNEMONIC_CMOVO,   ZYDIS_MNEMONIC_SETO,   "OF",               "OF = 1"},
    {ZYDIS_MNEMONIC_JNO,  ZYDIS_MNEMONIC_CMOVNO,  ZYDIS_MNEMONIC_SETNO,  "!OF",              "OF = 0"},
    {ZYDIS_MNEMONIC_JB,   ZYDIS_MNEMONIC_CMOVB,   ZYDIS_MNEMONIC_SETB,   "CF",               "CF = 1"},
    {ZYDIS_MNEMONIC_JNB,  ZYDIS_MNEMONIC_CMOVNB,  ZYDIS_MNEMONIC_SETNB,  "!CF",              "CF = 0"},
    {ZYDIS_MNEMONIC_JZ,   ZYDIS_MNEMONIC_CMOVZ,   ZYDIS_MNEMONIC_SETZ,   "ZF",               "ZF = 1"},
    {ZYDIS_MNEMONIC_JNZ,  ZYDIS_MNEMONIC_CMOVNZ,  ZYDIS_MNEMONIC_SETNZ,  "!ZF",              "ZF = 0"},
    {ZYDIS_MNEMONIC_JBE,  ZYDIS_MNEMONIC_CMOVBE,  ZYDIS_MNEMONIC_SETBE,  "CF || ZF",         "CF = 1 or ZF = 1"},
    {ZYDIS_MNEMONIC_JNBE, ZYDIS_MNEMONIC_CMOVNBE, ZYDIS_MNEMONIC_SETNBE, "!(CF || ZF)",      "CF = 0 and ZF = 0"},
    {ZYDIS_MNEMONIC_JS,   ZYDIS_MNEMONIC_CMOVS,   ZYDIS_MNEMONIC_SETS,   "SF",               "SF = 1"},
    {ZYDIS_MNEMONIC_JNS,  ZYDIS_MNEMONIC_CMOVNS,  ZYDIS_MNEMONIC_SETNS,  "!SF",              "SF = 0"},
    {ZYDIS_MNEMONIC_JP,   ZYDIS_MNEMONIC_CMOVP,   ZYDIS_MNEMONIC_SETP,   "PF",               "PF = 1"},
    {ZYDIS_MNEMONIC_JNP,  ZYDIS_MNEMONIC_CMOVNP,  ZYDIS_MNEMONIC_SETNP,  "!PF",              "PF = 0"},
    {ZYDIS_MNEMONIC_JL,   ZYDIS_MNEMONIC_CMOVL,   ZYDIS_MNEMONIC_SETL,   "SF != OF",         "SF != OF"},
    {ZYDIS_MNEMONIC_JNL,  ZYDIS_MNEMONIC_CMOVNL,  ZYDIS_MNEMONIC_SETNL,  "SF == OF",         "SF = OF"},
    {ZYDIS_MNEMONIC_JLE,  ZYDIS_MNEMONIC_CMOVLE,  ZYDIS_MNEMONIC_SETLE,  "ZF || SF != OF",   "ZF = 1 or SF != OF"},
    {ZYDIS_MNEMONIC_JNLE, ZYDIS_MNEMONIC_CMOVNLE, ZYDIS_MNEMONIC_SETNLE, "!ZF && SF == OF",  "ZF = 0 and SF = OF"},
    {ZYDIS_MNEMONIC_INVALID,ZYDIS_MNEMONIC_INVALID,ZYDIS_MNEMONIC_INVALID,nullptr,""}
};
inline constexpr auto cc_by_mnemonic=[] {
    std::array<std::uint8_t,ZYDIS_MNEMONIC_MAX_VALUE+1> result{};
    result.fill(invalid_cc);
    for (unsigned i=0;i<invalid_cc;++i) {
        const auto &f=forms[i];
        result[f.jump]=result[f.move]=result[f.set]=static_cast<std::uint8_t>(i);
    }
    return result;
}();
constexpr unsigned flag_code(ZydisMnemonic m) {
    return unsigned(m)<cc_by_mnemonic.size() ? cc_by_mnemonic[m] : invalid_cc;
}
constexpr unsigned jump_code(ZydisMnemonic m) {
    const auto cc=flag_code(m);
    return forms[cc].jump==m ? cc : invalid_cc;
}
constexpr ZydisMnemonic opposite_jump(ZydisMnemonic m) {
    const auto cc=jump_code(m);
    return cc==invalid_cc ? ZYDIS_MNEMONIC_INVALID : forms[cc^1].jump;
}
constexpr bool unsigned_order(unsigned cc) {return cc>=2 && cc<=7;}
constexpr bool signed_order(unsigned cc) {return cc>=12 && cc<=15;}
constexpr bool compare_code(unsigned cc) {return unsigned_order(cc) || signed_order(cc);}
constexpr ZydisMnemonic selected_jump(ZydisMnemonic m) {
    const auto cc=flag_code(m);
    const auto jump=forms[cc].jump;
    return m!=jump && (compare_code(cc) || cc==8 || cc==9) ? jump : ZYDIS_MNEMONIC_INVALID;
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
// Project the flag sets into the order the consumer actually tracks.
// CMP has three outcomes. UCOMI adds an unordered result (CF=PF=ZF=1).
constexpr unsigned comparison_set(unsigned cc) {
    if (!compare_code(cc)) return 0;
    const auto bits=condition_set(cc);
    return unsigned(bool(bits&known_flags(8,0,1,false))) |
           (unsigned(bool(bits&known_flags(8,0,0,false)))<<1) |
           (unsigned(bool(bits&known_flags(8,1,0,false)))<<2);
}
constexpr ZydisMnemonic ordered_jump(unsigned outcomes,bool sign) {
    constexpr unsigned values[2][7]={{16,2,4,6,7,5,3},{16,12,4,14,15,5,13}};
    return outcomes<7 ? forms[values[sign][outcomes]].jump : ZYDIS_MNEMONIC_INVALID;
}
constexpr unsigned floating_set(unsigned cc) {
    if (!unsigned_order(cc) && cc!=10 && cc!=11) return 0;
    const auto bits=condition_set(cc);
    return ((bits>>1)&1) | ((bits>>3)&2) | ((bits&1)<<2) | ((bits>>4)&8);
}
// A MOV between CMP and Jcc can destroy the compared register. Retain
// all four combinations of (CF * 2 + ZF) until the flags are consumed.
constexpr unsigned carry_zero_set(unsigned cc) {
    if (!unsigned_order(cc)) return 0;
    const auto bits=condition_set(cc);
    return (bits&1) | ((bits>>3)&2) | ((bits&2)<<1) | ((bits>>2)&8);
}
// One comparison at the encoded width. Rotating at the sign bit
// makes the selected set contiguous except for an excluded singleton.
// Distinguish an empty ordered interval from an unsupported condition.
struct OrderedRange {
    std::uint64_t first,last,rotation;
    bool exclude=false;
};
constexpr std::optional<OrderedRange> ordered_range(unsigned cc,std::uint64_t rhs,std::uint64_t mask) {
    const auto rotation=signed_order(cc) ? (mask>>1)+1 : 0;
    const auto k=(rhs&mask)^rotation;
    switch (comparison_set(cc)) {
    case 1: return k ? OrderedRange{0,k-1,rotation} : OrderedRange{1,0,rotation};
    case 2: return OrderedRange{k,k,0};
    case 3: return OrderedRange{0,k,rotation};
    case 4: return k<mask ? OrderedRange{k+1,mask,rotation} : OrderedRange{1,0,rotation};
    case 5: return OrderedRange{k,k,0,true};
    case 6: return OrderedRange{k,mask,rotation};
    default:return {};
    }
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
