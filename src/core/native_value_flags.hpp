#pragma once
#include "native_value_bits.hpp"
#include <optional>

namespace dfa::native::branch {
using Facts=fixed_width::Facts;
using U64=std::uint64_t;
using U32=std::uint32_t;

inline U32 result_states(unsigned width,Facts v) {
    using namespace xref::conditions;
    const auto sign=U64{1}<<(width-1);
    auto states=~(zf&(sf|~pf));
    if (v.lo) states&=~zf;
    if (!v.hi) states&=zf;
    if (v.known&sign) states&=v.value&sign ? sf : ~sf;
    if ((v.known&255)==255) states&=std::popcount(std::uint8_t(v.value))%2 ? ~pf : pf;
    return states;
}

// An unsigned enclosure crossing the sign bit says nothing about signed
// order. The two inputs have been sliced to the comparison width.
inline U32 comparisons(unsigned width,Facts a,Facts b) {
    using namespace xref::conditions;
    if (a.full() && b.full()) return known_flags(width,a.value,b.value,false);
    const auto sign=U64{1}<<(width-1);
    auto states=result_states(width,Facts::arithmetic(ZYDIS_MNEMONIC_SUB,width,a,b));
    if ((a.value^b.value)&a.known&b.known) states&=~zf;
    auto order=[&](U64 bias,U32 below) {
        const auto lo=[&](Facts x) {return (x.lo^x.hi)&bias ? U64{0} : x.lo^bias;};
        const auto hi=[&](Facts x) {return (x.lo^x.hi)&bias ? fixed_width::low(width) : x.hi^bias;};
        if (hi(a)<lo(b)) states&=below&~zf;
        else if (hi(a)==lo(b)) states&=below|zf;
        if (lo(a)>hi(b)) states&=~(below|zf);
        else if (lo(a)==hi(b)) states&=~below;
    };
    order(0,cf);
    order(sign,sf^of);
    if (!b.hi) states&=~of;
    return states;
}

inline bool integer_writer(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_CMP:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTS: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTC:
        return true;
    default: return false;
    }
}

// Project only onto flags the instruction actually established. For
// example INC and DEC keep the incoming CF. No undefined shift flag
// or memory bit-string offset supplies a fact here.
inline U32 produced(ZydisMnemonic m,unsigned width,Facts a,Facts b,bool same) {
    using namespace xref::conditions;
    if (a.is_bottom() || b.is_bottom()) return 0;
    const auto mask=fixed_width::low(width),sign=U64{1}<<(width-1);
    const auto bit=[&](U64 at,U32 flag) { return !(a.known&at) ? UINT32_MAX : a.value&at ? flag : ~flag; };
    switch (m) {
    case ZYDIS_MNEMONIC_TEST: m=ZYDIS_MNEMONIC_AND; [[fallthrough]];
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: {
        const auto v=same ? (m==ZYDIS_MNEMONIC_XOR ? Facts::exact(0) : a) : Facts::arithmetic(m,width,a,b);
        return result_states(width,v)&~(of|cf);
    }
    case ZYDIS_MNEMONIC_SBB:
        // Equal operands leave either zero or -1 according to carry-in.
        return same ? ~of&pf&~(cf^sf)&(cf^zf) : UINT32_MAX;
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_SUB:
        return same ? known_flags(width,0,0,false) : comparisons(width,a,b);
    case ZYDIS_MNEMONIC_NEG: return comparisons(width,Facts::exact(0),a)&(cf^zf);
    case ZYDIS_MNEMONIC_DEC: return forget(comparisons(width,a,Facts::exact(1)),ZYDIS_CPUFLAG_CF);
    case ZYDIS_MNEMONIC_INC: b=Facts::exact(1); [[fallthrough]];
    case ZYDIS_MNEMONIC_ADD: {
        auto states=result_states(width,Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,a,b));
        if (m==ZYDIS_MNEMONIC_ADD) {
            if (a.hi<=mask-b.hi) states&=~cf;
            if (a.lo>mask-b.lo) states&=cf;
        }
        if (a.known&b.known&sign) {
            if ((a.value^b.value)&sign) states&=~of;
            else states&=a.value&sign ? sf^of : ~(sf^of);
        } else if (!a.hi || !b.hi) states&=~of;
        else if ((a.full() && a.value==sign) || (b.full() && b.value==sign)) states&=sf^of;
        return states;
    }
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: {
        const auto count=unsigned(b.value)&(width==64 ? 63u : 31u);
        if (!b.full() || !count) return UINT32_MAX;
        const bool left=m==ZYDIS_MNEMONIC_SHL,arithmetic=m==ZYDIS_MNEMONIC_SAR;
        const auto v=count>=width && !arithmetic ? Facts::exact(0) :
            Facts::arithmetic(m,width,a,Facts::exact(std::min(count,width-1)));
        auto states=result_states(width,v);
        if (count<width) states&=bit(U64{1}<<(left ? width-count : count-1),cf);
        else if (arithmetic) states&=bit(sign,cf);
        if (count==1) states&=left ? ~(of^sf^cf) : arithmetic ? ~of : bit(sign,of);
        return states;
    }
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTS: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTC:
        if ((b.known&(width-1))==width-1) return bit(U64{1}<<(b.value&(width-1)),cf);
        return UINT32_MAX;
    default: return UINT32_MAX;
    }
}

// Shared projection for callers that only know literals and a mask of
// possible input bits. Truncate immediates at the operation width.
inline U32 operand_states(ZydisMnemonic m,unsigned width,std::optional<U64> x,std::optional<U64> y,
                          bool same=false,U64 allowed=UINT64_MAX) {
    if (width!=8 && width!=16 && width!=32 && width!=64) return UINT32_MAX;
    const auto mask=fixed_width::low(width);
    const auto a=x ? Facts::exact(*x&mask) : Facts::bits(~(allowed&mask),0);
    const auto b=same ? a : y ? Facts::exact(*y&mask) : Facts::bits(~mask,0);
    return produced(m,width,a,b,same);
}

// Only the decoder knows which operands name the same physical register
// (including APX extensions). Use the same projection as the value flow.
inline U32 instruction_states(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,bool same) {
    using namespace xref::conditions;
    const auto &f=*ins.cpu_flags;
    const auto fixed=matching(f.set_0|f.set_1,f.set_1);
    const auto m=ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_NEG) return fixed&(cf^zf);
    if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
        ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[2].imm.value.u<=1) return fixed&~(of|cf);
    if (ins.operand_count_visible!=2 || (!integer_writer(m) && m!=ZYDIS_MNEMONIC_SBB)) return fixed;
    const auto y=ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? std::optional<U64>{ops[1].imm.value.u} : std::nullopt;
    return fixed&operand_states(m,ops[0].size,{},y,same);
}
} // namespace dfa::native::branch
