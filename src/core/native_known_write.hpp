#pragma once
#include "native_known_facts.hpp"
#include "native_local.hpp"
#include "native_micro_ir.hpp"

namespace dfa::native::fixed_width {

// Read all operands before modifying the destination. The caller selects
// the definition and handles memory aliasing. This projection is shared by
// field indexes, call literals and branch operands.
inline KnownFacts written_gpr(const MicroOp &op,const MicroAccess &write,const auto &read,
                             const auto &load,bool partial,bool conditional,unsigned *slot=nullptr) {
    if (write.operand>=op.operands.size()) return {};
    using V=KnownFacts;
    const auto &ins=*op.ins;
    const auto *v=op.operands.data();
    const auto &dst=v[write.operand];
    const auto target=dst.reg.value;
    if (exhausted_counter(ins,target)) return V::exact(0);
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return {};
    const auto m=ins.mnemonic;
    const unsigned width=dst.size,shift=byte_shift(target);
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    const auto count=ins.operand_count_visible;
    const auto part=[&](const V &a) {
        return width>=32 ? a.slice(width) : read(target).insert(width,shift,a);
    };
    if (m==ZYDIS_MNEMONIC_CWD || m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO) {
        if (gpr_number(target)!=2 || width<16) return {};
        const auto a=read(ZYDIS_REGISTER_RAX);
        const auto sign=UINT64_C(1)<<(width-1);
        if (a.is_bottom()) return a;
        const auto negative=V::exact(low(width)),positive=V::exact(0);
        return part((a.known&sign) ? ((a.value&sign) ? negative : positive) : positive.join(negative));
    }
    if (m==ZYDIS_MNEMONIC_CBW || m==ZYDIS_MNEMONIC_CWDE || m==ZYDIS_MNEMONIC_CDQE) {
        if (gpr_number(target)!=0 || width<16) return {};
        return part(read(target).extend(width/2,true));
    }
    if (m==ZYDIS_MNEMONIC_XCHG && count==2 && write.operand<2) {
        const auto &other=v[1-write.operand];
        if (other.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(other.reg.value)<0 || other.size!=width)
            return {};
        const auto r=other.reg.value;
        const auto rhs=read(r);
        const auto input=rhs.slice(width,byte_shift(r));
        if (width==8 && gpr_number(r)==gpr_number(target) && r!=target)
            return rhs.insert(8,shift,input).insert(8,byte_shift(r),rhs.slice(8,shift));
        return part(input);
    }
    if (write.operand || !count) return {};
    if (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) {
        if (!conditional || ins.meta.category!=ZYDIS_CATEGORY_CMOV || count!=2 ||
            v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto old=read(target);
        const auto chosen=read(v[1].reg.value).slice(width);
        // CMOV r32 zero extends even on the untaken path.
        return width==16 ? old.join(old.insert(16,0,chosen)) : old.slice(width).join(chosen);
    }
    const bool move=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                    m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
    if (count==2 && move && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        v[1].size && v[1].size<=width) {
        if (const auto number=load(v[1],ins.address_width)) {
            const bool sign=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
            return part(V::exact(*number).extend(v[1].size,sign));
        }
    }
    if (width>=32) return gpr_definition<V>(ins,v,read,slot);
    if (width==8 && count==1 && ins.meta.category==ZYDIS_CATEGORY_SETCC)
        return part(V::bits(~UINT64_C(1),0));
    if (!partial || count!=2) return {};
    if (!move && m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_AND &&
        m!=ZYDIS_MNEMONIC_OR && m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SHL &&
        m!=ZYDIS_MNEMONIC_SHR && m!=ZYDIS_MNEMONIC_SAR) return {};
    const auto &src=v[1];
    if (!src.size || src.size>64) return {};
    const bool reg=src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0;
    if (reg && src.reg.value==target && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB))
        return part(V::exact(0));
    V input;
    if (reg) input=read(src.reg.value).slice(src.size,byte_shift(src.reg.value));
    else if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) input=V::exact(src.imm.value.u);
    else return {};
    if (move) return part(input.extend(src.size,m==ZYDIS_MNEMONIC_MOVSX));
    const auto old=read(target);
    return old.insert(width,shift,V::arithmetic(m,width,old.slice(width,shift),input));
}
} // namespace dfa::native::fixed_width
