#pragma once
#include "../native_micro_ir.hpp"

namespace dfa::native::ir {
inline bool plain(const ZydisDecodedInstruction &ins) {
    constexpr auto attributes=ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND |
        ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE | ZYDIS_ATTRIB_HAS_REPNE;
    return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.address_width==64 &&
           !(ins.attributes&attributes) && !micro::opaque(ins);
}

// A non-trapping register operation. Callers must separately check the
// particular read/write masks, flag dependencies and control flow.
inline bool total_integer(const MicroOp &ir) {
    if (!ir || !plain(*ir.ins)) return false;
    const auto &ins=*ir.ins;
    if (ins.mnemonic==ZYDIS_MNEMONIC_NOP || ins.mnemonic==ZYDIS_MNEMONIC_LEA) return true;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVZX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_NOT: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_INC:
    case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
    case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_BSWAP: break;
    default:
        if (ins.meta.category!=ZYDIS_CATEGORY_SETCC && ins.meta.category!=ZYDIS_CATEGORY_CMOV)
            return false;
    }
    for (const auto &v:ir.operands) {
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)<0 &&
            v.reg.value!=ZYDIS_REGISTER_RFLAGS && v.reg.value!=ZYDIS_REGISTER_EFLAGS) return false;
    }
    return true;
}

} // namespace dfa::native::ir
