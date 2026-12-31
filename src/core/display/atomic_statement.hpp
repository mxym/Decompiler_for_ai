#pragma once
#include "../native_function.hpp"

namespace dfa::native::display {
// A rendering only. Keep the assembly row as an indivisible barrier in
// the expression, flag and memory passes. All operands use pre-state.
template<class Operand>
std::string locked_statement(const FunctionOp &op,Operand operand) {
    const auto &ins=op.ins;
    constexpr auto other=ZYDIS_ATTRIB_HAS_XACQUIRE|ZYDIS_ATTRIB_HAS_XRELEASE|
        ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE|
        ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_BND;
    if (!(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) || (ins.attributes&other) ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.address_width!=64 ||
        !ins.cpu_flags || op.names || op.fixed_index || op.object_inputs[0] || op.object_inputs[1]) return {};
    const auto &dst=op.ops[0];
    const auto bits=dst.size;
    if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        (bits!=32 && bits!=64) || dst.mem.base==ZYDIS_REGISTER_RIP ||
        dst.actions!=ZYDIS_OPERAND_ACTION_READWRITE) return {};
    const auto m=ins.mnemonic;
    const bool unary=m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC;
    if (!unary && m!=ZYDIS_MNEMONIC_XADD && m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB) return {};
    if (ins.operand_count_visible!=(unary ? 1 : 2)) return {};
    std::string out;
    if (!unary) {
        const auto &src=op.ops[1];
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (src.size!=bits || gpr_number(src.reg.value)<0) return {};
        } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || m==ZYDIS_MNEMONIC_XADD) return {};
        if (m==ZYDIS_MNEMONIC_XADD) out=operand(1)+",";
    }
    out+="flags=lock_";
    out+=ZydisMnemonicGetString(m);
    out+=std::to_string(bits)+"("+operand(0);
    if (!unary) out+=","+operand(1);
    else out+=",CF"; // INC/DEC do not overwrite carry.
    return out+");";
}
} // namespace dfa::native::display
