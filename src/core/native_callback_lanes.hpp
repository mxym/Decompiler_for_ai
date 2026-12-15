#pragma once
#include "native_decode.hpp"

namespace dfa::native::xref {
// GPRs take one slot, XMM registers take two. 48 denotes an unsupported register.
inline unsigned callback_register(ZydisRegister reg) {
    if (const auto n=gpr_number(reg);n>=0) return static_cast<unsigned>(n);
    const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
    const auto id=static_cast<unsigned>(ZydisRegisterGetId(full));
    if (id>=16) return 48;
    switch (ZydisRegisterGetClass(full)) {
    case ZYDIS_REGCLASS_XMM: case ZYDIS_REGCLASS_YMM: case ZYDIS_REGCLASS_ZMM: return 16+2*id;
    default: return 48;
    }
}
// Map one complete destination qword to an unchanged source qword.
// Do not treat a masked store, a conversion or a partial move as a copy.
struct CallbackLane {unsigned operand,lane;};
inline bool resets_callback_lanes(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_VZEROALL || m==ZYDIS_MNEMONIC_FXRSTOR || m==ZYDIS_MNEMONIC_FXRSTOR64 ||
           m==ZYDIS_MNEMONIC_XRSTOR || m==ZYDIS_MNEMONIC_XRSTOR64 ||
           m==ZYDIS_MNEMONIC_XRSTORS || m==ZYDIS_MNEMONIC_XRSTORS64;
}
inline std::optional<CallbackLane> callback_lane(const ZydisDecodedInstruction &ins,unsigned lane) {
    if (lane>1 || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) return {};
    if (ins.operand_count_visible==2) {
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_VMOVQ:
            if (lane) return {};
            return CallbackLane{1,0};
        case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVDQA:
        case ZYDIS_MNEMONIC_MOVDQU: case ZYDIS_MNEMONIC_MOVAPD: case ZYDIS_MNEMONIC_MOVUPD:
        case ZYDIS_MNEMONIC_VMOVDQU: case ZYDIS_MNEMONIC_VMOVDQA:
        case ZYDIS_MNEMONIC_VMOVUPS: case ZYDIS_MNEMONIC_VMOVAPS:
        case ZYDIS_MNEMONIC_VMOVAPD: case ZYDIS_MNEMONIC_VMOVUPD:
            return CallbackLane{1,lane};
        case ZYDIS_MNEMONIC_PUNPCKLQDQ: case ZYDIS_MNEMONIC_UNPCKLPD:
            return CallbackLane{lane,0};
        case ZYDIS_MNEMONIC_PUNPCKHQDQ: case ZYDIS_MNEMONIC_UNPCKHPD:
            return CallbackLane{lane,1};
        default:break;
        }
    } else if (ins.operand_count_visible==3) {
        if (ins.mnemonic==ZYDIS_MNEMONIC_VPUNPCKLQDQ || ins.mnemonic==ZYDIS_MNEMONIC_VUNPCKLPD)
            return CallbackLane{lane+1,0};
        if (ins.mnemonic==ZYDIS_MNEMONIC_VPUNPCKHQDQ || ins.mnemonic==ZYDIS_MNEMONIC_VUNPCKHPD)
            return CallbackLane{lane+1,1};
    }
    return {};
}
// Zydis reports the consumed width of the high-half operand of
// PUNPCKHQDQ as 64, although it addresses the second qword of an XMM
// register or a 16-byte memory operand. Normalize before selecting it.
inline ZydisDecodedOperand lane_operand(const ZydisDecodedOperand *operands,CallbackLane source) {
    auto v=operands[source.operand];
    if (source.lane && v.size==64 && (v.type==ZYDIS_OPERAND_TYPE_MEMORY ||
        (v.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_XMM)))
        v.size=128;
    return v;
}
} // namespace dfa::native::xref
