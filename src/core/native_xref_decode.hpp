#pragma once

#include "native_image.hpp"
#include "native_apx.hpp"
#include "native_decode.hpp"
#include "native_xref_step.hpp"
extern "C" {
#include "Zydis.h"
}

namespace dfa::native::xref {
struct DecodedStep {
    unsigned length = 0;
    Kind unresolved = Linear;
    bool terminal = false;
    std::optional<std::uint32_t> slot;
    int reg = -1;
    int frame = -1;
    std::int64_t displacement=0;
    bool indexed=false;
    std::uint8_t apx_register=32;
};

inline bool indexed_pointer(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &v) {
    return ins.address_width==64 && v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
        v.size==64 && (ZydisRegisterGetClass(v.mem.base)==ZYDIS_REGCLASS_GPR64 ||
                         (v.mem.base==ZYDIS_REGISTER_NONE && v.mem.index!=ZYDIS_REGISTER_NONE)) &&
        (v.mem.index==ZYDIS_REGISTER_NONE || ZydisRegisterGetClass(v.mem.index)==ZYDIS_REGCLASS_GPR64) &&
        v.mem.segment!=ZYDIS_REGISTER_FS && v.mem.segment!=ZYDIS_REGISTER_GS;
}

inline std::optional<std::uint32_t> static_address(const Image &image,std::uint32_t ip,
        const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &op) {
    if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || op.mem.index!=ZYDIS_REGISTER_NONE ||
        (op.mem.base!=ZYDIS_REGISTER_NONE && op.mem.base!=ZYDIS_REGISTER_RIP && op.mem.base!=ZYDIS_REGISTER_EIP) ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && (op.mem.segment==ZYDIS_REGISTER_FS || op.mem.segment==ZYDIS_REGISTER_GS)))
        return {};
    ZyanU64 va;
    if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins,&op,image.pe.image_base+ip,&va))) return {};
    return image.from_va(va);
}

template<class Relative, class Add>
DecodedStep decode_step(const Image &image, const ZydisDecoder &decoder, std::span<const std::uint8_t> bytes,
                        std::uint32_t ip, Relative &relative, Add &add) {
    ZydisDecoderContext context;
    ZydisDecodedInstruction ins;
    if (!ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder, &context, bytes.data(), bytes.size(), &ins))) {
        const auto apx=decode_apx(bytes,image.pe.image_base+ip);
        DecodedStep step;
        step.length=apx.length;
        step.terminal=apx.terminal();
        step.apx_register=apx.transfer_register;
        if (apx.transfer==ApxInstruction::Transfer::AbsoluteJump) {
            if (const auto target=image.from_va(apx.absolute_target))
                relative(ip,apx.length,std::int64_t(*target)-ip-apx.length,Jump);
        } else {
            // Never pass a high register number to the legacy register
            // tracker. A fixed address still identifies the pointer slot.
            if (apx.transfer==ApxInstruction::Transfer::Call) step.unresolved=IndirectCall;
            if (apx.transfer==ApxInstruction::Transfer::Jump) step.unresolved=IndirectJump;
            if (apx.reference) {
                if (const auto target=image.from_va(*apx.reference)) {
                    add(*target,ip,apx.address ? Address : Memory);
                    if (step.unresolved!=Linear) step.slot=target;
                }
            }
        }
        return step;
    }
    const auto category = ins.meta.category;
    const bool call = category == ZYDIS_CATEGORY_CALL, jump = category == ZYDIS_CATEGORY_UNCOND_BR;
    const bool cond = category == ZYDIS_CATEGORY_COND_BR;
    std::optional<std::uint32_t> slot;
    int reg=-1;
    int frame=-1;
    std::int64_t displacement=0;
    bool indexed=false;
    if ((call || jump || cond) && ins.raw.imm[0].is_relative) {
        relative(ip, ins.length, ins.raw.imm[0].value.s, call ? Call : jump ? Jump : Conditional);
    } else if ((ins.raw.disp.size || call || jump) && ins.operand_count_visible &&
               ins.mnemonic != ZYDIS_MNEMONIC_NOP) {
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (ZYAN_SUCCESS(ZydisDecoderDecodeOperands(&decoder, &context, &ins, ops, ins.operand_count_visible))) {
            for (unsigned i = 0; i < ins.operand_count_visible; ++i) {
                const auto &op = ops[i];
                if (const auto target=static_address(image,ip,ins,op)) {
                    add(*target, ip, ins.mnemonic == ZYDIS_MNEMONIC_LEA ? Address : Memory);
                    if (!i && (call || jump) && op.size==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) slot=target;
                } else if (!i && (call || jump) && op.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                           ZydisRegisterGetClass(op.reg.value)==ZYDIS_REGCLASS_GPR64 &&
                           ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) reg=ZydisRegisterGetId(op.reg.value);
                else if (!i && (call || jump) && frame_slot(op,ins.address_width) && op.size==64 &&
                         ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
                    frame=ZydisRegisterGetId(op.mem.base);
                    displacement=op.mem.disp.value;
                } else if (!i && (call || jump) && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                    indexed=indexed_pointer(ins,op);
            }
        }
    }
    const auto unresolved = ins.raw.imm[0].is_relative ? Linear : call ? IndirectCall : jump ? IndirectJump : Linear;
    const bool terminal = jump || terminal_instruction(ins,image.pe.subsystem);
    return {ins.length, unresolved, terminal,slot,reg,frame,displacement,indexed};
}
} // namespace dfa::native::xref
