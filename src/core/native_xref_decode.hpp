#pragma once

#include "native_image.hpp"
#include "native_xref_step.hpp"
extern "C" {
#include "Zydis.h"
}

namespace dfa::native::xref {
struct DecodedStep {
    unsigned length = 0;
    Kind unresolved = Linear;
    bool terminal = false;
};

template<class Relative, class Add>
DecodedStep decode_step(const Image &image, const ZydisDecoder &decoder, std::span<const std::uint8_t> bytes,
                        std::uint32_t ip, Relative &relative, Add &add) {
    ZydisDecoderContext context;
    ZydisDecodedInstruction ins;
    if (!ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder, &context, bytes.data(), bytes.size(), &ins))) return {};
    const auto category = ins.meta.category;
    const bool call = category == ZYDIS_CATEGORY_CALL, jump = category == ZYDIS_CATEGORY_UNCOND_BR;
    const bool cond = category == ZYDIS_CATEGORY_COND_BR;
    if ((call || jump || cond) && ins.raw.imm[0].is_relative) {
        relative(ip, ins.length, ins.raw.imm[0].value.s, call ? Call : jump ? Jump : Conditional);
    } else if ((ins.attributes & ZYDIS_ATTRIB_IS_RELATIVE) && ins.operand_count_visible &&
               ins.mnemonic != ZYDIS_MNEMONIC_NOP) {
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (ZYAN_SUCCESS(ZydisDecoderDecodeOperands(&decoder, &context, &ins, ops, ins.operand_count_visible))) {
            for (unsigned i = 0; i < ins.operand_count_visible; ++i) {
                const auto &op = ops[i];
                if (op.type != ZYDIS_OPERAND_TYPE_MEMORY ||
                    (op.mem.base != ZYDIS_REGISTER_RIP && op.mem.base != ZYDIS_REGISTER_EIP) ||
                    op.mem.segment == ZYDIS_REGISTER_FS || op.mem.segment == ZYDIS_REGISTER_GS) continue;
                ZyanU64 va;
                if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins, &op, image.pe.image_base + ip, &va))) continue;
                if (const auto target = image.from_va(va))
                    add(*target, ip, ins.mnemonic == ZYDIS_MNEMONIC_LEA ? Address : Memory);
            }
        }
    }
    const auto unresolved = ins.raw.imm[0].is_relative ? Linear : call ? IndirectCall : jump ? IndirectJump : Linear;
    const bool terminal = jump || category == ZYDIS_CATEGORY_RET || category == ZYDIS_CATEGORY_SYSRET ||
                          ins.mnemonic == ZYDIS_MNEMONIC_UD2 || ins.mnemonic == ZYDIS_MNEMONIC_INT3 ||
                          ins.mnemonic == ZYDIS_MNEMONIC_HLT;
    return {ins.length, unresolved, terminal};
}
} // namespace dfa::native::xref
