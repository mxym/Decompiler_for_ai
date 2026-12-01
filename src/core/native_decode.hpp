#pragma once
#include <algorithm>
#include <string>
#include <cstdint>
#include <span>
#include <memory>
#include <new>
extern "C" {
#include "dfa_visible.h"
}

namespace dfa::native {
struct Image;
bool direct_call_preserves(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,ZydisRegister reg);
inline bool frame_slot(const ZydisDecodedOperand &op,unsigned address_width) {
    return address_width==64 && op.type==ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           (op.mem.base==ZYDIS_REGISTER_RSP || op.mem.base==ZYDIS_REGISTER_RBP) &&
           op.mem.index==ZYDIS_REGISTER_NONE && op.mem.segment==ZYDIS_REGISTER_SS;
}
inline bool same_frame_slot(const ZydisDecodedOperand &checked,const ZydisDecodedOperand &read,unsigned address_width) {
    return frame_slot(read,address_width) && read.size==checked.size && read.mem.base==checked.mem.base &&
           read.mem.disp.value==checked.mem.disp.value;
}
inline unsigned scalar_compare_width(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_COMISD: case ZYDIS_MNEMONIC_UCOMISD:
    case ZYDIS_MNEMONIC_VCOMISD: case ZYDIS_MNEMONIC_VUCOMISD: return 64;
    case ZYDIS_MNEMONIC_COMISS: case ZYDIS_MNEMONIC_UCOMISS:
    case ZYDIS_MNEMONIC_VCOMISS: case ZYDIS_MNEMONIC_VUCOMISS: return 32;
    default: return 0;
    }
}
std::string float_branch_condition(const Image &image, std::uint32_t ip, ZydisMnemonic branch);
inline bool undefined_opcode(ZydisMnemonic mnemonic) {
    return mnemonic == ZYDIS_MNEMONIC_UD0 || mnemonic == ZYDIS_MNEMONIC_UD1 || mnemonic == ZYDIS_MNEMONIC_UD2;
}
inline bool win64_nonvolatile_gpr(ZydisRegister r) {
    return r==ZYDIS_REGISTER_RBX || r==ZYDIS_REGISTER_RBP || r==ZYDIS_REGISTER_RSI || r==ZYDIS_REGISTER_RDI ||
           (r>=ZYDIS_REGISTER_R12 && r<=ZYDIS_REGISTER_R15);
}

// ZF and SF describe the scalar destination for these operations. A shift
// with a zero effective count preserves the old flags.
inline bool result_sets_zero_sign(const ZydisDecodedInstruction &ins, const ZydisDecodedOperand *ops) {
    if (!ins.operand_count_visible || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SBB:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        return true;
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
        if (ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto count=ops[1].imm.value.u & (ops[0].size==64 ? 63u : 31u);
            return count && count<ops[0].size;
        }
        return false;
    default: return false;
    }
}
std::string import_target(const Image &image, std::uint32_t ip, const ZydisDecodedInstruction &ins,
                          const ZydisDecodedOperand &operand);
struct IntelDecoder {
    ZydisDecoder decoder;
    ZydisFormatter formatter;
    IntelDecoder() {
        ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
        ZydisFormatterInit(&formatter, ZYDIS_FORMATTER_STYLE_INTEL);
    }
    bool read(std::span<const std::uint8_t> bytes, ZydisDecodedInstruction &ins, ZydisDecodedOperand *visible) const {
        if (!visible)
            return ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder, nullptr, bytes.data(), bytes.size(), &ins));
        struct Cache : ZydisVisibleCache {
            Cache() {
                std::fill_n(tags, ZYDIS_VISIBLE_SLOTS, 0u);
                std::fill_n(short_valid, ZYDIS_VISIBLE_EXTENDED_SETS, 0u);
                std::fill_n(extended_state, ZYDIS_VISIBLE_EXTENDED_SETS, 0u);
            }
        };
        static thread_local const std::unique_ptr<Cache> cache(new (std::nothrow) Cache);
        return ZYAN_SUCCESS(ZydisDecoderDecodeVisible(&decoder, cache.get(), bytes.data(), bytes.size(), &ins, visible));
    }
};
inline const IntelDecoder &intel_decoder() {
    static const IntelDecoder config;
    return config;
}
} // namespace dfa::native
