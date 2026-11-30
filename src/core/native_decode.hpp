#pragma once
#include <string>
#include <cstdint>
#include <span>
extern "C" {
#include "Zydis.h"
}

namespace dfa::native {
struct Image;
inline bool undefined_opcode(ZydisMnemonic mnemonic) {
    return mnemonic == ZYDIS_MNEMONIC_UD0 || mnemonic == ZYDIS_MNEMONIC_UD1 || mnemonic == ZYDIS_MNEMONIC_UD2;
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
        ZydisDecoderContext context;
        return ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder, visible ? &context : nullptr, bytes.data(),
                                                           bytes.size(), &ins)) &&
               (!visible || !ins.operand_count_visible ||
                ZYAN_SUCCESS(ZydisDecoderDecodeOperands(&decoder, &context, &ins, visible, ins.operand_count_visible)));
    }
};
inline const IntelDecoder &intel_decoder() {
    static const IntelDecoder config;
    return config;
}
} // namespace dfa::native
