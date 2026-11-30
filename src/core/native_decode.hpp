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
