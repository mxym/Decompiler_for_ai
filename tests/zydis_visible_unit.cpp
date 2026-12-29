#include "native_decode.hpp"
#include <array>
#include <cstdint>
#include <charconv>
#include <string>
#include <cstdio>
#include <cstring>
#include <functional>
#include <memory>
#include <span>
#include <thread>
#include <vector>

namespace {
bool same_decode(const ZydisDecoder &decoder, ZydisVisibleCache &cache, std::span<const std::uint8_t> data) {
    ZydisDecodedInstruction reference{}, actual{};
    ZydisDecodedOperand expected[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{}, got[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
    ZydisDecoderContext context;
    auto status = ZydisDecoderDecodeInstruction(&decoder, &context, data.data(), data.size(), &reference);
    if (ZYAN_SUCCESS(status) && reference.operand_count_visible)
        status = ZydisDecoderDecodeOperands(&decoder, &context, &reference, expected, reference.operand_count_visible);
    if (status != ZydisDecoderDecodeVisible(&decoder, &cache, data.data(), data.size(), &actual, got))
        return false;
    ZydisDecodedInstruction selected{};
    ZydisDecodedOperand effect[ZYDIS_MAX_OPERAND_COUNT]{};
    const auto selected_status=ZydisDecoderDecodeSelected(&decoder,&cache,data.data(),data.size(),&selected,effect);
    if (!ZYAN_SUCCESS(status))
        return selected_status==status;
    if (!ZYAN_SUCCESS(selected_status)) return false;
    if (std::memcmp(&actual, &reference, sizeof(actual)) ||
        std::memcmp(got, expected, reference.operand_count_visible * sizeof(got[0])))
        return false;
    if (reference.operand_count_visible!=reference.operand_count && dfa::native::visible_data(actual)) {
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeOperands(&decoder,&context,&reference,all,reference.operand_count)))
            return false;
        for (unsigned i=reference.operand_count_visible;i<reference.operand_count;++i) {
            if (all[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            switch (all[i].reg.value) {
            case ZYDIS_REGISTER_FLAGS: case ZYDIS_REGISTER_EFLAGS: case ZYDIS_REGISTER_RFLAGS:
            case ZYDIS_REGISTER_IP: case ZYDIS_REGISTER_EIP: case ZYDIS_REGISTER_RIP:
                break;
            default: return false;
            }
        }
    }
    for (unsigned i = 0; i < reference.operand_count_visible; ++i) {
        ZyanU64 a{}, b{};
        const ZyanU64 ip = 0x1400084ff;
        const auto result = ZydisCalcAbsoluteAddress(&reference, &expected[i], ip, &a);
        if (result != ZydisCalcAbsoluteAddress(&actual, &got[i], ip, &b) || (ZYAN_SUCCESS(result) && a != b))
            return false;
    }
    if (dfa::native::visible_data(reference)) {
        reference.operand_count=reference.operand_count_visible;
        return !std::memcmp(&selected,&reference,sizeof(selected)) &&
               !std::memcmp(effect,expected,reference.operand_count*sizeof(*effect));
    }
    ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
    return ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder,data.data(),data.size(),&reference,all)) &&
           !std::memcmp(&selected,&reference,sizeof(selected)) && !std::memcmp(effect,all,sizeof(effect));
}

bool check_live_operands() {
    // An analysis can save an operand from one decode and enter another
    // before using the saved operand. Repeat on independent threads.
    const auto worker=[](bool &passed) {
        const auto &decode=dfa::native::intel_decoder();
        const std::array<std::uint8_t,2> push{0x41,0x57}, pop{0x41,0x5f};
        ZydisDecodedInstruction caller,callee;
        ZydisDecodedOperand before[ZYDIS_MAX_OPERAND_COUNT],inside[ZYDIS_MAX_OPERAND_COUNT];
        for (unsigned i=0;i<128;++i) {
            if (!decode.read_data_selected(push,caller,before)) return;
            const auto instruction=caller;
            const auto operand=before[0];
            if (!decode.read_data_selected(pop,callee,inside) || !decode.read(push,callee,inside)) return;
            if (std::memcmp(&instruction,&caller,sizeof(caller)) || std::memcmp(&operand,before,sizeof(operand))) return;
        }
        passed=true;
    };
    bool first=false,second=false;
    {
        std::jthread a(worker,std::ref(first)),b(worker,std::ref(second));
    }
    return first && second;
}

bool check_decoder_scopes() {
    using dfa::native::DecoderScope;
    const auto decode=[] {
        const std::array<std::uint8_t,3> data{0x48,0x89,0xc8};
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!dfa::native::intel_decoder().read(data,ins,ops) ||
            ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2) return false;
        return ops[0].reg.value==ZYDIS_REGISTER_RAX && ops[1].reg.value==ZYDIS_REGISTER_RCX;
    };
    if (DecoderScope::cache() || !decode()) return false;
    {
        DecoderScope session;
        auto *owner=DecoderScope::cache();
        if (!owner) return false;
        {
            DecoderScope nested;
            if (DecoderScope::cache()!=owner || !decode()) return false;
        }
        for (unsigned iteration=0;iteration!=8;++iteration) {
            std::array<bool,4> ok{};
            {
                std::array<std::jthread,4> workers;
                for (unsigned i=0;i!=workers.size();++i) workers[i]=std::jthread([&,i] {
                    if (DecoderScope::cache()) return;
                    {
                        DecoderScope local;
                        auto *worker=DecoderScope::cache();
                        if (!worker || worker==owner || !decode()) return;
                        DecoderScope inner;
                        if (DecoderScope::cache()!=worker || !decode()) return;
                    }
                    ok[i]=!DecoderScope::cache() && decode();
                });
            }
            for (auto result:ok) if (!result) return false;
            if (DecoderScope::cache()!=owner || !decode()) return false;
        }
    }
    return !DecoderScope::cache() && decode();
}

bool check_hex_format() {
    ZydisDecoder decoder;
    ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
    for (bool uppercase : {false, true}) for (bool leading : {false, true}) for (unsigned padding : {0u, 2u, 8u, 20u}) {
        ZydisFormatter fmt;
        ZydisFormatterInit(&fmt, ZYDIS_FORMATTER_STYLE_INTEL);
        ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_IMM_SIGNEDNESS, ZYDIS_SIGNEDNESS_UNSIGNED);
        ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_IMM_PADDING, padding);
        ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_HEX_PREFIX, 0);
        ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_HEX_UPPERCASE, uppercase);
        ZydisFormatterSetProperty(&fmt, ZYDIS_FORMATTER_PROP_HEX_FORCE_LEADING_NUMBER, leading);
        for (unsigned shift = 0; shift < 64; shift += 4) for (auto top : {0u, 1u, 9u, 10u, 15u}) {
            const auto value = (std::uint64_t(top) << shift) | ((UINT64_C(1) << shift) - 1);
            std::array<std::uint8_t, 10> bytes{0x48, 0xb8};
            for (unsigned i = 0; i < 8; ++i)
                bytes[i + 2] = static_cast<std::uint8_t>(value >> (i * 8));
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder, bytes.data(), bytes.size(), &ins, ops))) return false;
            char digits[16];
            const auto end = std::to_chars(digits, digits + sizeof(digits), value, 16).ptr;
            std::string expected(digits, end);
            if (leading && padding < expected.size() && expected.front() >= 'a') expected.insert(0, 1, '0');
            if (padding > expected.size()) expected.insert(0, padding - expected.size(), '0');
            if (uppercase) for (auto &c : expected) if (c >= 'a') c = static_cast<char>(c - 'a' + 'A');
            char out[64];
            if (!ZYAN_SUCCESS(ZydisFormatterFormatOperand(&fmt, &ins, &ops[1], out, sizeof(out), 0, nullptr)) ||
                expected != out) {
                std::fprintf(stderr, "hex format %llx padding %u: expected %s, got %s\n",
                             static_cast<unsigned long long>(value), padding, expected.c_str(), out);
                return false;
            }
        }
    }
    return true;
}
}

int main() {
    if (!check_hex_format() || !check_live_operands() || !check_decoder_scopes()) return 1;
    // Reuse one cache across prefixes, decoder modes, truncations and colliding keys.
    auto cache = std::make_unique<ZydisVisibleCache>();
    const std::vector<std::vector<std::uint8_t>> forms{
        {0x50}, {0x41,0x57}, {0x41,0x5f}, {0x66,0x50}, {0x66,0x59}, {0xc3}, {0xc2,8,0},
        {0x64,0x48,0x8b,0x04,0x4d,1,2,3,4}, {0x48,0x8b,0x04,0x4d,4,3,2,1},
        {0x48,0xf7,0xe9}, {0x48,0x0f,0xaf,0xd1}, {0x48,0x6b,0xca,0x02},
        {0x48,0xd3,0xe2}, {0x48,0x99}, {0x9f}, {0xe2,0xfe}, {0xe3,0xfe}, {0xf3,0xa4},
        {0xd1,0xe2}, {0xd3,0xfa}, {0xc1,0xea,0x1f}, {0xd0,0xc0}, {0xc0,0x0a,0x05},
        {0x0f,0xa4,0xd0,0x08}, {0x0f,0xad,0xd0}, {0x0f,0xbc,0xd1}, {0x0f,0xbd,0x03},
        {0xf3,0x0f,0xbc,0xd1}, {0xf3,0x0f,0xbd,0xd1}, {0xf3,0x0f,0xb8,0xd1},
        {0x0f,0x45,0xd6}, {0x0f,0x94,0xc0}, {0x66,0x0f,0x2e,0xda}, {0x0f,0xab,0x04,0x24},
        {0x48,0x83,0x44,0x8d,0x81,0xf9}, {0x48,0x83,0x44,0x8d,0x7e,0x02},
        {0x4c,0x8b,0x0d,0x01,0x00,0x00,0x80}, {0x4c,0x8b,0x0d,0xf0,0xff,0xff,0x7f},
        {0x48,0xc7,0x05,1,2,3,4,5,6,7,8}, {0x48,0xc7,0x05,0xff,0xfc,0xfb,0xfa,0xfe,0xfd,0xfc,0xfb},
        {0x48,0xb8,1,2,3,4,5,6,7,8}, {0x48,0xb8,8,7,6,5,4,3,2,1},
        {0xe8,0,0,0,0x80}, {0xe8,0xff,0xff,0xff,0x7f}, {0x74,0x80}, {0x74,0x7f},
        {0x88,0xe0}, {0x40,0x88,0xe0}, {0x40,0x41,0x88,0xe0}, {0xf0,0x48,0x01,0x08},
        {0x67,0x8b,0x05,1,2,3,4}, {0xc7,0xf8,1,2,3,4}, {0xc6,0xf8,0xef},
        {0x0f,0x0f,0xc1,0xbf}, {0xc5,0xf8,0x77}, {0x62,0xf1,0x7c,0x48,0x58,0xc1},
        {0x0f,0x85,1,2,3,4}, {0x0f,0x85,0xff,0xff,0xff,0xff},
        {0xf3,0x44,0x0f,0x10,0x41,0x10}, {0xf3,0x44,0x0f,0x10,0x41,0xf0},
        {0x66,0x0f,0x38,0x00,0xc1}, {0x66,0x0f,0x3a,0x0f,0xc1,0x0a},
        {0x66,0x0f,0x3a,0x0f,0x41,0x10,0x03}, {0x66,0x0f,0x3a,0x0f,0x41,0xf0,0x03},
        {0x66,0x0f,0x3a,0x0f,0x41,0xf0,0x07}, {0x66,0x0f,0x3a,0x0f,0x41,0x10,0x03},
        {0xc5,0xf8,0x10,0x41,0x10}, {0xc5,0xf8,0x10,0x41,0xf0},
        {0x62,0xf1,0x7c,0x48,0x58,0x40,0x02}, {0x62,0xf1,0x7c,0x48,0x58,0x40,0xfe},
        {0x62,0xf1,0x7c,0x58,0x58,0x40,0x02}, {0x62,0xf1,0x7c,0x58,0x58,0x40,0xfe},
        {0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x66,0x90,0x90}
    };
    const std::array modes{ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_MACHINE_MODE_LEGACY_32, ZYDIS_MACHINE_MODE_LEGACY_16};
    const std::array widths{ZYDIS_STACK_WIDTH_64, ZYDIS_STACK_WIDTH_32, ZYDIS_STACK_WIDTH_16};
    std::uint32_t state = 119221;
    for (std::size_t mode = 0; mode < modes.size(); ++mode) {
        ZydisDecoder decoder;
        ZydisDecoderInit(&decoder, modes[mode], widths[mode]);
        for (bool amd : {false, true}) {
            ZydisDecoderEnableMode(&decoder, ZYDIS_DECODER_MODE_AMD_BRANCHES, amd);
            for (const auto &form : forms) {
                // Warm the template before checking a shorter input.
                for (std::size_t n = form.size() + 1; n-- > 0;)
                    if (!same_decode(decoder, *cache, std::span(form).first(n))) {
                        std::fprintf(stderr, "visible decode mismatch, mode %zu opcode %02x length %zu\n", mode, form[0], n);
                        return 1;
                    }
            }
            for (unsigned i = 0; i != 32768; ++i) {
                std::array<std::uint8_t, 15> bytes;
                for (auto &byte : bytes) {
                    state = 1664525u * state + 1013904223u;
                    byte = static_cast<std::uint8_t>(state >> 24);
                }
                if (!same_decode(decoder, *cache, std::span(bytes).first(1 + i % bytes.size()))) {
                    std::fprintf(stderr, "visible decode mismatch, mode %zu sample %u\n", mode, i);
                    return 1;
                }
            }
        }
    }
    return 0;
}
