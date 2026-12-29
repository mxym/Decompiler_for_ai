#include "native_xref_step.hpp"
#include "native_xref_linear.hpp"
extern "C" {
#include "Zydis.h"
}
#include <cstdio>

namespace {
using dfa::native::xref::Step;
using enum dfa::native::xref::Kind;

// Check the exact values consumed by the indexer, including signed backwards
// displacements, across ModR/M, SIB, opcode extension and REX combinations.
bool check(const ZydisDecoder &decoder, const std::array<std::uint8_t, 15> &bytes) {
    const dfa::native::xref::TraceOpcode opcode(bytes.data());
    const auto canonical = dfa::native::xref::common_step(bytes);
    if (const auto length = opcode.linear_length(); length && (canonical.length != length || canonical.kind != Linear))
        return false;
    if (const auto effect = opcode.transfer(); effect.length &&
        (canonical.length != effect.length || canonical.kind != effect.kind || canonical.displacement != effect.displacement))
        return false;
    const auto transfer = dfa::native::xref::near_transfer(bytes);
    if (transfer.length) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder, bytes.data(), bytes.size(), &ins, ops)) ||
            ins.length != transfer.length || ins.mnemonic != (transfer.call ? ZYDIS_MNEMONIC_CALL : ZYDIS_MNEMONIC_JMP))
            return false;
        for (unsigned len = 0; len < transfer.length; ++len)
            if (dfa::native::xref::near_transfer(std::span(bytes).first(len)).length) return false;
        return transfer.reg < 0 ? ops[0].type == ZYDIS_OPERAND_TYPE_MEMORY && ops[0].mem.base == ZYDIS_REGISTER_RIP
                                : ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                                  ZydisRegisterGetId(ops[0].reg.value) == transfer.reg;
    }
    auto fast = dfa::native::xref::common_step(bytes);
    if (!fast.length) fast = dfa::native::xref::extra_step(bytes);
    if (!fast.length)
        return true;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
    if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder, bytes.data(), bytes.size(), &ins, operands)))
        return false;
    if (const auto effect = dfa::native::xref::register_step(bytes); effect.length) {
        if (effect.length != ins.length || effect.length > dfa::native::xref::max_register_step) return false;
        for (unsigned len = 0; len < ins.length; ++len)
            if (dfa::native::xref::register_step(std::span(bytes).first(len)).length) return false;
        int destination = -1, copy_from = -1;
        for (unsigned i = 0; i < ins.operand_count; ++i) {
            const auto &op = operands[i];
            if (op.type != ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto reg = ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, op.reg.value);
            if (ZydisRegisterGetClass(reg) == ZYDIS_REGCLASS_GPR64) {
                if (destination >= 0) return false;
                destination = ZydisRegisterGetId(reg);
            }
        }
        if (ins.mnemonic == ZYDIS_MNEMONIC_MOV && operands[0].size == 64 &&
            operands[1].type == ZYDIS_OPERAND_TYPE_REGISTER)
            copy_from = ZydisRegisterGetId(operands[1].reg.value);
        if (effect.destination != destination || effect.copy_from != copy_from) return false;
    }
    Step expected{ins.length};
    if (ins.meta.category == ZYDIS_CATEGORY_RET)
        expected.kind = Return;
    if (ins.mnemonic == ZYDIS_MNEMONIC_INT3 || ins.mnemonic == ZYDIS_MNEMONIC_UD2)
        expected.kind = Trap;
    for (unsigned i = 0; i < ins.operand_count_visible; ++i) {
        const auto &op = operands[i];
        if (op.type == ZYDIS_OPERAND_TYPE_IMMEDIATE && op.imm.is_relative) {
            switch (ins.meta.category) {
            case ZYDIS_CATEGORY_CALL: expected.kind = Call; break;
            case ZYDIS_CATEGORY_UNCOND_BR: expected.kind = Jump; break;
            case ZYDIS_CATEGORY_COND_BR: expected.kind = Conditional; break;
            default: return false;
            }
            expected.displacement = static_cast<std::int32_t>(op.imm.value.s);
        } else if (op.type == ZYDIS_OPERAND_TYPE_MEMORY && op.mem.base == ZYDIS_REGISTER_RIP &&
                   ins.mnemonic != ZYDIS_MNEMONIC_NOP) {
            expected.kind = ins.mnemonic == ZYDIS_MNEMONIC_LEA ? Address : Memory;
            expected.displacement = static_cast<std::int32_t>(op.mem.disp.value);
        } else if (op.type == ZYDIS_OPERAND_TYPE_MEMORY && op.mem.base == ZYDIS_REGISTER_NONE &&
                   op.mem.index == ZYDIS_REGISTER_NONE && ins.mnemonic != ZYDIS_MNEMONIC_NOP) {
            return false; // Absolute addresses must go through the full decoder.
        }
    }
    return fast.kind == expected.kind && fast.length == expected.length && fast.displacement == expected.displacement;
}
} // namespace

bool check_visited_pages();
bool check_xref_pages();
bool check_xref_offsets();
bool check_xref_recovery();
bool check_xref_cache_batch();
bool check_xref_archives();
bool check_switch_prefix();
bool check_xref_source_sets();
bool check_transfer_cache();

int main() {
    if (!check_visited_pages()) { std::fputs("visited page mismatch\n", stderr); return 1; }
    if (!check_xref_pages()) { std::fputs("xref page mismatch\n", stderr); return 1; }
    if (!check_xref_offsets()) { std::fputs("xref source offset mismatch\n", stderr); return 1; }
    if (!check_xref_recovery()) { std::fputs("xref recovery mismatch\n", stderr); return 1; }
    if (!check_switch_prefix()) { std::fputs("switch graph identity mismatch\n", stderr); return 1; }
    if (!check_xref_archives()) { std::fputs("xref region archive mismatch\n", stderr); return 1; }
    if (!check_xref_cache_batch()) { std::fputs("xref cache admission mismatch\n", stderr); return 1; }
    if (!check_xref_source_sets()) { std::fputs("xref source replay mismatch\n", stderr); return 1; }
    if (!check_transfer_cache()) { std::fputs("local transfer cache mismatch\n", stderr); return 1; }
    ZydisDecoder decoder;
    ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
    std::array<std::uint8_t, 15> bytes{};
    // Cover the scalar/SSE prefix, REX and SIB interactions, including
    // encodings deliberately left to the full decoder and displacement-only SIBs.
    for (unsigned legacy : {0u, 0x66u, 0xf2u, 0xf3u})
        for (unsigned rex : {0u, 0x40u, 0x42u, 0x48u, 0x4fu})
            for (unsigned op : {0x10bu,0x110u,0x111u,0x128u,0x129u,0x12eu,0x12fu,0x154u,0x155u,0x156u,
                                0x157u,0x158u,0x159u,0x15cu,0x15du,0x15eu,0x15fu,0x16fu,0x17fu,0x1efu,0x1feu,
                                0x69u,0x6bu,0x83u,0x89u,0x8bu,0x85u,0x39u,0x3bu,
                                0xb0u,0xb7u,0xc7u,0xccu,0xfeu,0xffu})
                for (unsigned mr=0;mr<256;++mr)
                    for (unsigned sib : {0u,0x25u,0xa5u,0xffu}) {
                        bytes.fill(0xa5);
                        unsigned pos=0;
                        if (legacy) bytes[pos++]=static_cast<std::uint8_t>(legacy);
                        if (rex) bytes[pos++]=static_cast<std::uint8_t>(rex);
                        if (op>255) bytes[pos++]=0x0f;
                        bytes[pos++]=static_cast<std::uint8_t>(op);
                        bytes[pos++]=static_cast<std::uint8_t>(mr);
                        bytes[pos]=static_cast<std::uint8_t>(sib);
                        if (!check(decoder,bytes)) {
                            std::fprintf(stderr,"opcode %x prefixes %x %x modrm %x sib %x\n",op,legacy,rex,mr,sib);
                            return 1;
                        }
                    }
    for (unsigned prefix = 0; prefix <= 16; ++prefix) {
        const unsigned start = prefix ? 1u : 0u;
        for (unsigned opcode = 0; opcode < 256; ++opcode) {
            if (dfa::native::xref::detail::escaped_forms[opcode] == dfa::native::xref::detail::Form::Other) continue;
            for (unsigned mr = 0; mr < 256; ++mr) {
                for (unsigned sib : {0u, 0x25u, 0x85u, 0xffu}) {
                    bytes.fill(0xa5);
                    if (prefix) bytes[0] = static_cast<std::uint8_t>(0x40 + prefix - 1);
                    bytes[start] = 0x0f;
                    bytes[start + 1] = static_cast<std::uint8_t>(opcode);
                    bytes[start + 2] = static_cast<std::uint8_t>(mr);
                    bytes[start + 3] = static_cast<std::uint8_t>(sib);
                    if (!check(decoder, bytes)) {
                        std::fprintf(stderr, "escaped opcode %x modrm %x prefix %u sib %x\n", opcode, mr, prefix, sib);
                        return 1;
                    }
                }
            }
        }
        for (unsigned opcode = 0; opcode < 256; ++opcode) {
            for (unsigned modrm = 0; modrm < 256; ++modrm) {
                for (unsigned sib : {0x00u, 0x25u, 0x85u, 0xffu}) {
                    bytes.fill(static_cast<std::uint8_t>(modrm ^ 0xa5));
                    bytes[0] = static_cast<std::uint8_t>(0x40 + prefix - 1);
                    bytes[start] = static_cast<std::uint8_t>(opcode);
                    bytes[start + 1] = static_cast<std::uint8_t>(modrm);
                    bytes[start + 2] = static_cast<std::uint8_t>(sib);
                    if (!check(decoder, bytes)) {
                        for (auto byte : bytes)
                            std::fprintf(stderr, "%02x ", static_cast<unsigned>(byte));
                        std::fputc('\n', stderr);
                        return 1;
                    }
                }
            }
        }
    }
    std::puts("PASS");
}
