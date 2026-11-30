#include "native_local.hpp"
#include "native_xref_step.hpp"
extern "C" {
#include "Zydis.h"
}
#include <array>


namespace dfa::native {
namespace {
struct Instruction {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT];
};
struct Decoder {
    ZydisDecoder decoder;
    ZydisFormatter formatter;
    Decoder() {
        ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
        ZydisFormatterInit(&formatter, ZYDIS_FORMATTER_STYLE_INTEL);
    }
    bool read(const Image &image, std::uint32_t ip, Instruction &out) const {
        auto bytes = image.at(ip, true);
        return !bytes.empty() &&
               ZYAN_SUCCESS(ZydisDecoderDecodeFull(&decoder, bytes.data(), bytes.size(), &out.ins, out.op));
    }
    std::string format(const Instruction &i, std::uint64_t va) const {
        std::array<char, 256> buf{};
        if (!ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&formatter, &i.ins, i.op, i.ins.operand_count_visible,
                                                          buf.data(), buf.size(), va, nullptr)))
            return "(unformatted)";
        return buf.data();
    }
};
ZydisRegister gpr(std::string_view name) {
    for (unsigned i = ZYDIS_REGISTER_AL; i <= ZYDIS_REGISTER_R15; ++i) {
        const auto r = static_cast<ZydisRegister>(i);
        const char *text = ZydisRegisterGetString(r);
        if (text && name == text)
            return r;
    }
    return ZYDIS_REGISTER_NONE;
}
std::string_view predicate(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_JZ:
        return "ZF = 1";
    case ZYDIS_MNEMONIC_JNZ:
        return "ZF = 0";
    case ZYDIS_MNEMONIC_JS:
        return "SF = 1";
    case ZYDIS_MNEMONIC_JNS:
        return "SF = 0";
    case ZYDIS_MNEMONIC_JB:
        return "CF = 1";
    case ZYDIS_MNEMONIC_JNB:
        return "CF = 0";
    case ZYDIS_MNEMONIC_JBE:
        return "CF = 1 or ZF = 1";
    case ZYDIS_MNEMONIC_JNBE:
        return "CF = 0 and ZF = 0";
    case ZYDIS_MNEMONIC_JL:
        return "SF != OF";
    case ZYDIS_MNEMONIC_JNL:
        return "SF = OF";
    case ZYDIS_MNEMONIC_JLE:
        return "ZF = 1 or SF != OF";
    case ZYDIS_MNEMONIC_JNLE:
        return "ZF = 0 and SF = OF";
    case ZYDIS_MNEMONIC_JO:
        return "OF = 1";
    case ZYDIS_MNEMONIC_JNO:
        return "OF = 0";
    case ZYDIS_MNEMONIC_JP:
        return "PF = 1";
    case ZYDIS_MNEMONIC_JNP:
        return "PF = 0";
    default:
        return {};
    }
}
} // namespace

NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path, bool reaches_entry) {
    NativeAnswer out;
    static const Decoder decoder;
    Instruction current;
    if (!decoder.read(image, use, current)) {
        out.error = "invalid instruction at query address";
        return out;
    }
    // Keep a bounded fall-through history. A call, branch, or invalid instruction
    // ends provenance; a write on this path is never claimed as the unique source.
    if (mode == NativeMode::Branch && current.ins.meta.category != ZYDIS_CATEGORY_COND_BR) {
        out.error = "address is not a conditional branch";
        return out;
    }
    auto wanted = mode == NativeMode::Origin ? gpr(reg) : ZYDIS_REGISTER_NONE;
    if (mode == NativeMode::Origin && wanted == ZYDIS_REGISTER_NONE) {
        out.error = "expected a lowercase x86 general-purpose register";
        return out;
    }
    std::array<std::uint32_t, 128> history;
    unsigned seen = 0;
    auto ip = begin;
    if (path) {
        const auto tail=path->last(std::min(path->size(),history.size()));
        std::copy(tail.begin(),tail.end(),history.begin());
        seen=static_cast<unsigned>(tail.size());
        ip=use;
    }
    while (ip < use && use - begin <= 65536) {
        auto bytes = image.at(ip, true);
        const auto step = bytes.size() >= 15 ? xref::common_step(bytes.first<15>()) : xref::Step{};
        auto length = step.length;
        bool stop = step.kind == xref::Return || step.kind == xref::Jump;
        bool boundary = step.kind == xref::Call || step.kind == xref::Conditional;
        if (!length) {
            ZydisDecodedInstruction ins;
            if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder.decoder, nullptr, bytes.data(),
                                                                             bytes.size(), &ins)))
                break;
            length = ins.length;
            const auto category = ins.meta.category;
            stop = category == ZYDIS_CATEGORY_RET || category == ZYDIS_CATEGORY_UNCOND_BR ||
                   ins.mnemonic == ZYDIS_MNEMONIC_UD2 || ins.mnemonic == ZYDIS_MNEMONIC_INT3;
            boundary = category == ZYDIS_CATEGORY_CALL || category == ZYDIS_CATEGORY_COND_BR;
        }
        if (stop || length > use - ip)
            break;
        if (boundary)
            seen = 0;
        else {
            history[seen % history.size()] = ip;
            ++seen;
        }
        ip += length;
    }
    if (ip != use)
        seen = 0;
    if (mode == NativeMode::Branch) {
        const auto pred = predicate(current.ins.mnemonic);
        auto text = decoder.format(current, image.pe.image_base + use);
        if (!pred.empty())
            text += "  (taken when " + std::string(pred) + ")";
        out.lines.push_back({use, std::move(text)});
        // Report the comparison at its original address even if a later MOV
        // changed an operand. Only the flags tested by this jump must survive.
        const auto required = current.ins.cpu_flags ? current.ins.cpu_flags->tested : 0u;
        for (unsigned back = 0; !pred.empty() && required && back < std::min<std::size_t>(seen, history.size()); ++back) {
            const auto previous = history[(seen - 1 - back) % history.size()];
            Instruction item;
            if (!decoder.read(image, previous, item)) break;
            const auto &ins = item.ins;
            if (ins.cpu_flags) {
                const auto &flags = *ins.cpu_flags;
                const auto writes = flags.modified | flags.set_0 | flags.set_1 | flags.undefined;
                if (writes & required) {
                    if ((ins.mnemonic == ZYDIS_MNEMONIC_TEST || ins.mnemonic == ZYDIS_MNEMONIC_CMP) &&
                        (writes & required) == required && !(flags.undefined & required)) {
                        if (limit > 1) out.lines.push_back({previous, decoder.format(item, image.pe.image_base + previous)});
                        else out.limited = true;
                        out.scope = "flag producer on the local fall-through path";
                    }
                    break;
                }
            }
            // Forward traversal has already cut calls and branches. Cross
            // ordinary user-mode operations only; an opaque transition ends proof.
            const auto category = ins.meta.category;
            if (ins.mnemonic != ZYDIS_MNEMONIC_LEA && category != ZYDIS_CATEGORY_DATAXFER &&
                category != ZYDIS_CATEGORY_CMOV && category != ZYDIS_CATEGORY_SETCC &&
                category != ZYDIS_CATEGORY_BINARY && category != ZYDIS_CATEGORY_LOGICAL &&
                category != ZYDIS_CATEGORY_NOP && category != ZYDIS_CATEGORY_WIDENOP &&
                category != ZYDIS_CATEGORY_SHIFT && category != ZYDIS_CATEGORY_ROTATE &&
                category != ZYDIS_CATEGORY_PUSH && category != ZYDIS_CATEGORY_POP) break;
        }
        return out;
    }
    out.scope = path ? "known predecessor path" : "local fall-through definitions only";
    for (unsigned nback = 0; nback < std::min<std::size_t>(seen, history.size()); ++nback) {
        const auto previous = history[(seen - 1 - nback) % history.size()];
        Instruction item;
        if (!decoder.read(image, previous, item))
            break;
        const auto parent = ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, wanted);
        if (item.ins.meta.category == ZYDIS_CATEGORY_CALL) {
            if (parent == ZYDIS_REGISTER_RBX || parent == ZYDIS_REGISTER_RBP || parent == ZYDIS_REGISTER_RDI ||
                parent == ZYDIS_REGISTER_RSI || (parent >= ZYDIS_REGISTER_R12 && parent <= ZYDIS_REGISTER_R15)) continue;
            if (parent == ZYDIS_REGISTER_RAX) {
                if (out.lines.size() == limit) out.limited=true;
                else out.lines.push_back({previous,decoder.format(item,image.pe.image_base+previous)+" (Win64 return register)"});
            } else out.scope += "; volatile register across call, earlier source unresolved";
            return out;
        }
        if (item.ins.meta.category == ZYDIS_CATEGORY_SYSCALL || item.ins.meta.category == ZYDIS_CATEGORY_SYSRET ||
            item.ins.meta.category == ZYDIS_CATEGORY_INTERRUPT || item.ins.meta.category == ZYDIS_CATEGORY_SYSTEM) {
            out.scope += "; opaque transfer, earlier source unresolved";
            return out;
        }
        for (unsigned n = 0; n < item.ins.operand_count; ++n) {
            const auto &op = item.op[n];
            if (op.type != ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, op.reg.value) != parent)
                continue;
            const auto width = ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64, wanted);
            if (width == 8 && op.size == 8 && op.reg.value != wanted)
                continue;
            if (out.lines.size() == limit) {
                out.limited = true;
                return out;
            }
            auto text = decoder.format(item, image.pe.image_base + previous);
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE)
                text += " (conditional write)";
            else if (op.size < width && op.size != 32)
                text += " (partial register write)";
            out.lines.push_back({previous, std::move(text)});
            if (n == 0 && item.ins.mnemonic == ZYDIS_MNEMONIC_MOV && item.ins.operand_count_visible == 2 &&
                item.op[1].type == ZYDIS_OPERAND_TYPE_REGISTER && wanted == op.reg.value) {
                wanted = item.op[1].reg.value;
                break;
            }
            return out;
        }
    }
    if (reaches_entry) {
        const auto root=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,wanted);
        constexpr std::array args{ZYDIS_REGISTER_RCX, ZYDIS_REGISTER_RDX, ZYDIS_REGISTER_R8, ZYDIS_REGISTER_R9};
        const auto it=std::find(args.begin(),args.end(),root);
        if (it!=args.end()) {
            const auto text="entry "+std::string(ZydisRegisterGetString(wanted))+" (Win64 arg"+
                            std::to_string(it-args.begin()+1)+")";
            if (out.lines.empty()) out.lines.push_back({begin,text});
            else out.lines.back().text += " ; "+text;
            return out;
        }
    }
    out.scope += "; earlier source unresolved";
    return out;
}
} // namespace dfa::native
