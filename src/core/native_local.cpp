#include "native_local.hpp"
#include "native_decode.hpp"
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

ZydisRegister parent(ZydisRegister reg) {
    return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
}
bool writes(const ZydisDecodedOperand &op,ZydisRegister root) {
    return op.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(op.reg.value)==root &&
           (op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE);
}
bool opaque(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_SYSCALL: case ZYDIS_CATEGORY_SYSRET: case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSTEM: case ZYDIS_CATEGORY_UINTR: case ZYDIS_CATEGORY_VTX: case ZYDIS_CATEGORY_SGX:
        return true;
    default: return ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                    ins.mnemonic==ZYDIS_MNEMONIC_XABORT;
    }
}
// Only the flags read by this consumer have to survive. Keep the original
// producer address when an intervening MOV has since changed its operands.
std::optional<NativeLine> flag_producer(const Decoder &decoder,const Image &image,
                                        const ZydisDecodedInstruction &consumer,
                                        std::span<const std::uint32_t> history,unsigned seen) {
    const auto required=consumer.cpu_flags ? consumer.cpu_flags->tested : 0u;
    for (unsigned back=0;required && back<std::min<std::size_t>(seen,history.size());++back) {
        const auto ip=history[(seen-1-back)%history.size()];
        Instruction item;
        if (!decoder.read(image,ip,item)) break;
        const auto &ins=item.ins;
        if (ins.cpu_flags) {
            const auto &flags=*ins.cpu_flags;
            const auto changed=flags.modified|flags.set_0|flags.set_1|flags.undefined;
            if (changed & required) {
                const bool result_flags=!(required & ~(ZYDIS_CPUFLAG_ZF|ZYDIS_CPUFLAG_SF)) &&
                                        result_sets_zero_sign(ins,item.op);
                if ((ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP || result_flags) &&
                    (changed & required)==required && !(flags.undefined & required))
                    return NativeLine{ip,decoder.format(item,image.pe.image_base+ip)};
                break;
            }
        }
        const auto category=ins.meta.category;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && category!=ZYDIS_CATEGORY_DATAXFER &&
            category!=ZYDIS_CATEGORY_CMOV && category!=ZYDIS_CATEGORY_SETCC &&
            category!=ZYDIS_CATEGORY_BINARY && category!=ZYDIS_CATEGORY_LOGICAL &&
            category!=ZYDIS_CATEGORY_NOP && category!=ZYDIS_CATEGORY_WIDENOP &&
            category!=ZYDIS_CATEGORY_SHIFT && category!=ZYDIS_CATEGORY_ROTATE &&
            category!=ZYDIS_CATEGORY_PUSH && category!=ZYDIS_CATEGORY_POP) break;
    }
    return {};
}
bool call_preserves(const Decoder &decoder,const Image &image,std::uint32_t ip,const Instruction &call,
                    ZydisRegister root) {
    if (opaque(call.ins)) return false;
    if (win64_nonvolatile_gpr(root)) return true;
    if (root==ZYDIS_REGISTER_RSP || !call.ins.raw.imm[0].is_relative) return false;
    const auto target=std::int64_t(ip)+call.ins.length+call.ins.raw.imm[0].value.s;
    if (target<0 || target>=image.pe.image_size) return false;
    const auto start=static_cast<std::uint32_t>(target);
    const auto fn=image.function_range(start);
    if (fn && fn->first!=start) return false;
    const auto length=std::min<std::size_t>(image.at(start,true).size(),256);
    const auto bound=fn ? std::min<std::size_t>(length,fn->second-start) : image.inferred_length(start,length);
    if (!image.contiguous_code(start,bound)) return false;
    // Whole-program optimization sometimes keeps a volatile argument live
    // across a private leaf. Prove its returning path and every register write.
    for (unsigned off=0, n=0;off<bound && n<48;++n) {
        Instruction op;
        if (!decoder.read(image,start+off,op) || op.ins.length>bound-off || opaque(op.ins)) return false;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET)
            return op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && !op.ins.operand_count_visible;
        switch (op.ins.meta.category) {
        case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_LOGICAL:
        case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_CMOV:
        case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_WIDENOP: break;
        default:
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA && op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64) return false;
        }
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (writes(v,root) || writes(v,ZYDIS_REGISTER_RSP) ||
                (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))) return false;
        }
        off+=op.ins.length;
    }
    return false;
}

void select_sources(NativeAnswer &out,const Decoder &decoder,const Image &image,const Instruction &item,
                    std::uint32_t entry,std::uint32_t ip,std::span<const std::uint32_t> prior,
                    bool reaches_entry,unsigned limit,OriginScan *origin) {
    const auto &src=item.op[1], &dst=item.op[0];
    auto append=[&](NativeLine row) {
        if (out.lines.size()<limit) out.lines.push_back(std::move(row));
        else out.limited=true;
    };
    bool incomplete=false;
    auto input=[&](std::string_view label,ZydisRegister r) {
        const auto name=ZydisRegisterGetString(r);
        OriginScan arm;
        arm.expand_select=false;
        auto value=local_query(image,NativeMode::Origin,entry,ip,name,limit,prior,reaches_entry,&arm);
        incomplete|=arm.uncertain || !arm.pending.empty() || !value.error.empty();
        if (value.lines.empty()) append({ip,std::string(label)+name+" (source unresolved)"});
        for (auto &row : value.lines) {
            row.text.insert(0,label);
            append(std::move(row));
        }
        out.limited|=value.limited;
    };
    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) {
        input("both: ",dst.reg.value);
    } else {
        if (auto flags=flag_producer(decoder,image,item.ins,prior,static_cast<unsigned>(prior.size()))) {
            flags->text.insert(0,"flags: ");
            append(std::move(*flags));
        }
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) input("if true: ",src.reg.value);
        else {
            std::array<char,192> text{};
            if (ZYAN_SUCCESS(ZydisFormatterFormatOperand(&decoder.formatter,&item.ins,&src,text.data(),text.size(),
                                                         image.pe.image_base+ip,nullptr)))
                append({ip,"if true: "+std::string(text.data())});
            else incomplete=true;
        }
        input("if false: ",dst.reg.value);
    }
    if (incomplete) {
        if (origin) origin->uncertain=true;
        out.scope+="; additional sources unresolved";
    }
}
} // namespace

LoopEffect loop_register_effect(const Image &image,std::span<const std::uint32_t> path,std::string_view reg) {
    static const Decoder decoder;
    const auto wanted=gpr(reg), root=parent(wanted);
    const auto width=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
    if (root==ZYDIS_REGISTER_RSP || (width!=32 && width!=64)) return {};
    LoopEffect effect{true,{}};
    for (auto ip : path) {
        Instruction op;
        if (!decoder.read(image,ip,op) || opaque(op.ins)) return {};
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (root==ZYDIS_REGISTER_RAX || !call_preserves(decoder,image,ip,op,root)) return {};
            continue;
        }
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            if (!writes(op.op[i],root)) continue;
            if (i || effect.update || op.op[0].reg.value!=wanted ||
                op.op[0].actions & ZYDIS_OPERAND_ACTION_CONDWRITE) return {};
            const auto m=op.ins.mnemonic;
            std::int64_t stride;
            std::string expr(reg);
            if ((m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SHL) && op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto count=op.op[1].imm.value.u & (width==64 ? 63 : 31);
                expr+=(m==ZYDIS_MNEMONIC_SHR ? " >>= " : " <<= ")+std::to_string(count);
            } else {
                if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) stride=m==ZYDIS_MNEMONIC_INC ? 1 : -1;
                else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    stride=static_cast<std::int32_t>(op.op[1].imm.value.u);
                    if (m==ZYDIS_MNEMONIC_SUB) stride=-stride;
                } else if (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width>=width &&
                           op.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY && parent(op.op[1].mem.base)==root &&
                           op.op[1].mem.index==ZYDIS_REGISTER_NONE) stride=op.op[1].mem.disp.value;
                else return {};
                expr+=(stride<0 ? " -= " : " += ")+std::to_string(stride<0 ? -stride : stride);
            }
            effect.update=NativeLine{ip,std::move(expr)};
        }
    }
    return effect;
}

NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path, bool reaches_entry,OriginScan *origin) {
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
        reaches_entry=reaches_entry && tail.size()==path->size();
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
        if (!pred.empty()) {
            if (auto flags=flag_producer(decoder,image,current.ins,history,seen)) {
                if (limit>1) out.lines.push_back(std::move(*flags));
                else out.limited=true;
                out.scope="flag producer on the local fall-through path";
            }
        }
        return out;
    }
    out.scope = path ? "known predecessor path" : "local fall-through definitions only";
    for (unsigned nback = 0; nback < std::min<std::size_t>(seen, history.size()); ++nback) {
        const auto previous = history[(seen - 1 - nback) % history.size()];
        Instruction item;
        if (!decoder.read(image, previous, item)) {
            if (origin) origin->uncertain=true;
            out.scope+="; earlier source unresolved";
            return out;
        }
        const auto parent = ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, wanted);
        if (item.ins.meta.category == ZYDIS_CATEGORY_CALL) {
            if (parent!=ZYDIS_REGISTER_RAX && call_preserves(decoder,image,previous,item,parent)) continue;
            if (parent == ZYDIS_REGISTER_RAX) {
                if (out.lines.size() == limit) out.limited=true;
                else out.lines.push_back({previous,decoder.format(item,image.pe.image_base+previous)+" (Win64 return register)"});
            } else {
                if (origin) origin->uncertain=true;
                out.scope += "; volatile register across call, earlier source unresolved";
            }
            return out;
        }
        if (opaque(item.ins)) {
            if (origin) origin->uncertain=true;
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
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE || (op.size<width && op.size!=32)) {
                if ((!origin || (!origin->first_write_only && origin->expand_select)) && n==0 &&
                    item.ins.meta.category==ZYDIS_CATEGORY_CMOV && item.ins.operand_count_visible==2 &&
                    (op.size==32 || op.size==64) && (op.size==width || (width==64 && op.size==32)) &&
                    (item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER || item.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY)) {
                    std::array<std::uint32_t,128> prior;
                    const auto available=std::min<std::size_t>(seen,history.size());
                    const auto count=available-1-nback;
                    for (std::size_t i=0;i<count;++i) prior[i]=history[(seen-available+i)%history.size()];
                    select_sources(out,decoder,image,item,begin,previous,std::span(prior).first(count),
                                   reaches_entry && seen==available,limit,origin);
                } else {
                    if (origin) origin->uncertain=true;
                    out.scope+="; additional sources unresolved";
                }
                return out;
            }
            if (origin && origin->first_write_only) return out;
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
    if (origin) origin->pending=ZydisRegisterGetString(wanted);
    out.scope += "; earlier source unresolved";
    return out;
}
} // namespace dfa::native
