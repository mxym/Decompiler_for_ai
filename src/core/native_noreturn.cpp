#include "native_noreturn.hpp"
#include "native_decode.hpp"
#include "native_xref_step.hpp"
#include <cstring>

namespace dfa::native {
bool NoReturnCalls::through_slot(std::uint32_t ip, bool jump) const {
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(ip,true),ins,ops) ||
        ins.mnemonic!=(jump ? ZYDIS_MNEMONIC_JMP : ZYDIS_MNEMONIC_CALL)) return false;
    const auto &v=ops[0];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=64 || v.mem.base!=ZYDIS_REGISTER_RIP ||
        v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS) return false;
    const auto slot=std::int64_t(ip)+ins.length+v.mem.disp.value;
    return slot>=0 && slot<image.pe.image_size &&
           std::binary_search(slots->begin(),slots->end(),static_cast<std::uint32_t>(slot));
}

bool NoReturnCalls::thunk(std::uint32_t target) const {
    for (unsigned i=0;i<5;++i) {
        const auto bytes=image.at(target,true);
        if (bytes.empty()) return false;
        if (bytes[0]==0xff || (bytes.size()>=2 && (bytes[0]&0xf0)==0x40 && bytes[1]==0xff))
            return through_slot(target,true);
        if (bytes.size()>=4 && std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4)==0) { target+=4; continue; }
        if (bytes[0]!=0xeb && bytes[0]!=0xe9) return false;
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(bytes,ins,nullptr) || !ins.raw.imm[0].is_relative) return false;
        const auto next=std::int64_t(target)+ins.length+ins.raw.imm[0].value.s;
        if (next<0 || next>=image.pe.image_size) return false;
        target=static_cast<std::uint32_t>(next);
    }
    return false;
}

bool NoReturnCalls::wrapper(std::uint32_t entry, unsigned depth) const {
    auto bytes=image.at(entry,true);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),512));
    if (!image.contiguous_code(entry,bytes.size())) return false;
    // Ordinary returning functions usually end the probe in their first
    // basic block. Consult .pdata only when there is a possible exit to prove.
    bool checked=false;
    std::optional<std::pair<std::uint32_t,std::uint32_t>> range;
    auto fits=[&](std::uint32_t after) {
        if (!checked) { range=image.function_range(entry); checked=true; }
        return !range || (range->first==entry && after<=range->second);
    };
    auto ip=entry;
    for (unsigned i=0; i<96 && !bytes.empty(); ++i) {
        unsigned length=0;
        bool jump=false,call=false,relative=false;
        std::int64_t displacement=0;
        if (bytes.size()>=15) {
            const auto step=xref::common_step(bytes.first<15>());
            length=step.length;
            if (length) {
                if (step.kind==xref::Return || step.kind==xref::Conditional) return false;
                jump=step.kind==xref::Jump;
                call=step.kind==xref::Call;
                relative=call || jump;
                displacement=step.displacement;
            }
        }
        if (!length) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(bytes,ins,nullptr)) return false;
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET ||
                cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
                undefined_opcode(ins.mnemonic)) return false;
            length=ins.length;
            jump=cat==ZYDIS_CATEGORY_UNCOND_BR;
            call=cat==ZYDIS_CATEGORY_CALL;
            relative=ins.raw.imm[0].is_relative;
            displacement=ins.raw.imm[0].value.s;
        }
        const auto after=ip+length;
        bytes=bytes.subspan(length);
        if (call || jump) {
            if (!relative) {
                if (through_slot(ip,jump)) return fits(after);
            } else {
                const auto dest=std::int64_t(after)+displacement;
                if (dest>=0 && dest<image.pe.image_size) {
                    const auto target=static_cast<std::uint32_t>(dest);
                    if (thunk(target)) return fits(after);
                    bool tail=jump;
                    if (!tail && (bytes.empty() || bytes[0]==0x90 || bytes[0]==0xcc)) {
                        if (!fits(after)) return false;
                        if (range && range->second-after<=bytes.size() && range->second-after<=8) {
                            const auto padding=bytes.first(range->second-after);
                            tail=std::all_of(padding.begin(),padding.end(),[](auto b){return b==0x90 || b==0xcc;});
                        }
                    }
                    if (tail && depth && target!=entry && wrapper(target,depth-1)) return fits(after);
                }
            }
            if (jump) return false;
        }
        ip=after;
    }
    return false;
}

bool NoReturnCalls::stops(std::uint32_t ip, std::optional<std::uint32_t> direct) {
    if (!slots) slots=&image.nonreturning_imports();
    if (slots->empty()) return false;
    if (!direct) return through_slot(ip,false);
    const auto key=(*direct ^ (*direct >> 12))*2654435761u;
    auto &saved=global.empty() ? recent[key>>24] : global[key>>16];
    if (saved.target!=*direct) saved={*direct,thunk(*direct) || wrapper(*direct,3)};
    return saved.stops;
}
} // namespace dfa::native
