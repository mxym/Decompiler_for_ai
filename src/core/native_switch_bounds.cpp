#include "native_switch.hpp"
#include "native_decode.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
constexpr auto unknown_rva=UINT32_MAX;
struct Value {
    std::uint64_t maximum=UINT64_MAX;
    std::uint32_t rva=unknown_rva;
    bool operator==(const Value &) const = default;
};
struct Compare {
    int reg=-1;
    unsigned width=0;
    std::uint64_t limit=0;
    bool operator==(const Compare &) const = default;
};
struct State {
    std::array<Value,16> regs{};
    Compare compare;
    bool merge(const State &other, bool loop_header) {
        bool changed=false;
        for (unsigned i=0;i<regs.size();++i) {
            auto &old=regs[i];
            const auto &added=other.regs[i];
            if (old.maximum<added.maximum) {
                // Widen growing loop counters at the header. A selector still
                // needs its own fresh upper bound before the table load.
                old.maximum=loop_header ? UINT64_MAX : added.maximum;
                changed=true;
            }
            if (old.rva!=unknown_rva && old.rva!=added.rva) { old.rva=unknown_rva; changed=true; }
        }
        if (compare.reg>=0 && compare!=other.compare) { compare={}; changed=true; }
        return changed;
    }
};
int number(ZydisRegister r) {
    const auto parent=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
    return parent>=ZYDIS_REGISTER_RAX && parent<=ZYDIS_REGISTER_R15 ? ZydisRegisterGetId(parent) : -1;
}
int number(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER ? number(v.reg.value) : -1;
}
std::uint64_t mask(unsigned width) { return width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1; }
Value assigned(const State &s,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
               const ZydisDecodedOperand *v) {
    const auto width=v[0].size;
    if (width!=32 && width!=64) return {};
    const auto bits=mask(width);
    const auto dest=number(v[0]),src=number(v[1]);
    Value value{bits};
    const bool imm=v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
    const auto literal=imm ? v[1].imm.value.u & bits : 0;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV:
    case ZYDIS_MNEMONIC_MOVZX:
        if (imm) value.maximum=literal;
        else {
            if (src>=0) value=s.regs[src];
            // A high-byte read does not carry the low-byte source's value.
            if (v[1].size<width) value.maximum=std::min(value.maximum,mask(v[1].size));
        }
        break;
    case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD:
        if (src>=0 && v[1].size<64 && s.regs[src].maximum<(UINT64_C(1)<<(v[1].size-1)))
            value.maximum=s.regs[src].maximum;
        break;
    case ZYDIS_MNEMONIC_LEA: {
        const auto &m=v[1].mem;
        if (v[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || ins.address_width!=64 || m.index!=ZYDIS_REGISTER_NONE) break;
        if (m.base==ZYDIS_REGISTER_RIP) {
            const auto at=std::int64_t(ip)+ins.length+m.disp.value;
            if (width==64 && at>=0 && at<image.pe.image_size) value.rva=static_cast<std::uint32_t>(at);
        } else if (const auto base=number(m.base);base>=0 && m.disp.value>=0) {
            const auto d=static_cast<std::uint64_t>(m.disp.value);
            if (d<=bits && s.regs[base].maximum<=bits-d) value.maximum=s.regs[base].maximum+d;
        }
        break;
    }
    case ZYDIS_MNEMONIC_AND:
        if (imm) value.maximum=std::min(s.regs[dest].maximum,literal);
        break;
    case ZYDIS_MNEMONIC_SHR:
        if (imm) value.maximum=std::min(s.regs[dest].maximum,bits)>>(literal&(width-1));
        break;
    case ZYDIS_MNEMONIC_ADD:
        if (imm && s.regs[dest].maximum<=bits-literal) value.maximum=s.regs[dest].maximum+literal;
        break;
    case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_SUB:
        if (src==dest && v[1].size==width) value.maximum=0;
        break;
    default: break;
    }
    value.maximum=std::min(value.maximum,bits);
    if (width!=64 || (ins.mnemonic==ZYDIS_MNEMONIC_MOVZX && v[1].size<64)) value.rva=unknown_rva;
    return value;
}
void update(State &s,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    if (ins.mnemonic==ZYDIS_MNEMONIC_CMP && ins.operand_count_visible==2 && number(v[0])>=0 &&
        (v[0].size==32 || v[0].size==64) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        s.compare={number(v[0]),v[0].size,v[1].imm.value.u & mask(v[0].size)};
        return;
    }
    if (ins.cpu_flags && (ins.cpu_flags->modified|ins.cpu_flags->set_0|ins.cpu_flags->set_1|ins.cpu_flags->undefined))
        s.compare={};
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        s.compare={};
        if (image.go_code(ip)) { s.regs={}; return; }
        for (unsigned i=0;i<s.regs.size();++i)
            if (!nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i),image.sysv_abi())) s.regs[i]={};
    }
    const auto dst=ins.operand_count_visible>=2 && (v[0].actions & ZYDIS_OPERAND_ACTION_WRITE) ? number(v[0]) : -1;
    const auto value=dst>=0 ? assigned(s,image,ip,ins,v) : Value{};
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto reg=number(v[i]);
        if (reg<0 || !(v[i].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (s.compare.reg==reg) s.compare={};
        s.regs[reg]=i==0 && reg==dst ? value : Value{};
    }
}
bool refine(State &s,ZydisMnemonic branch,bool taken) {
    const auto &cmp=s.compare;
    if (cmp.reg<0) return true;
    const bool below=branch==ZYDIS_MNEMONIC_JB || branch==ZYDIS_MNEMONIC_JBE;
    if (!below && branch!=ZYDIS_MNEMONIC_JNB && branch!=ZYDIS_MNEMONIC_JNBE) return true;
    auto &high=s.regs[cmp.reg].maximum;
    if (high>mask(cmp.width)) return true;
    const bool inclusive=branch==ZYDIS_MNEMONIC_JBE || branch==ZYDIS_MNEMONIC_JNBE;
    if (taken!=below) return inclusive ? high>cmp.limit : high>=cmp.limit;
    if (!inclusive && !cmp.limit) return false;
    high=std::min(high,cmp.limit-!inclusive);
    return true;
}
}

// Query only a small runtime function with a computed table subscript. Each
// reachable predecessor contributes to the upper bound and the exact image-
// relative base. A second pass includes the recovered case destinations.
std::optional<SwitchBound> switch_bound(const Image &image,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,std::span<const std::uint32_t> targets,
    std::optional<std::uint32_t> loop_header) {
    const auto owner=image.function_range(jump);
    if (!owner || owner->first!=start || owner->second!=end || end<=start || end-start>16384 ||
        index>=16 || base>=16 || load<start || load>=end) return {};
    struct Point { State state; bool queued; };
    std::vector<int> positions(end-start,-1);
    std::vector<Point> points;
    std::vector<std::uint32_t> work;
    std::vector<std::uint8_t> boundaries(end-start);
    auto enqueue=[&](std::uint32_t ip,const State &state) {
        auto &id=positions[ip-start];
        if (id<0) {
            id=static_cast<int>(points.size());
            points.push_back({state,true});
            work.push_back(ip);
        } else if (points[id].state.merge(state,loop_header && ip==*loop_header) && !points[id].queued) {
            points[id].queued=true;
            work.push_back(ip);
        }
    };
    enqueue(start,{});
    bool partial=false;
    bool back_edge=false;
    unsigned steps=0;
    while (!work.empty()) {
        if (++steps>16384) return {};
        const auto ip=work.back();
        work.pop_back();
        auto &point=points[positions[ip-start]];
        point.queued=false;
        auto s=point.state;
        const auto bytes=image.at(ip,true);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
            std::min<std::size_t>(end-ip,bytes.size()),&ins,ops))) return {};
        auto *marks=boundaries.data()+(ip-start);
        if (*marks==255) return {};
        if (!*marks) {
            if (std::any_of(marks+1,marks+ins.length,[](auto m){return m!=0;})) return {};
            *marks=ins.length;
            std::fill(marks+1,marks+ins.length,255);
        }
        const auto after=ip+ins.length;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET || ins.mnemonic==ZYDIS_MNEMONIC_HLT ||
            undefined_opcode(ins.mnemonic)) continue;
        if (ip==jump) {
            if (loop_header) {
                if (targets.size()>16384-steps) return {};
                steps+=static_cast<unsigned>(targets.size());
            }
            for (auto target:targets) {
                if (target<start || target>=end) { partial=true; continue; }
                enqueue(target,s);
            }
            continue;
        }
        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            if (!ins.raw.imm[0].is_relative) { partial=true; continue; }
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (dest>=start && dest<end) {
                auto taken=s;
                update(taken,image,ip,ins,ops);
                if (refine(taken,ins.mnemonic,true)) {
                    if (loop_header && dest==*loop_header && ip>jump) back_edge=true;
                    enqueue(static_cast<std::uint32_t>(dest),taken);
                }
            } else if (loop_header) partial=true;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR || !refine(s,ins.mnemonic,false)) continue;
        }
        if (cat==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (dest>=start && dest<end) enqueue(static_cast<std::uint32_t>(dest),{});
        }
        if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM) return {};
        update(s,image,ip,ins,ops);
        if (after<end) enqueue(after,s);
    }
    if (loop_header && !back_edge) return {};
    const auto id=positions[load-start];
    if (id<0 || positions[jump-start]<0) return {};
    const auto &regs=points[id].state.regs;
    if (regs[index].maximum>=65536 || regs[base].rva==unknown_rva) return {};
    return SwitchBound{regs[base].rva,static_cast<std::uint32_t>(regs[index].maximum),partial};
}
}
