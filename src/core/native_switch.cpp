#include "native_switch.hpp"
#include "native_decode.hpp"
#include "native_noreturn.hpp"
#include <cstring>

namespace dfa::native {
namespace {
struct Instruction {
    std::uint32_t ip;
    ZydisMnemonic m;
    unsigned length, address_width;
    ZydisDecodedOperand a, b;
};
bool reg(const ZydisDecodedOperand &op, unsigned width = 0) {
    return op.type == ZYDIS_OPERAND_TYPE_REGISTER && (!width || op.size == width);
}
ZydisRegister parent(ZydisRegister r) { return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r); }
bool high_byte(ZydisRegister r) { return r >= ZYDIS_REGISTER_AH && r <= ZYDIS_REGISTER_BH; }
std::uint64_t low(unsigned width) { return width >= 64 ? UINT64_MAX : (UINT64_C(1) << width)-1; }
bool modeled(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSXD ||
           m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_LEA ||
           m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_JNBE;
}
using Window = std::span<const Instruction>;
int writer(Window w, int before, ZydisRegister r) {
    for (int i=before-1;i>=0;--i) {
        const auto &v=w[i];
        if (v.m!=ZYDIS_MNEMONIC_CMP && v.m!=ZYDIS_MNEMONIC_NOP && reg(v.a) && parent(v.a.reg.value)==r)
            return i;
    }
    return -1;
}
struct Bits {
    int definition;
    ZydisRegister source;
    std::uint64_t mask;
    bool operator==(const Bits &) const = default;
};
// Prove equality of the checked bits and the entire 64-bit table index.
// 32-bit writes clear upper bits. An 8/16-bit AND preserves the other bits.
Bits value_before(Window w, int before, ZydisRegister r, std::uint64_t mask, std::uint32_t &first) {
    for (;;) {
        r=parent(r);
        const int at=writer(w,before,r);
        if (at<0) return {at,r,mask};
        const auto &v=w[at];
        first=std::min(first,v.ip);
        if (high_byte(v.a.reg.value)) return {at,r,mask};
        const auto written=low(v.a.size);
        if (v.a.size==32) mask &= UINT32_MAX;
        if (v.m==ZYDIS_MNEMONIC_AND && v.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            mask &= ~written | (v.b.imm.value.u & written);
        } else if ((v.m==ZYDIS_MNEMONIC_MOV || v.m==ZYDIS_MNEMONIC_MOVZX) && !(mask & ~written)) {
            mask &= low(v.b.size);
            if (!reg(v.b) || high_byte(v.b.reg.value)) return {at,r,mask};
            r=v.b.reg.value;
        } else return {at,r,mask};
        before=at;
    }
}

bool table_address(const Instruction &v) {
    return v.m==ZYDIS_MNEMONIC_LEA && reg(v.a,64) && v.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        v.address_width==64 && v.b.mem.base==ZYDIS_REGISTER_RIP && v.b.mem.index==ZYDIS_REGISTER_NONE;
}
bool nonvolatile(ZydisRegister r) {
    return r==ZYDIS_REGISTER_RBX || r==ZYDIS_REGISTER_RBP || r==ZYDIS_REGISTER_RSI || r==ZYDIS_REGISTER_RDI ||
           (r>=ZYDIS_REGISTER_R12 && r<=ZYDIS_REGISTER_R15);
}
// GCC can hoist the table address into a callee-saved register before the
// dispatch loop. Establish one entry path; alternate entrances stay partial.
std::optional<Instruction> entry_base(const Image &image, std::uint32_t start, std::uint32_t load,
                                      ZydisRegister base) {
    const auto fn=image.function_range(load);
    if (!fn || fn->first!=start) return {};
    std::optional<Instruction> definition;
    NoReturnCalls exits(image);
    for (auto ip=start; ip<load;) {
        const auto bytes=image.at(ip,true);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
                std::min<std::size_t>(bytes.size(),load-ip),&ins,ops))) return {};
        const auto after=ip+ins.length;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL) {
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            const auto target=ins.raw.imm[0].is_relative && dest>=0 && dest<image.pe.image_size ?
                std::optional{static_cast<std::uint32_t>(dest)} : std::nullopt;
            if (exits.stops(ip,target)) return {};
            if (!nonvolatile(base)) definition.reset();
        } else if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET ||
                   cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
                   ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)) return {};
        for (unsigned i=0;i<ins.operand_count;++i)
            if (ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER && parent(ops[i].reg.value)==base &&
                (ops[i].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) definition.reset();
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && reg(ops[0],64) && ops[0].reg.value==base) {
            const Instruction v{ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
            if (table_address(v)) definition=v;
        }
        ip=after;
    }
    return definition;
}

std::optional<SwitchTable> resolve(const Image &image, Window w, std::uint32_t start, std::uint32_t end) {
    const int jump=static_cast<int>(w.size())-1;
    const auto result=w[jump].a.reg.value;
    const int add=writer(w,jump,result);
    if (add<0 || w[add].m!=ZYDIS_MNEMONIC_ADD || !reg(w[add].a,64) || !reg(w[add].b,64)) return {};
    const auto base=w[add].b.reg.value;
    if (base==result) return {};
    const int load=writer(w,add,result), setup=writer(w,add,base);
    if (load<0 || setup>=load) return {};
    const auto &v=w[load];
    const auto &mem=v.b;
    const bool relative=v.m==ZYDIS_MNEMONIC_MOVSXD;
    if ((!relative && v.m!=ZYDIS_MNEMONIC_MOV) || !reg(v.a,relative ? 64 : 32) ||
        mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.size!=32 || v.address_width!=64 ||
        mem.mem.base!=base || mem.mem.index==ZYDIS_REGISTER_NONE || mem.mem.scale!=4 ||
        mem.mem.segment==ZYDIS_REGISTER_FS || mem.mem.segment==ZYDIS_REGISTER_GS) return {};
    int guard=jump-1;
    while (guard>=0 && w[guard].m!=ZYDIS_MNEMONIC_JNBE) --guard;
    if (guard<1 || guard>=load) return {};
    const auto &cmp=w[guard-1], &branch=w[guard];
    if (cmp.m!=ZYDIS_MNEMONIC_CMP || !reg(cmp.a) || high_byte(cmp.a.reg.value) ||
        cmp.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || cmp.b.imm.value.u>=65536 ||
        branch.a.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !branch.a.imm.is_relative) return {};
    std::uint32_t first=cmp.ip;
    const auto tested=value_before(w,guard-1,cmp.a.reg.value,low(cmp.a.size),first);
    if (value_before(w,load,mem.mem.index,UINT64_MAX,first)!=tested) return {};
    std::optional<Instruction> hoisted;
    if (setup<0) {
        if (w[jump].ip-start>switch_entry_window) return {};
        hoisted=entry_base(image,start,v.ip,base);
        if (!hoisted) return {};
    }
    const auto &lea=hoisted ? *hoisted : w[setup];
    if (!table_address(lea)) return {};
    first=std::min(first,lea.ip);
    const auto otherwise=std::int64_t(branch.ip)+branch.length+branch.a.imm.value.s;
    const auto origin=std::int64_t(lea.ip)+lea.length+lea.b.mem.disp.value;
    const auto table=origin+mem.mem.disp.value;
    const auto count=static_cast<unsigned>(cmp.b.imm.value.u)+1;
    const auto after=std::int64_t(w[jump].ip)+w[jump].length, table_end=table+4*count;
    if (otherwise<0 || otherwise>=image.pe.image_size || (otherwise>first && otherwise<after) ||
        image.at(static_cast<std::uint32_t>(otherwise),true).empty() ||
        origin<0 || origin>=image.pe.image_size || table<0 || table_end>image.pe.image_size ||
        (table<after && table_end>first) || (otherwise>=table && otherwise<table_end) ||
        !image.readonly_section(static_cast<std::uint32_t>(table),4u*count,true)) return {};
    const auto bytes=image.at(static_cast<std::uint32_t>(table));
    SwitchTable out{cmp.ip,static_cast<std::uint32_t>(otherwise),first,ZydisRegisterGetString(cmp.a.reg.value),{}};
    out.targets.reserve(count);
    std::vector<std::pair<std::uint32_t,std::uint32_t>> starts;
    starts.reserve(count);
    for (unsigned i=0;i<count;++i) {
        std::uint32_t word;
        std::memcpy(&word,bytes.data()+4*i,4);
        const auto dest=origin+(relative ? std::int64_t(static_cast<std::int32_t>(word)) : std::int64_t(word));
        if (dest<start || dest>=end || (dest>=table && dest<table_end) || (dest>=first && dest<after)) return {};
        ZydisDecodedInstruction ins;
        const auto code=image.at(static_cast<std::uint32_t>(dest),true);
        if (!intel_decoder().read(code.first(std::min<std::size_t>(code.size(),end-dest)),ins,nullptr) ||
            (dest<table && dest+ins.length>table)) return {};
        out.targets.push_back(static_cast<std::uint32_t>(dest));
        starts.emplace_back(static_cast<std::uint32_t>(dest),static_cast<std::uint32_t>(dest)+ins.length);
    }
    std::sort(starts.begin(),starts.end());
    for (std::size_t i=1;i<starts.size();++i)
        if (starts[i].first!=starts[i-1].first && starts[i].first<starts[i-1].second) return {};
    return out;
}
} // namespace

std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> ips,
                                       std::uint32_t start, std::uint32_t end) {
    std::array<Instruction,std::tuple_size_v<SwitchSequence>> decoded;
    if (ips.size()<5 || ips.size()>decoded.size()) return {};
    unsigned first=static_cast<unsigned>(ips.size());
    bool guard=false;
    while (first) {
        const auto i=first-1, ip=ips[i];
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (ip<start || ip>=end || !intel_decoder().read(image.at(ip,true),ins,ops) || ins.length>end-ip) break;
        if (i+1==ips.size()) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !reg(ops[0],64)) return {};
        } else if (ip+ins.length!=ips[i+1] || !modeled(ins.mnemonic)) break;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JNBE) {
            if (guard) break;
            guard=true;
        }
        decoded[i]={ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
        first=i;
    }
    if (!guard) return {};
    return resolve(image,std::span(decoded).subspan(first,ips.size()-first),start,end);
}
} // namespace dfa::native
