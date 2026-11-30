#include "native_switch.hpp"
#include "native_decode.hpp"
#include <cstring>

namespace dfa::native {
std::optional<SwitchTable> read_switch(const Image &image, const SwitchSequence &ip,
                                       std::uint32_t start, std::uint32_t end) {
    struct Instruction {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    };
    std::array<Instruction,7> d;
    for (unsigned i=0; i<d.size(); ++i) {
        auto &v=d[i];
        if (ip[i]<start || ip[i]>=end || !intel_decoder().read(image.at(ip[i],true),v.ins,v.op) ||
            v.ins.length>end-ip[i] || (i+1<d.size() && ip[i]+v.ins.length!=ip[i+1])) return {};
    }
    auto isreg=[](const auto &v,unsigned bits){return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==bits;};
    auto parent=[](ZydisRegister r){return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);};
    const auto &cmp=d[0], &guard=d[1], &load=d[4], &add=d[5], &jump=d[6];
    if (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || !isreg(cmp.op[0],32) ||
        cmp.op[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || cmp.op[1].imm.value.u>255 ||
        guard.ins.mnemonic!=ZYDIS_MNEMONIC_JNBE || !guard.ins.raw.imm[0].is_relative) return {};
    const auto otherwise=std::int64_t(ip[2])+guard.ins.raw.imm[0].value.s;
    if (otherwise<0 || otherwise>=image.pe.image_size ||
        (otherwise>ip[0] && otherwise<=ip.back()) || image.at(static_cast<std::uint32_t>(otherwise),true).empty()) return {};
    const unsigned setup=d[2].ins.mnemonic==ZYDIS_MNEMONIC_LEA ? 2 : 3;
    const auto &lea=d[setup], &copy=d[5-setup];
    if (lea.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || !isreg(lea.op[0],64) ||
        lea.op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || lea.op[1].mem.base!=ZYDIS_REGISTER_RIP ||
        copy.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !isreg(copy.op[0],32) || !isreg(copy.op[1],32) ||
        copy.op[1].reg.value!=cmp.op[0].reg.value) return {};
    const auto base=lea.op[0].reg.value, index=parent(copy.op[0].reg.value);
    if (base==index || (setup==2 && base==parent(cmp.op[0].reg.value))) return {};
    const auto &mem=load.op[1];
    const bool relative=load.ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD;
    if ((!relative && load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) || !isreg(load.op[0],relative ? 64 : 32) ||
        mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.size!=32 || mem.mem.base!=base || mem.mem.index!=index ||
        mem.mem.scale!=4 || mem.mem.segment==ZYDIS_REGISTER_FS || mem.mem.segment==ZYDIS_REGISTER_GS) return {};
    const auto result=parent(load.op[0].reg.value);
    if (base==result || add.ins.mnemonic!=ZYDIS_MNEMONIC_ADD || !isreg(add.op[0],64) || !isreg(add.op[1],64) ||
        add.op[0].reg.value!=result || add.op[1].reg.value!=base || jump.ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
        !isreg(jump.op[0],64) || jump.op[0].reg.value!=result) return {};
    const auto origin=std::int64_t(ip[setup])+lea.ins.length+lea.op[1].mem.disp.value;
    const auto table=origin+mem.mem.disp.value;
    const auto count=static_cast<unsigned>(cmp.op[1].imm.value.u)+1;
    if (origin<0 || origin>=image.pe.image_size || table<0 || table>=image.pe.image_size ||
        (table<ip.back()+jump.ins.length && table+4*count>ip.front()) ||
        (otherwise>=table && otherwise<table+4*count) ||
        !image.readonly_section(static_cast<std::uint32_t>(table),4u*count,true)) return {};
    const auto bytes=image.at(static_cast<std::uint32_t>(table));
    SwitchTable out{ip[0], static_cast<std::uint32_t>(otherwise), ZydisRegisterGetString(cmp.op[0].reg.value), {}};
    out.targets.reserve(count);
    std::vector<std::pair<std::uint32_t,std::uint32_t>> starts;
    starts.reserve(count);
    for (unsigned i=0; i<count; ++i) {
        std::uint32_t word;
        std::memcpy(&word,bytes.data()+4*i,4);
        const auto dest=origin+(relative ? std::int64_t(static_cast<std::int32_t>(word)) : std::int64_t(word));
        if (dest<start || dest>=end || (dest>=table && dest<table+4*count) ||
            (dest>=ip.front() && dest<ip.back()+jump.ins.length)) return {};
        ZydisDecodedInstruction ins;
        const auto code=image.at(static_cast<std::uint32_t>(dest),true);
        if (!intel_decoder().read(code.first(std::min<std::size_t>(code.size(),end-dest)),ins,nullptr) ||
            (dest<table && dest+ins.length>table)) return {};
        out.targets.push_back(static_cast<std::uint32_t>(dest));
        starts.emplace_back(static_cast<std::uint32_t>(dest),static_cast<std::uint32_t>(dest)+ins.length);
    }
    std::sort(starts.begin(),starts.end());
    for (std::size_t i=1; i<starts.size(); ++i)
        if (starts[i].first!=starts[i-1].first && starts[i].first<starts[i-1].second) return {};
    return out;
}
}
