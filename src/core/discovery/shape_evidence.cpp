#include "shape_evidence.hpp"
#include "../native_xref_decode.hpp"
#include <algorithm>

namespace dfa::native::discovery {
namespace {
const char *signature(const Image &image,std::uint32_t at) {
    // Public lookup-table prefixes. Require a direct code reference
    // to an entire 128-bit signature in immutable, non-executable data.
    static constexpr std::array<std::uint8_t,16> aes{
        0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76};
    static constexpr std::array<std::uint8_t,16> sha{
        0x98,0x2f,0x8a,0x42,0x91,0x44,0x37,0x71,0xcf,0xfb,0xc0,0xb5,0xa5,0xdb,0xb5,0xe9};
    const auto data=image.at(at);
    if (data.size()<aes.size() || !image.at(at,true).empty() || !image.readonly_section(at,aes.size())) return nullptr;
    if (std::equal(aes.begin(),aes.end(),data.begin())) return "AES S-box prefix";
    if (std::equal(sha.begin(),sha.end(),data.begin())) return "SHA-256 K prefix";
    return nullptr;
}
}
void ShapeEvidence::observe(const Image &image,const FlowInstruction &op,const ZydisDecodedInstruction &ins,
                            const ZydisDecodedOperand *v) {
    if (seen>=horizon) return;
    ++seen;
    if ((op.flow==Flow::Jump || op.flow==Flow::Conditional) && op.target!=UINT32_MAX) {
        ++joins[op.target];
        if (op.target<=op.ip) ++back;
    }
    if (ins.operand_count_visible==2 && ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
        v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==32 && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto id=gpr_number(v[0].reg.value);
        const auto k=U32(v[1].imm.value.u);
        if (id>=0 && id<16 && k>wide && ~k>wide) tags[id].insert(k);
    }
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_AND: ++ands;break;
    case ZYDIS_MNEMONIC_OR: ++ors;break;
    case ZYDIS_MNEMONIC_XOR:
        if (ins.operand_count_visible==2 && !(v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==v[1].reg.value)) ++xors;
        break;
    case ZYDIS_MNEMONIC_NOT: ++inverts;break;
    case ZYDIS_MNEMONIC_IMUL: ++multiplies;break;
    default:break;
    }
    for (unsigned j=0;j<ins.operand_count_visible;++j) {
        const auto &a=v[j];
        if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (a.size==8 && a.mem.type==ZYDIS_MEMOP_TYPE_MEM && (a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) ++bytes;
        if (!reference.empty() || a.mem.base!=ZYDIS_REGISTER_RIP ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && !(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ))) continue;
        if (const auto dest=xref::static_address(image,op.ip,ins,a))
            if (const auto label=signature(image,*dest))
                reference=std::string(label)+" xref +0x"+hex_rva(op.ip)+" -> +0x"+hex_rva(*dest);
    }
}

std::string ShapeEvidence::text(const std::map<U32,SwitchTable> &switches) const {
    auto hint=reference;
    auto add=[&](std::string note) {
        if (!hint.empty()) hint+=", ";
        hint+=note;
    };
    if (seen<horizon) {
        const auto bits=ands+ors+xors+inverts;
        if (std::min({ands,ors,xors,inverts})>=families && multiplies>=products && bits*density>=seen)
            add("MBA-like "+std::to_string(bits)+" Boolean/"+std::to_string(multiplies)+" imul");
        const auto fan=std::ranges::max_element(joins,{},&std::pair<const U32,unsigned>::second);
        const auto values=std::ranges::max_element(tags,{},[](const auto &s){return s.size();});
        if (back && fan!=joins.end() && fan->second>=returns && values->size()>=states)
            add("state machine/CFF? "+std::to_string(values->size())+" wide compares; "+
                std::to_string(fan->second)+" edges to +0x"+hex_rva(fan->first));
        if (back && switches.size()>=tables && bytes>=fetches) {
            unsigned jumps=0;
            for (const auto &[pc,table]:switches) if (table.distinct_targets>=states) ++jumps;
            if (jumps>=tables) add("VM-like dispatch? "+std::to_string(jumps)+" tables/"+
                std::to_string(bytes)+" byte reads/back edges");
        }
    }
    return hint;
}

void describe_shape(const Image &image,const FunctionCode &code,NativeAnswer &answer) {
    if (image.is_macho() || image.legacy_text || answer.lines.empty() || code.overlap || code.fragment || code.windowed ||
        code.ops.size()>ShapeEvidence::horizon) return;
    ShapeEvidence profile;
    for (const auto &[pc,op]:code.ops)
        profile.observe(image,op.as_flow(pc,image.pe.subsystem),op.ins,op.ops);
    if (const auto hint=profile.text(code.switches);!hint.empty())
        answer.lines.front().text.insert(0,"/* "+hint+" */ ");
}
} // namespace dfa::native::discovery
