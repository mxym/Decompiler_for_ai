#pragma once
#include "native_value_bits.hpp"
#include <bitset>

namespace dfa::native::concrete {
// Caller must supply the full immutable exact owned executable
// byte range, not an inferred window. Each seed is a full known physical GPR at
// the actual CALL (a 32-bit fact alone never implies clean upper bits).
struct ConcreteSeed { ZydisRegister reg; std::uint64_t full; };
struct ConcreteReturn { std::uint64_t rax; unsigned decoded; };
inline std::optional<ConcreteReturn> concrete_scalar_path(
        std::span<const std::uint8_t> code,std::span<const ConcreteSeed> seeds,unsigned &fuel) {
    using U64=std::uint64_t;
    using Reg=ZydisRegister;
    constexpr Reg roots[]={ZYDIS_REGISTER_RAX,ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,
        ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9,
        ZYDIS_REGISTER_R10,ZYDIS_REGISTER_R11};
    const auto id=[&](Reg r) {
        const auto root=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
        return static_cast<unsigned>(std::find(std::begin(roots),std::end(roots),root)-std::begin(roots));
    };
    std::optional<U64> regs[std::size(roots)]{};
    if (code.empty() || code.size()>128 || seeds.empty() || seeds.size()>6) return {};
    for (const auto &s:seeds) {
        const auto i=id(s.reg);
        if (i>=std::size(roots) || roots[i]!=s.reg || regs[i]) return {};
        regs[i]=s.full;
    }
    const auto read=[&](const ZydisDecodedOperand &v)->std::optional<U64> {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return v.imm.value.u;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !v.size || v.size>64) return {};
        const auto i=id(v.reg.value);
        if (i>=std::size(roots) || !regs[i] || (v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH)) return {};
        return *regs[i]&fixed_width::low(v.size);
    };
    std::bitset<128> visited;
    std::optional<bool> zf,sf;
    unsigned work=0;
    std::size_t pc=0;
    bool wrote_rax=false;
    while (fuel && work<32 && pc<code.size()) {
        if (visited[pc]) return {};
        --fuel;
        ++work;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,code.data()+pc,code.size()-pc,&ins,op)) ||
            !ins.length || pc+ins.length>code.size() || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
        for (unsigned i=0;i<ins.length;++i) {
            if (visited[pc+i]) return {};
            visited[pc+i]=true;
        }
        pc+=ins.length;
        const auto m=ins.mnemonic;
        const auto count=ins.operand_count_visible;
        if (m==ZYDIS_MNEMONIC_RET)
            return !count && ins.opcode==0xc3 && ins.length==1 && ins.operand_width==64 &&
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && wrote_rax && regs[0] ?
                   std::optional{ConcreteReturn{*regs[0],work}} : std::nullopt;
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            if (count!=1 || op[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !op[0].imm.is_relative) return {};
            const auto target=std::int64_t(pc)+op[0].imm.value.s;
            if (target<0 || std::uint64_t(target)>=code.size()) return {};
            const auto flag=m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ ? zf :
                m==ZYDIS_MNEMONIC_JS || m==ZYDIS_MNEMONIC_JNS ? sf : std::optional<bool>{};
            if (m!=ZYDIS_MNEMONIC_JMP && !flag) return {};
            if (m==ZYDIS_MNEMONIC_JMP || *flag==(m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JS))
                pc=static_cast<std::size_t>(target);
            continue;
        }
        // The supported non-branch operations below all have exact typed
        // data operands. Keep any load, implicit store, CALL or opaque action out.
        for (unsigned i=0;i<ins.operand_count;++i)
            if (op[i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (m!=ZYDIS_MNEMONIC_LEA || i!=1 || op[i].mem.type!=ZYDIS_MEMOP_TYPE_AGEN)) return {};
        if (m==ZYDIS_MNEMONIC_CDQE) {
            if (!regs[0] || count) return {};
            regs[0]=fixed_width::Facts::exact(*regs[0]).extend(32,true).value;
            wrote_rax=true;
            continue;
        }
        if (!count || op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (op[0].size!=32 && op[0].size!=64)) return {};
        const auto dest=id(op[0].reg.value);
        const unsigned bits=op[0].size;
        if (dest>=std::size(roots)) return {};
        const auto mask=fixed_width::low(bits);
        std::optional<U64> out;
        const bool test=m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST;
        if (m==ZYDIS_MNEMONIC_LEA && count==2) {
            if (op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
            const auto &mem=op[1].mem;
            const auto get=[&](Reg r)->std::optional<U64> {
                if (r==ZYDIS_REGISTER_NONE) return 0;
                const auto i=id(r);
                return i<std::size(roots) ? regs[i] : std::nullopt;
            };
            const auto base=get(mem.base),index=get(mem.index);
            if (!base || !index) return {};
            out=*base+*index*mem.scale+U64(mem.disp.value);
        } else if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                   m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
            out=read(op[1]);
            if (out && (m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD))
                out=fixed_width::Facts::exact(*out).extend(op[1].size,true).value;
        } else if (count==2 && m==ZYDIS_MNEMONIC_BSR) {
            const auto value=read(op[1]);
            if (!value || !*value || op[1].size!=bits) return {};
            out=std::bit_width(*value)-1;
        } else if (count==2 || (count==3 && m==ZYDIS_MNEMONIC_IMUL)) {
            const auto a=read(op[count-2]),b=read(op[count-1]);
            if (!a || !b) return {};
            if (m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR) {
                const auto n=static_cast<int>(*b&(bits-1));
                if (!n) return {};
                if (bits==64) out=m==ZYDIS_MNEMONIC_ROL ? std::rotl(*a,n) : std::rotr(*a,n);
                else out=m==ZYDIS_MNEMONIC_ROL ? std::rotl(std::uint32_t(*a),n) : std::rotr(std::uint32_t(*a),n);
            } else {
                if ((m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR) &&
                    !(*b&(bits-1))) return {};
                out=fixed_width::fold(m==ZYDIS_MNEMONIC_TEST ? ZYDIS_MNEMONIC_AND :
                    m==ZYDIS_MNEMONIC_CMP ? ZYDIS_MNEMONIC_SUB : m,bits,*a,*b);
            }
        }
        if (!out) return {};
        *out&=mask;
        if (ins.cpu_flags) {
            const auto &fl=*ins.cpu_flags;
            const auto assign=[&](ZyanU32 bit,std::optional<bool> &slot,bool value) {
                if ((fl.undefined|fl.set_1|fl.set_0|fl.modified)&bit) {
                    if (fl.undefined&bit) slot.reset();
                    else if (fl.set_1&bit) slot=true;
                    else if (fl.set_0&bit) slot=false;
                    else if (test || result_sets_zero_sign(ins,op)) slot=value;
                    else if (m==ZYDIS_MNEMONIC_BSR && bit==ZYDIS_CPUFLAG_ZF) slot=false;
                    else slot.reset();
                }
            };
            assign(ZYDIS_CPUFLAG_ZF,zf,!*out);
            assign(ZYDIS_CPUFLAG_SF,sf,(*out>>(bits-1))!=0);
        }
        if (!test) {
            regs[dest]=*out;
            wrote_rax|=dest==0;
        }
    }
    return {};
}
}
