#pragma once

#include "native_flow.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"

namespace dfa::native {
// Physical reads of incoming argument registers, independent of any
// declared count. A copy or a spill is itself a read. A later overwrite
// can end the original value in some bytes while others remain readable.
struct EntryReads {
    static constexpr std::array<unsigned,4> win{1,2,8,9};
    static constexpr std::array<unsigned,6> unix_regs{7,6,2,1,8,9};
    std::span<const unsigned> gprs;
    unsigned vectors;
    std::array<std::uint32_t,24> observed;
    struct Load { std::uint32_t ip; unsigned bits; };
    std::array<Load,8> stack{};
    unsigned loads=0;

    // One bit per GPR byte or per 32-bit SIMD lane. Each join is a union:
    // the absence of an incoming read must hold on every explored path.
    using Live=std::array<std::uint8_t,24>;
    explicit EntryReads(bool sysv)
        : gprs(sysv ? std::span<const unsigned>(unix_regs) : std::span<const unsigned>(win)),
          vectors(sysv ? 8 : 4) { observed.fill(UINT32_MAX); }
    Live initial() const {
        Live live{};
        for (auto id:gprs) live[id]=255;
        std::fill_n(live.begin()+16,vectors,15);
        return live;
    }
    static unsigned bytes(ZydisRegister reg,unsigned bits) {
        if (bits>=64) return 255;
        if (bits==32) return 15;
        if (bits==16) return 3;
        return fixed_width::byte_shift(reg) ? 2 : 1;
    }
    bool inspect(const Image &image,const FlowInstruction &op,Live &live) {
        if (op.flow==Flow::Call || op.flow==Flow::IndirectJump || op.interrupt || op.no_return) return false;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(op.ip,true),ins,v) || ins.length!=op.length) return false;
        return inspect(image,op,live,ins,v);
    }
    bool inspect(const Image &image,const FlowInstruction &op,Live &live,
                 const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
        const auto m=ins.mnemonic;
        if (op.flow==Flow::Stop)
            return m==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                (!ins.operand_count_visible || (v[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v[0].imm.value.u));
        if ((op.flow==Flow::Next && fixed_width::literal_barrier(ins,image.pe.subsystem)) ||
            ins.meta.category==ZYDIS_CATEGORY_XSAVE || ins.meta.category==ZYDIS_CATEGORY_XSAVEOPT ||
            m==ZYDIS_MNEMONIC_FXSAVE || m==ZYDIS_MNEMONIC_FXSAVE64 || restores_vector_state(m) ||
            m==ZYDIS_MNEMONIC_XBEGIN || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_VZEROUPPER) return true;
        if (m==ZYDIS_MNEMONIC_VZEROALL) {
            std::fill_n(live.begin()+16,vectors,0);
            return true;
        }
        const bool clear=(m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && ins.operand_count_visible==2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].reg.value==v[1].reg.value;
        const bool vector_dst=ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            xmm_id(v[0].reg.value)>=0 && (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
        const auto effect=vector_dst ? xmm_write(ins,v,15) : XmmWrite{};
        const auto prior=live;
        auto read=[&](unsigned id,unsigned mask) {
            if (prior[id]&mask) observed[id]=std::min(observed[id],op.ip);
        };
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (xmm_id(a.mem.index)>=0) return false;
                for (auto base:{a.mem.base,a.mem.index})
                    if (const auto id=gpr_number(base);id>=0) read(id,bytes(base,ins.address_width));
                // Positive stack witnesses only. Consider plain scalar
                // loads, not bit strings, prefetches or masked accesses.
                if (loads<stack.size() && i<ins.operand_count_visible && (a.actions&ZYDIS_OPERAND_ACTION_READ) &&
                    a.size && a.size<=64 && !(a.size%8) && frame_slot(a,ins.address_width) &&
                    (a.mem.base==ZYDIS_REGISTER_RBP || a.mem.disp.value>=(vectors==4 ? 40 : 8)) &&
                    (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                     m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
                     m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_IMUL ||
                     xmm_load_copy(ins,v)) &&
                    std::none_of(stack.begin(),stack.begin()+loads,[&](const auto &previous){return previous.ip==op.ip;}))
                    stack[loads++]={op.ip,a.size};
                continue;
            }
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto r=a.reg.value;
            const bool reads=a.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
            const bool writes=a.actions&ZYDIS_OPERAND_ACTION_WRITE;
            if (const auto id=gpr_number(r);id>=0) {
                if (reads && !clear) read(id,bytes(r,a.size));
                if (writes) live[id]&=std::uint8_t(a.size>=32 ? 0u : ~bytes(r,a.size));
            } else if (const auto x=xmm_id(r);x>=0 && unsigned(x)<vectors && prior[16+x]) {
                if (r>ZYDIS_REGISTER_XMM31 || i>=ins.operand_count_visible ||
                    (vector_dst && (!effect.known || effect.masked))) return false;
                if (vector_dst) read(16+x,effect.inputs[i]);
                else if (reads) read(16+x,xmm_use_lanes(ins,v,x));
                if (writes) {
                    if (!vector_dst || i) return false;
                    live[16+x]&=std::uint8_t(~effect.affected);
                }
            }
        }
        return true;
    }
    std::string note() const {
        std::string result;
        auto add=[&](unsigned id,ZydisRegister reg) {
            if (observed[id]==UINT32_MAX) return;
            if (!result.empty()) result+=',';
            result+=ZydisRegisterGetString(reg);
            result+="@+0x"+hex_rva(observed[id]);
        };
        for (auto id:gprs) add(id,static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id));
        for (unsigned i=0;i<vectors;++i) add(16+i,static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+i));
        return std::string(vectors==4 ? "; Win64" : "; SysV")+" entry arg regs read: "+(result.empty() ? "none" : result);
    }
};
} // namespace dfa::native
