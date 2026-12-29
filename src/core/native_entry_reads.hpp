#pragma once

#include "native_abi.hpp"
#include "native_flow.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"

namespace dfa::native {
// Physical reads of incoming argument registers, independent of any
// declared count. A copy or a spill is itself a read. A later overwrite
// can end the original value in some bytes while others remain readable.
struct EntryReads {
    static constexpr auto &win=AbiDescriptor::win;
    static constexpr auto &unix_regs=AbiDescriptor::sysv;
    AbiDescriptor abi;
    std::span<const unsigned> gprs;
    unsigned vectors;
    std::array<std::uint32_t,32> observed;
    struct Load {
        std::uint32_t ip;
        unsigned bits;
        ZydisMnemonic mnemonic;
        bool floating=false;
    };
    struct Loads {
        std::array<Load,8> items;
        unsigned size=0;
        void add(Load load) {
            if (size==items.size()) return;
            for (unsigned i=0;i<size;++i) if (items[i].ip==load.ip) return;
            items[size++]=load;
        }
    };
    // Additional candidates must never displace an established read
    // or consume its predecessor budget before it has been checked.
    Loads direct,extra;
    unsigned load_count() const {return direct.size+extra.size;}
    const Load &load(unsigned i) const {
        return i<direct.size ? direct.items[i] : extra.items[i-direct.size];
    }

    // A failed instruction may have already mentioned other registers.
    // Only publish its operands after every effect has been checked.
    struct Registers {
        struct Use { unsigned id,index,mask,live; ZydisRegister reg; };
        std::array<Use,2*ZYDIS_MAX_OPERAND_COUNT> uses;
        unsigned count=0;
        unsigned frame_copies=0;
    };

    // Select additional candidates only. The frame replay at the load
    // must still establish the exact stack offset on every predecessor.
    static unsigned frame_copies(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned prior) {
        if (!ins.operand_count_visible || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            !(v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return prior;
        const auto dst=gpr_number(v[0].reg.value);
        if (dst<0 || dst==4 || dst==5) return prior;
        const auto cleared=prior&~(1u<<dst);
        if (ins.operand_count_visible!=2 || v[0].size!=64) return cleared;
        auto from=ZYDIS_REGISTER_NONE;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) from=v[1].reg.value;
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) from=v[1].mem.base;
        const auto src=gpr_number(from);
        if (src>=0 && (src==4 || src==5 || (prior&(1u<<src)))) return prior|(1u<<dst);
        return cleared;
    }
    static bool arithmetic_load(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned i) {
        if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_MUL: case ZYDIS_MNEMONIC_DIV: case ZYDIS_MNEMONIC_IDIV:
        case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT:
        case ZYDIS_MNEMONIC_BSF: case ZYDIS_MNEMONIC_BSR: case ZYDIS_MNEMONIC_POPCNT:
        case ZYDIS_MNEMONIC_LZCNT: case ZYDIS_MNEMONIC_TZCNT:
        case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_CVTSI2SD:
        case ZYDIS_MNEMONIC_VCVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SD: return true;
        default: return i && v[i].actions==ZYDIS_OPERAND_ACTION_READ &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_numeric_source_bits(ins)==v[i].size;
        }
    }

    // One bit per GPR byte or per 32-bit SIMD lane. Each join is a union:
    // the absence of an incoming read must hold on every explored path.
    // A local copy may be held in a non-argument XMM register.
    struct Live {
        std::array<std::uint8_t,32> lanes{};
        // CPUID only ignores ECX here if every predecessor supplies
        // a leaf with no subleaf selector (the basic leaves 0 or 1).
        bool basic_leaf=false;
        auto &operator[](unsigned i) { return lanes[i]; }
        auto operator[](unsigned i) const { return lanes[i]; }
        bool operator==(const Live &) const=default;
        void merge(const Live &other) {
            for (unsigned i=0;i<lanes.size();++i) lanes[i]|=other[i];
            basic_leaf&=other.basic_leaf;
        }
    };
    explicit EntryReads(const AbiDescriptor &desc)
        : abi(desc),gprs(desc.gprs),vectors(desc.vectors) { observed.fill(UINT32_MAX); }
    explicit EntryReads(bool sysv):EntryReads(sysv ? sysv64_abi : win64_abi) {}
    Live initial() const {
        Live live{};
        for (auto id:gprs) live[id]=255;
        std::fill_n(live.lanes.begin()+16,vectors,15);
        return live;
    }
    static unsigned bytes(ZydisRegister reg,unsigned bits) {
        if (bits>=64) return 255;
        if (bits==32) return 15;
        if (bits==16) return 3;
        return fixed_width::byte_shift(reg) ? 2 : 1;
    }
    static unsigned address_bytes(const ZydisDecodedInstruction &ins,
                                  const ZydisDecodedOperand *v,ZydisRegister reg) {
        // LEA truncates the computed address to the destination.
        // An actual load still needs every bit of its address, even
        // when the loaded scalar is only a byte.
        const unsigned bits=ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 ?
            std::min<unsigned>(ins.address_width,v[0].size) : ins.address_width;
        return bytes(reg,bits);
    }
    bool inspect(const Image &image,const FlowInstruction &op,Live &live) {
        if (op.flow==Flow::Call || op.flow==Flow::IndirectJump || op.interrupt || op.no_return) return false;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(op.ip,true),ins,v) || ins.length!=op.length) return false;
        return inspect(image,op,live,ins,v);
    }
    bool inspect(const Image &image,const FlowInstruction &op,Live &live,
                 const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,Registers *regs=nullptr) {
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
            std::fill_n(live.lanes.begin()+16,vectors,0);
            return true;
        }
        const bool clear=(m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && ins.operand_count_visible==2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].reg.value==v[1].reg.value;
        const bool vector_dst=ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            xmm_id(v[0].reg.value)>=0 && (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
        const auto effect=vector_dst ? xmm_write(ins,v,15) : XmmWrite{};
        const auto prior=live;
        auto read=[&](unsigned id,unsigned mask,unsigned index,ZydisRegister reg) {
            if (!(prior[id]&mask)) return;
            observed[id]=std::min(observed[id],op.ip);
            if (regs) regs->uses[regs->count++]={id,index,mask,prior[id]&mask,reg};
        };
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (xmm_id(a.mem.index)>=0) return false;
                for (auto base:{a.mem.base,a.mem.index})
                    if (const auto id=gpr_number(base);id>=0) read(id,address_bytes(ins,v,base),i,base);
                // Positive stack witnesses only. Consider plain scalar
                // loads, not bit strings, prefetches or masked accesses.
                if ((!i && fixed_memory_assignment(ins,v)) || i>=ins.operand_count_visible ||
                    !(a.actions&ZYDIS_OPERAND_ACTION_READ) ||
                    !a.size || a.size>64 || a.size%8) continue;
                const bool frame=frame_slot(a,ins.address_width) &&
                    (a.mem.base==ZYDIS_REGISTER_RBP || a.mem.disp.value>=abi.entry_stack());
                const auto base=gpr_number(a.mem.base);
                const bool copy=regs && base>=0 && (regs->frame_copies&(1u<<base)) &&
                    ins.address_width==64 && a.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                    a.mem.index==ZYDIS_REGISTER_NONE && (a.mem.segment==ZYDIS_REGISTER_DS || a.mem.segment==ZYDIS_REGISTER_SS);
                if (!frame && !copy) continue;
                const bool plain=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                    m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
                    m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_IMUL ||
                    xmm_load_copy(ins,v);
                if (frame && plain) direct.add({op.ip,a.size,m});
                else if (abi.shared_ordinals() && (plain || arithmetic_load(ins,v,i)))
                    extra.add({op.ip,a.size,m,xmm_numeric_source_bits(ins)==a.size});
                continue;
            }
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto r=a.reg.value;
            const bool reads=a.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
            // A complete may-read set retains a conditional destination.
            // A positive prefix witness cannot rely on a skipped write.
            const bool writes=a.actions&(regs ? ZYDIS_OPERAND_ACTION_MASK_WRITE : ZYDIS_OPERAND_ACTION_WRITE);
            if (const auto id=gpr_number(r);id>=0) {
                if (id==0 && (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    live.basic_leaf=!i && std::uint32_t(direct_gpr_literal(ins,v).value_or(UINT64_MAX))<=1;
                if (reads && !clear && !(id==1 && m==ZYDIS_MNEMONIC_CPUID && prior.basic_leaf))
                    read(id,bytes(r,a.size),i,r);
                if (writes) live[id]&=std::uint8_t(a.size>=32 ? 0u : ~bytes(r,a.size));
            } else if (const auto x=xmm_id(r);x>=0 && unsigned(x)<vectors && prior[16+x]) {
                if (r>ZYDIS_REGISTER_XMM31 || i>=ins.operand_count_visible ||
                    (vector_dst && (!effect.known || effect.masked))) return false;
                if (vector_dst) read(16+x,effect.inputs[i],i,r);
                else if (reads) read(16+x,xmm_use_lanes(ins,v,x),i,r);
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
        return std::string(abi.shared_ordinals() ? "; Win64" : "; SysV")+" entry arg regs read: "+(result.empty() ? "none" : result);
    }
};
} // namespace dfa::native
