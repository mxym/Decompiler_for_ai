#pragma once
#include "native_abi_summary.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include <climits>

namespace dfa::native {
// Validate the same physical prologue for a caller and its direct
// helpers. Only the pointer-frame proof establishes a usable RBP bias.
// Graph users separately reject edges into the allocated prefix.
inline Image::StackAllocation win64_frame_prefix(const Image &image,std::uint32_t entry,
                                                std::uint32_t end,int *bias=nullptr) {
    if (end<=entry) return {};
    if (auto f=image.fixed_stack_allocation(end-1)) return *f;
    if (auto fp=checked_pointer_frame(image,entry,end)) {
        if (bias) *bias=static_cast<int>(fp->bias);
        return {entry,fp->body,end,fp->bytes,fp->probe_call,fp->first_save};
    }
    return outgoing_prefix(image,entry,end);
}

// The conventional nonvolatile bank is usable only behind a real
// allocation. An unwind extent alone can also describe a broken leaf.
inline bool win64_allocated_frame(const Image &image,std::uint32_t entry,std::uint32_t end,AbiBudget &work) {
    const auto frame=win64_frame_prefix(image,entry,end);
    return frame.begin==entry && frame.end==end && frame.body>entry && frame.body<end &&
        frame.bytes && !frame.probe_call && work.spend(frame.body-entry);
}

// Offsets relative to the incoming stack pointer. Reusing RBP as a
// saved integer drops its relation without disturbing a known RSP.
struct AbiFrame {
    static constexpr int none=INT_MAX;
    int sp=0,bp=none;
    bool operator==(const AbiFrame &) const=default;
    // Stay in a signed interval with room for one full operand.
    static int offset(int base,std::int64_t disp) {
        if (base==none || disp<INT_MIN || disp>INT_MAX || disp+base<INT_MIN+64 || disp+base>0x3fffffff)
            return none;
        return int(base+disp);
    }
    int address(const ZydisDecodedOperand &a) const {
        return offset(a.mem.base==ZYDIS_REGISTER_RSP ? sp : bp,a.mem.disp.value);
    }
    bool step(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,bool caller=false) {
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_count_visible!=1 || ins.operand_width!=64) return false;
            if (m==ZYDIS_MNEMONIC_POP) {
                if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].reg.value==ZYDIS_REGISTER_RSP) return false;
                if (v[0].reg.value==ZYDIS_REGISTER_RBP) bp=none;
            }
            sp=offset(sp,m==ZYDIS_MNEMONIC_PUSH ? -8 : 8);
        } else if (m==ZYDIS_MNEMONIC_LEAVE && ins.operand_width==64) {
            sp=offset(bp,8);
            bp=none;
        } else {
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &a=v[i];
                if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto id=gpr_number(a.reg.value);
                if (id!=4 && id!=5) continue;
                int value=none;
                if (!i && ins.operand_count_visible==2 && a.size==64) {
                    const auto &b=v[1];
                    if (m==ZYDIS_MNEMONIC_MOV && b.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        if (b.reg.value==ZYDIS_REGISTER_RSP) value=sp;
                        if (b.reg.value==ZYDIS_REGISTER_RBP) value=bp;
                    } else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                               b.mem.index==ZYDIS_REGISTER_NONE &&
                               (b.mem.base==ZYDIS_REGISTER_RSP || b.mem.base==ZYDIS_REGISTER_RBP)) {
                        value=address(b);
                    } else if (id==4 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                               b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ins.raw.imm[0].size<=32) {
                        value=offset(sp,m==ZYDIS_MNEMONIC_ADD ? b.imm.value.s : -b.imm.value.s);
                    }
                }
                // In callers compiled without a frame pointer, RBP is
                // routinely reused as a saved GPR. Lose just the RBP
                // relation. RSP-relative evidence remains exact, unknown
                // RBP stores still invalidate the submitted stack area,
                // and LEAVE or a restore from this RBP still fails.
                if (value==none && (id==4 || !caller)) return false;
                (id==4 ? sp : bp)=value;
            }
        }
        return sp<=0 && sp%8==0;
    }
};
} // namespace dfa::native
