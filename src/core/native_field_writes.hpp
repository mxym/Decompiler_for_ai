#pragma once

#include "native_abi.hpp"
#include "native_frame.hpp"
#include "native_memory_ssa.hpp"
#include "native_xmm.hpp"

namespace dfa::native {

// Follow only the bits of a single store. A narrower producer, an
// unverified predecessor or an overlapping stack store ends the proof.
// These values never become pointers, call arguments or field types.
struct WinFieldWrite {
    using Reg=ZydisRegister;
    using U32=std::uint32_t;
    enum Kind { Unknown, Gpr, Vector, Stack, Literal, Memory } kind=Unknown;
    std::uint64_t value=0;
    U32 site=0;

    static bool low(Reg r) {return r<ZYDIS_REGISTER_AH || r>ZYDIS_REGISTER_BH;}
    static bool scalar_copy(const ZydisDecodedInstruction &ins,unsigned bits) {
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX)
            return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_VMOVSS:
        case ZYDIS_MNEMONIC_MOVD: case ZYDIS_MNEMONIC_VMOVD: return bits<=32;
        case ZYDIS_MNEMONIC_MOVSD: case ZYDIS_MNEMONIC_VMOVSD:
        case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_VMOVQ: return bits<=64;
        default: return xmm_full_copy(ins);
        }
    }
    static bool supported(const FunctionOp &op) {
        const auto &dst=op.ops[0],&src=op.ops[1];
        return op.ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
               dst.mem.type==ZYDIS_MEMOP_TYPE_MEM && dst.mem.index==ZYDIS_REGISTER_NONE &&
               dst.actions==ZYDIS_OPERAND_ACTION_WRITE && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
               (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV ||
                (scalar_copy(op.ins,dst.size) && xmm_store_copy(op.ins,op.ops)));
    }

    static WinFieldWrite source(const auto &caller,U32 ip,const FunctionOp &store,unsigned bits,unsigned &budget) {
        if (!budget || store.non_branch_entry || store.remote_label || bits>64 || !bits || !supported(store)) return {};
        Reg reg=store.ops[1].reg.value;
        if (!low(reg)) return {};
        Reg frame=ZYDIS_REGISTER_NONE;
        bool need_bp=false;
        U32 pending=0,load=0;
        MemoryUse use{0,bits};
        const auto mask=UINT64_MAX>>(64-bits);
        WinFieldWrite result;
        const auto finish=[&](WinFieldWrite value) { result=value; return false; };
        const bool entry=caller.setup(ip,24,budget,[&](U32 pc,const FunctionOp &op,auto all) {
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            if (restores_vector_state(m) || m==ZYDIS_MNEMONIC_VZEROALL ||
                (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return false;
            const auto &src=op.ops[1];
            if (frame==ZYDIS_REGISTER_RSP) {
                const auto n=m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64 ? 8u : immediate_frame_bytes(ins,op.ops);
                if (n) {
                    if (use.address<n) return false;
                    use.address-=n;
                    return true;
                }
            }
            const auto vector=xmm_id(reg),gpr=gpr_number(reg);
            if (vector<0 && gpr<0) return false;
            for (unsigned i=0;i<all.size();++i) {
                const auto &v=all[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto r=v.reg.value;
                    if (need_bp && gpr_number(r)==gpr_number(ZYDIS_REGISTER_RBP)) {
                        if (i || !copy_stack_base(ins,op.ops) ||
                            (frame==ZYDIS_REGISTER_NONE && gpr==gpr_number(ZYDIS_REGISTER_RBP))) return false;
                        if (pending) return finish({Memory,0,pending});
                        need_bp=false;
                        if (frame==ZYDIS_REGISTER_RBP) frame=ZYDIS_REGISTER_RSP;
                        continue;
                    }
                    if (pending) continue;
                    if (frame!=ZYDIS_REGISTER_NONE) {
                        if (gpr_number(r)==gpr_number(frame)) return false;
                        continue;
                    }
                    if (vector>=0 ? xmm_id(r)!=vector : gpr_number(r)!=gpr) continue;
                    if (i || !low(r) || ins.operand_count_visible<2) return false;
                    if (vector<0 && !need_bp) {
                        if (const auto k=direct_gpr_literal(ins,op.ops)) return finish({Literal,*k&mask,pc});
                        if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v.size>=bits)
                            return finish({Literal,src.imm.value.u&mask,pc});
                    }
                    if (vector>=0 && !need_bp && (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                        ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX)) {
                        const auto lanes=bits<=32 ? 1u : 3u;
                        const auto effect=xmm_write(ins,op.ops,lanes);
                        if (effect.known && !effect.masked && effect.zero==lanes) return finish({Literal,0,pc});
                    }
                    if (v.size<bits || (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
                        m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD && !scalar_copy(ins,bits))) return false;
                    const auto &from=op.ops[ins.operand_count_visible-1];
                    if (from.size<bits) return false;
                    if (from.type==ZYDIS_OPERAND_TYPE_REGISTER && low(from.reg.value)) {
                        reg=from.reg.value;
                    } else if (frame_slot(from,ins.address_width)) {
                        frame=from.mem.base;
                        need_bp|=frame==ZYDIS_REGISTER_RBP;
                        use.address=from.mem.disp.value;
                        load=pc;
                    } else if (from.type==ZYDIS_OPERAND_TYPE_MEMORY && from.size==bits &&
                               from.actions==ZYDIS_OPERAND_ACTION_READ && from.mem.type==ZYDIS_MEMOP_TYPE_MEM) {
                        // An exact copy through [rbp+d] also needs the
                        // caller's frame setup, even when the original
                        // object load comes after that setup.
                        if (!need_bp) return finish({Memory,0,pc});
                        pending=pc;
                    } else return false;
                    break;
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || frame==ZYDIS_REGISTER_NONE) continue;
                if (!frame_slot(v,ins.address_width) || v.mem.base!=frame || bit_string_index(ins,op.ops) ||
                    !v.size || v.size%8) return false;
                const MemoryDef write{v.mem.disp.value,v.size/8};
                const auto alias=write.alias(use);
                if (alias==AliasClass::NoAlias) continue;
                if (i || alias!=AliasClass::MustAlias || write.address!=use.address ||
                    !supported(op) || !low(src.reg.value)) return false;
                reg=src.reg.value;
                frame=ZYDIS_REGISTER_NONE;
                break;
            }
            return true;
        });
        if (!entry || need_bp) return result;
        if (frame!=ZYDIS_REGISTER_NONE) {
            if (frame==ZYDIS_REGISTER_RSP && use.address>=win64_abi.entry_stack() && use.address<=512 && use.address%8==0)
                return {Stack,static_cast<unsigned>(use.address),load};
            return {};
        }
        const auto id=xmm_id(reg),arg=win64_abi.ordinal(gpr_number(reg));
        if (id>=0 && unsigned(id)<win64_abi.vectors) return {Vector,static_cast<unsigned>(id)};
        if (arg>=0) return {Gpr,static_cast<unsigned>(arg+1)};
        return {};
    }
};

} // namespace dfa::native
