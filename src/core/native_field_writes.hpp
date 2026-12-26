#pragma once

#include "native_function.hpp"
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

    template<class Fallthrough>
    static WinFieldWrite source(const Image &image,const FunctionCode &code,U32 ip,
                                unsigned bits,unsigned &budget,Fallthrough falls) {
        auto it=code.ops.find(ip);
        if (!budget || it==code.ops.end() || it->second.non_branch_entry || it->second.remote_label ||
            bits>64 || !bits || !supported(it->second)) return {};
        Reg reg=it->second.ops[1].reg.value;
        if (!low(reg)) return {};
        Reg frame=ZYDIS_REGISTER_NONE;
        bool need_bp=false;
        U32 pending=0;
        std::int64_t offset=0;
        U32 load=0;
        const auto mask=UINT64_MAX>>(64-bits);
        for (unsigned n=0;n<24 && budget && it!=code.ops.begin();++n) {
            --budget;
            if (it->second.incoming || it->second.non_branch_entry || it->second.remote_label) return {};
            const auto next=it->first;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            if (pc+ins.length!=next || !falls(op) || op.non_branch_entry || op.remote_label ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || restores_vector_state(m) ||
                m==ZYDIS_MNEMONIC_VZEROALL || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return {};
            const auto &dst=op.ops[0],&src=op.ops[1];
            if (frame==ZYDIS_REGISTER_RSP) {
                if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) {
                    if (offset<8) return {};
                    offset-=8;
                    continue;
                }
                if (m==ZYDIS_MNEMONIC_SUB && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    dst.reg.value==frame && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    if (src.imm.value.s<=0 || offset<src.imm.value.s) return {};
                    offset-=src.imm.value.s;
                    continue;
                }
            }
            ZydisDecodedOperand tmp[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,pc,op,tmp);
            if (!all.data()) return {};
            const auto vector=xmm_id(reg),gpr=gpr_number(reg);
            if (vector<0 && gpr<0) return {};
            for (unsigned i=0;i<all.size();++i) {
                const auto &v=all[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto r=v.reg.value;
                    if (need_bp && gpr_number(r)==gpr_number(ZYDIS_REGISTER_RBP)) {
                        if (i || r!=ZYDIS_REGISTER_RBP || m!=ZYDIS_MNEMONIC_MOV ||
                            src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value!=ZYDIS_REGISTER_RSP ||
                            (frame==ZYDIS_REGISTER_NONE && gpr==gpr_number(ZYDIS_REGISTER_RBP))) return {};
                        if (pending) return {Memory,0,pending};
                        need_bp=false;
                        if (frame==ZYDIS_REGISTER_RBP) frame=ZYDIS_REGISTER_RSP;
                        continue;
                    }
                    if (pending) continue;
                    if (frame!=ZYDIS_REGISTER_NONE) {
                        if (gpr_number(r)==gpr_number(frame)) return {};
                        continue;
                    }
                    if (vector>=0 ? xmm_id(r)!=vector : gpr_number(r)!=gpr) continue;
                    if (i || !low(r) || ins.operand_count_visible<2) return {};
                    if (vector<0 && !need_bp) {
                        if (const auto k=direct_gpr_literal(ins,op.ops)) return {Literal,*k&mask,pc};
                        if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v.size>=bits)
                            return {Literal,src.imm.value.u&mask,pc};
                    }
                    if (vector>=0 && !need_bp && (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                        ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX)) {
                        const auto lanes=bits<=32 ? 1u : 3u;
                        const auto effect=xmm_write(ins,op.ops,lanes);
                        if (effect.known && !effect.masked && effect.zero==lanes) return {Literal,0,pc};
                    }
                    if (v.size<bits || (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
                        m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD && !scalar_copy(ins,bits))) return {};
                    const auto &from=op.ops[ins.operand_count_visible-1];
                    if (from.size<bits) return {};
                    if (from.type==ZYDIS_OPERAND_TYPE_REGISTER && low(from.reg.value)) {
                        reg=from.reg.value;
                    } else if (frame_slot(from,ins.address_width)) {
                        frame=from.mem.base;
                        need_bp|=frame==ZYDIS_REGISTER_RBP;
                        offset=from.mem.disp.value;
                        load=pc;
                    } else if (from.type==ZYDIS_OPERAND_TYPE_MEMORY && from.size==bits &&
                               from.actions==ZYDIS_OPERAND_ACTION_READ && from.mem.type==ZYDIS_MEMOP_TYPE_MEM) {
                        // An exact copy through [rbp+d] also needs the
                        // caller's frame setup, even when the original
                        // object load comes after that setup.
                        if (!need_bp) return {Memory,0,pc};
                        pending=pc;
                    } else return {};
                    break;
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || frame==ZYDIS_REGISTER_NONE) continue;
                if (!frame_slot(v,ins.address_width) || v.mem.base!=frame || bit_string_index(ins,op.ops) ||
                    !v.size || v.size%8) return {};
                const auto at=v.mem.disp.value;
                if (at+v.size/8<=offset || offset+bits/8<=at) continue;
                if (i || at!=offset || v.size<bits || !supported(op) || !low(src.reg.value)) return {};
                reg=src.reg.value;
                frame=ZYDIS_REGISTER_NONE;
                break;
            }
        }
        if (it!=code.ops.begin() || it->second.incoming || need_bp) return {};
        if (frame!=ZYDIS_REGISTER_NONE) {
            if (frame==ZYDIS_REGISTER_RSP && offset>=40 && offset<=512 && offset%8==0)
                return {Stack,static_cast<unsigned>(offset),load};
            return {};
        }
        const auto id=xmm_id(reg);
        if (id>=0 && id<4) return {Vector,static_cast<unsigned>(id)};
        switch (enclosing64(reg)) {
        case ZYDIS_REGISTER_RCX: return {Gpr,1};
        case ZYDIS_REGISTER_RDX: return {Gpr,2};
        case ZYDIS_REGISTER_R8: return {Gpr,3};
        case ZYDIS_REGISTER_R9: return {Gpr,4};
        default: return {};
        }
    }
};

} // namespace dfa::native
