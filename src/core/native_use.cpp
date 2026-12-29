#include "native_use.hpp"
#include "native_function.hpp"
#include "native_liveness.hpp"
#include "native_micro_ir.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
using Reg=ZydisRegister;
Reg full(Reg r) { return enclosing64(r); }

bool ordinary(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_BITBYTE: case ZYDIS_CATEGORY_CMOV:
    case ZYDIS_CATEGORY_CONVERT: case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_FLAGOP:
    case ZYDIS_CATEGORY_LOGICAL: case ZYDIS_CATEGORY_LOGICAL_FP: case ZYDIS_CATEGORY_POP:
    case ZYDIS_CATEGORY_PUSH: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_SETCC:
    case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX:
    case ZYDIS_CATEGORY_AVX2: case ZYDIS_CATEGORY_STRINGOP:
        return true;
    case ZYDIS_CATEGORY_COND_BR: return ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN;
    case ZYDIS_CATEGORY_UNCOND_BR: return ins.mnemonic==ZYDIS_MNEMONIC_JMP;
    default: return ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64;
    }
}

using GprLive=LiveInput<std::uint64_t>;

void apply_access(GprLive &value,const MicroOp &op,unsigned id) {
    if (!op || micro::opaque(*op.ins)) return value.unknown();
    auto bits=op.gpr(id);
    // SBB r,r depends on carry alone. The two input operands cancel.
    if (op.ins->mnemonic==ZYDIS_MNEMONIC_SBB && op.ins->operand_count_visible==2 &&
        op.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.operands[0].reg.value==op.operands[1].reg.value) bits.read=0;
    value.apply(bits.read,bits.replaced);
}

// A direct call can consume private arguments. Commit only the effects
// of a verified prefix. A memory-free, straight-line return can pass
// unread bits back to the caller without replacing them.
bool callee(const Image &image,const MicroIR &ir,const FunctionOp &op,unsigned id,
            unsigned &left,GprLive &caller) {
    const auto &call=op.ins;
    if (!op.direct || !call.raw.imm[0].is_relative || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.opcode!=0xe8 || call.length!=5 || image.go_code(*op.direct)) return false;
    const auto start=*op.direct;
    auto size=image.at(start,true).size();
    bool transparent=!op.linked();
    if (auto body=image.runtime_piece(start)) {
        transparent&=body->entry==start && body->begin==start && !body->handler;
        if (body->end<=start) return false;
        size=std::min<std::size_t>(size,body->end-start);
    }
    GprLive value(caller.live);
    unsigned n=0;
    const auto finish=[&] {
        if (!image.contiguous_code(start,n) || !image.readonly_section(start,n,true) ||
            !image.loader_unchanged(start,n)) return false;
        caller.live=value.live;
        caller.observed|=value.observed;
        return true;
    };
    while (left && n<size && n<=UINT32_MAX-start) {
        --left;
        const auto op=ir.read(image,start+n);
        if (!op || !op.ins->length || op.ins->length>size-n) return false;
        n+=op.ins->length;
        const auto &ins=*op.ins;
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (transparent && ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.length==1 &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && !ins.operand_count_visible) return finish();
        if (!ordinary(ins) || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) return false;
        apply_access(value,op,id);
        if (!value.live) return finish();
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) transparent=false;
        for (const auto &arg:op.operands) {
            if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (ins.mnemonic!=ZYDIS_MNEMONIC_LEA || full(arg.mem.base)==ZYDIS_REGISTER_RSP ||
                 full(arg.mem.index)==ZYDIS_REGISTER_RSP)) transparent=false;
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && full(arg.reg.value)==ZYDIS_REGISTER_RSP)
                transparent=false;
        }
    }
    return false;
}

bool unused_register(const Image &image,const FunctionCode &code,std::uint32_t first,Reg reg,
                     bool scalar_result,unsigned allowance) {
    const auto target=full(reg);
    if (target<ZYDIS_REGISTER_RAX || target>ZYDIS_REGISTER_R15 || target==ZYDIS_REGISTER_RSP ||
        code.fragment || code.overlap) return false;
    const auto &cfg=function_cfg(image,code);
    const unsigned id=gpr_number(target);
    AbiBudget steps{allowance},graph{8*allowance};
    const auto transfer=[&](GprLive &value,unsigned pos,unsigned &left) {
        const auto &flow=cfg.instructions[pos];
        const auto it=code.ops.find(flow.ip);
        if (it==code.ops.end() || it->second.no_return) return value.unknown();
        const auto &op=it->second;
        const auto &ins=op.ins;
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) return;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible && ins.operand_width==64 &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            if (image.go_code(flow.ip) || target==ZYDIS_REGISTER_RAX ||
                (!scalar_result && target==ZYDIS_REGISTER_RDX) || nonvolatile_gpr(target,image.sysv_abi()))
                value.unknown();
            else value.live=0;
            return;
        }
        if (flow.flow==Flow::Call) {
            if (!callee(image,cfg.micro_ir(),op,id,left,value)) value.unknown();
            return;
        }
        if (!ordinary(ins)) return value.unknown();
        if (flow.flow==Flow::IndirectJump) {
            const auto sw=code.switches.find(flow.ip);
            if (sw==code.switches.end()) return value.unknown();
            const auto &t=sw->second;
            if (t.possible() || t.prefix || t.roots_only || !t.other_local.empty() ||
                t.targets.empty()) return value.unknown();
        }
        apply_access(value,micro_op(image,code,flow.ip,op),id);
    };
    return unused_bits(cfg,cfg.index_at(first),UINT64_MAX,steps,graph,transfer);
}
} // namespace

bool dead_after_branch(const Image &image,const FunctionCode &code,std::uint32_t branch_rva,Reg reg) {
    const auto it=code.ops.find(branch_rva);
    return it!=code.ops.end() && it->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
           dead_from(image,code,branch_rva,reg);
}

bool dead_from(const Image &image,const FunctionCode &code,std::uint32_t first,Reg reg,bool scalar_result) {
    return code.partial.empty() && unused_register(image,code,first,reg,scalar_result,256);
}

bool eax_nonzero_reaches_copy_or_return(const Image &image,const FunctionCode &code,std::uint32_t branch) {
    if (!image.is_elf() || !image.sysv_abi() || !code.bound || code.inferred || code.fragment ||
        code.overlap || code.windowed || !code.partial.empty()) return false;
    const auto at=code.ops.find(branch);
    if (at==code.ops.end()) return false;
    const auto &edge=at->second;
    const auto j=edge.ins.mnemonic;
    if ((j!=ZYDIS_MNEMONIC_JZ && j!=ZYDIS_MNEMONIC_JNZ) || edge.incoming || edge.non_branch_entry ||
        edge.remote_label || edge.loop_latch || !edge.direct || !edge.destination || *edge.direct<=branch) return false;
    const bool taken=j==ZYDIS_MNEMONIC_JNZ;
    const auto start=taken ? *edge.direct : branch+edge.ins.length;
    auto i=code.ops.find(start);
    if (i==code.ops.end() || i->second.incoming!=unsigned(taken)) return false;
    if (taken) {
        // A known branch target must not also be reachable by falling
        // through from another block. Ignore only unreachable NOP padding.
        auto boundary=i;
        for (unsigned n=0;boundary!=code.ops.begin();++n) {
            const auto prev=std::prev(boundary);
            if (std::uint64_t(prev->first)+prev->second.ins.length!=boundary->first) break;
            const auto &op=prev->second;
            if (op.no_return || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                terminal_instruction(op.ins,image.pe.subsystem)) break;
            if (n==7 || op.ins.mnemonic!=ZYDIS_MNEMONIC_NOP || op.incoming || op.non_branch_entry ||
                op.remote_label) return false;
            boundary=prev;
        }
    }
    ZyanU32 local_flags=0;
    auto next=start;
    for (unsigned n=0;n<16 && i!=code.ops.end();++n,++i) {
        const auto &[ip,op]=*i;
        const auto &ins=op.ins;
        if (ip!=next || op.incoming!=(n ? 0u : unsigned(taken)) || op.non_branch_entry || op.remote_label ||
            op.loop_head || op.loop_latch || op.no_return || image.go_code(ip) || code.transfers.contains(ip)) return false;
        next=ip+ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET)
            return !ins.operand_count_visible && ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            // Select only its physical fall-through, with freshly defined
            // flags unrelated to the original EAX test. No joins or backedges.
            if (!ordinary(ins) || !op.direct || !op.destination || *op.direct<=ip ||
                !ins.cpu_flags || !ins.cpu_flags->tested || (ins.cpu_flags->tested&~local_flags)) return false;
            continue;
        }
        if (!ordinary(ins) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto args=data_operands(image,ip,op,all);
        if (!args.data()) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2) {
            const auto &dst=args[0],&src=args[1];
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && full(src.reg.value)==ZYDIS_REGISTER_RAX &&
                src.actions==ZYDIS_OPERAND_ACTION_READ && dst.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                (src.size==32 || src.size==64) && dst.size==src.size &&
                ((dst.type==ZYDIS_OPERAND_TYPE_REGISTER && full(dst.reg.value)!=ZYDIS_REGISTER_RAX &&
                  full(dst.reg.value)!=ZYDIS_REGISTER_RSP) ||
                 (dst.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                  (dst.mem.segment==ZYDIS_REGISTER_DS || dst.mem.segment==ZYDIS_REGISTER_SS))))
                return true;
        }
        for (const auto &arg:args)
            if ((arg.type==ZYDIS_OPERAND_TYPE_REGISTER && full(arg.reg.value)==ZYDIS_REGISTER_RAX) ||
                (arg.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                 (full(arg.mem.base)==ZYDIS_REGISTER_RAX || full(arg.mem.index)==ZYDIS_REGISTER_RAX))) return false;
        if (const auto *f=ins.cpu_flags) {
            if (f->tested&~local_flags) return false;
            local_flags=(local_flags|f->modified|f->set_0|f->set_1)&~f->undefined;
        }
    }
    return false;
}


bool dead_after_arm(const Image &image,const FunctionCode &code,std::uint32_t ip,Reg reg) {
    // A loop may revisit the entire dispatch before the next write.
    // Reserve this wider proof for compacting the selected layout.
    return code.partial.empty() && unused_register(image,code,ip,reg,false,1024);
}

bool dead_after_dispatch(const Image &image,const FunctionCode &code,std::uint32_t ip,Reg reg) {
    return code.partial.empty() && unused_register(image,code,ip,reg,false,1024);
}

bool unused_in_case(const Image &image,const FunctionCode &code,std::uint32_t ip,Reg reg) {
    return (code.partial.empty() || (code.partial=="interrupt transfer" &&
            code.breakpoints!=FunctionCode::Breakpoints::Unknown)) && unused_register(image,code,ip,reg,false,256);
}
} // namespace dfa::native
