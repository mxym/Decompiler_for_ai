#include "native_use.hpp"
#include "native_function.hpp"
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

// Conditional writes and instructions with undefined results cannot prove
// that every bit of the enclosing register has been replaced.
bool replaces(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVBE: case ZYDIS_MNEMONIC_MOVD:
    case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_POP:
    case ZYDIS_MNEMONIC_CDQ: case ZYDIS_MNEMONIC_CQO: case ZYDIS_MNEMONIC_IMUL:
        return true;
    default: return false;
    }
}

enum class Effect { Continue, Dead, Unproved };
Effect operands(const ZydisDecodedInstruction &ins,std::span<const ZydisDecodedOperand> args,Reg target) {
    const auto m=ins.mnemonic;
    if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && ins.operand_count_visible==2 &&
        args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        args[0].reg.value==args[1].reg.value && args[0].size>=32 && full(args[0].reg.value)==target)
        return Effect::Dead;
    // Check every read before accepting a write, including the address
    // input of a load that writes its own base register.
    bool killed=false;
    for (const auto &v:args) {
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (full(v.mem.base)==target || full(v.mem.index)==target))
            return Effect::Unproved;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || full(v.reg.value)!=target) continue;
        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) return Effect::Unproved;
        if (v.actions==ZYDIS_OPERAND_ACTION_WRITE && v.size>=32 && replaces(m)) killed=true;
    }
    return killed ? Effect::Dead : Effect::Continue;
}

// A direct call can consume private arguments. Allow an old register to die
// only at an unconditional overwrite in the actual straight-line prefix.
// Even a near return with no reads can pass the original bits back.
Effect callee(const Image &image,const FunctionOp &op,Reg target,unsigned &left) {
    const auto &call=op.ins;
    if (!op.direct || !call.raw.imm[0].is_relative || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.opcode!=0xe8 || call.length!=5 || image.go_code(*op.direct)) return Effect::Unproved;
    auto bytes=image.at(*op.direct,true);
    const auto available=bytes.size();
    for (unsigned n=0;n<16 && left && !bytes.empty();++n) {
        --left;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(bytes,ins,args)) break;
        bytes=bytes.subspan(ins.length);
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (!ordinary(ins) || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
        const auto effect=operands(ins,{args,ins.operand_count},target);
        if (effect==Effect::Unproved) break;
        if (effect==Effect::Dead)
            return image.contiguous_code(*op.direct,available-bytes.size()) ? Effect::Dead : Effect::Unproved;
    }
    return Effect::Unproved;
}

Effect access(const Image &image,std::uint32_t ip,const FunctionOp &op,Reg target,bool scalar_result,unsigned &left) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    if (op.no_return) return Effect::Unproved;
    if (m==ZYDIS_MNEMONIC_NOP) return Effect::Continue;
    if (m==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible && ins.operand_width==64 &&
        ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
        // Preserve both potential result registers unless reliable debug
        // information identifies an ordinary single-register result.
        return image.go_code(ip) || target==ZYDIS_REGISTER_RAX || (!scalar_result && target==ZYDIS_REGISTER_RDX) ||
               nonvolatile_gpr(target,image.sysv_abi())
            ? Effect::Unproved : Effect::Dead;
    }
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) return callee(image,op,target,left);
    if (!ordinary(ins)) return Effect::Unproved;
    ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
    // The function cache has only visible operands. Recover implicit
    // dependencies such as CL in a variable shift or AH in SAHF.
    const auto args=data_operands(image,ip,op,all);
    if (!args.data()) return Effect::Unproved;
    return operands(ins,args,target);
}
} // namespace

bool dead_after_branch(const Image &image,const FunctionCode &code,std::uint32_t branch_rva,Reg reg) {
    const auto it=code.ops.find(branch_rva);
    return it!=code.ops.end() && it->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
           dead_from(image,code,branch_rva,reg);
}

template<unsigned MaxPaths=16,bool FindReturn=false>
static bool dead_in_graph(const Image &image,const FunctionCode &code,std::uint32_t first,Reg reg,bool scalar_result) {
    const auto target=full(reg);
    if (target<ZYDIS_REGISTER_RAX || target>ZYDIS_REGISTER_R15 || target==ZYDIS_REGISTER_RSP ||
        code.fragment || code.overlap) return false;
    // A path stops at its first proven overwrite. Every queued address
    // thus has the same live input and needs to be followed only once.
    std::array<std::uint32_t,MaxPaths> work;
    work[0]=first;
    unsigned size=1,left=4*MaxPaths;
    for (unsigned n=0;n<size;++n) {
        auto i=code.ops.find(work[n]);
        if (i==code.ops.end()) {
            if constexpr (FindReturn) continue;
            return false;
        }
        for (;;) {
            if (!left) return false;
            --left;
            const auto &[ip,op]=*i;
            const auto kind=op.ins.meta.category;
            if constexpr (FindReturn) {
                const auto &ins=op.ins;
                if (op.no_return || image.go_code(ip)) break;
                if (ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible &&
                    ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                    return true;
                if (ins.mnemonic!=ZYDIS_MNEMONIC_NOP) {
                    // Do not follow calls (including a recursive next
                    // iteration), unknown instructions or partial writes.
                    if (!ordinary(ins)) break;
                    ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
                    const auto args=data_operands(image,ip,op,all);
                    if (!args.data() || std::any_of(args.begin(),args.end(),[&](const auto &arg) {
                        return arg.type==ZYDIS_OPERAND_TYPE_REGISTER && full(arg.reg.value)==target &&
                               (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
                    })) break;
                }
            } else {
                const auto effect=access(image,ip,op,target,scalar_result,left);
                if (effect==Effect::Unproved) return false;
                if (effect==Effect::Dead) break;
            }
            if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!op.direct || !op.destination) {
                    if constexpr (FindReturn) break;
                    return false;
                }
                const auto end=work.begin()+size;
                if (std::find(work.begin(),end,*op.direct)==end) {
                    if (size==work.size()) return false;
                    work[size++]=*op.direct;
                }
                if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
            }
            ++i;
            if (i==code.ops.end() || std::uint64_t(ip)+op.ins.length!=i->first) {
                if constexpr (FindReturn) break;
                return false;
            }
        }
    }
    return !FindReturn;
}

bool dead_from(const Image &image,const FunctionCode &code,std::uint32_t first,Reg reg,bool scalar_result) {
    return code.partial.empty() && dead_in_graph(image,code,first,reg,scalar_result);
}

bool rax_reaches_return(const Image &image,const FunctionCode &code,std::uint32_t ip) {
    return code.partial.empty() && dead_in_graph<16,true>(image,code,ip,ZYDIS_REGISTER_RAX,false);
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
    if (i==code.ops.end() || bool(i->second.incoming)!=taken) return false;
    bool shared_tail=taken && i->second.incoming>1;
    if (taken && !shared_tail) {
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
                op.remote_label) {
                shared_tail=true;
                break;
            }
            boundary=prev;
        }
    }
    // Other entries do not affect the selected nonzero edge. They do
    // rule out the general copy/branch walk: prove only a near RET
    // through a physically neutral epilogue already in the same graph.
    if (shared_tail && (code.resume_rva || !code.switches.empty() || !code.jumps.empty())) return false;
    ZyanU32 local_flags=0;
    auto next=start;
    for (unsigned n=0;n<16 && i!=code.ops.end();++n,++i) {
        const auto &[ip,op]=*i;
        const auto &ins=op.ins;
        if (ip!=next || (n && op.incoming) || op.non_branch_entry || op.remote_label ||
            op.loop_head || op.loop_latch || op.no_return || image.go_code(ip) || code.transfers.contains(ip)) return false;
        next=ip+ins.length;
        if (shared_tail) {
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.stack_width!=64 || ins.address_width!=64 ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                    ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE)))
                return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET)
                return ins.length==1 && !ins.operand_count_visible && ins.operand_width==64 &&
                    ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            const auto &dst=op.ops[0];
            if (ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_count_visible==1 &&
                ins.operand_width==64 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==64 &&
                dst.actions==ZYDIS_OPERAND_ACTION_WRITE && dst.reg.value>ZYDIS_REGISTER_RAX &&
                dst.reg.value<=ZYDIS_REGISTER_R15 && dst.reg.value!=ZYDIS_REGISTER_RSP) continue;
            if (ins.mnemonic==ZYDIS_MNEMONIC_ADD && ins.operand_count_visible==2 &&
                ins.operand_width==64 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==64 &&
                dst.reg.value==ZYDIS_REGISTER_RSP && dst.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !op.ops[1].imm.is_relative &&
                op.ops[1].imm.value.s>0 && op.ops[1].imm.value.s<=4096) continue;
            return false;
        }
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
    return code.partial.empty() && dead_in_graph<64>(image,code,ip,reg,false);
}

bool unused_in_case(const Image &image,const FunctionCode &code,std::uint32_t ip,Reg reg) {
    return (code.partial.empty() || (code.partial=="interrupt transfer" &&
            code.breakpoints!=FunctionCode::Breakpoints::Unknown)) && dead_in_graph(image,code,ip,reg,false);
}
} // namespace dfa::native
