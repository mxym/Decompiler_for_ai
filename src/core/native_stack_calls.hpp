#pragma once
#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"

namespace dfa::native {
struct CallInputs;
struct WinCallTrial;

struct Win64Setup {
    const FlowInstruction &flow;
    const FunctionOp *row;
    const ZydisDecodedInstruction &ins;
    const ZydisDecodedOperand *ops;
    unsigned index,depth;

    int destination() const {
        if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return -1;
        const auto id=gpr_number(ops[0].reg.value);
        return id==4 ? -1 : id;
    }
    // Physical bits kept by an in-place copy. A 32-bit address
    // calculation clears the upper half even with a 64-bit destination.
    static unsigned self_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
        if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return 0;
        const auto &to=ops[0],&from=ops[1];
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV)
            return from.type==ZYDIS_OPERAND_TYPE_REGISTER && from.reg.value==to.reg.value ? to.size : 0;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA || from.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            from.mem.index!=ZYDIS_REGISTER_NONE || from.mem.disp.value ||
            gpr_number(from.mem.base)!=gpr_number(to.reg.value)) return 0;
        return std::min<unsigned>(to.size,ins.address_width);
    }
    bool integer_move() const {
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2) return false;
        const auto &to=ops[0],&from=ops[1];
        return to.type==ZYDIS_OPERAND_TYPE_REGISTER && to.actions==ZYDIS_OPERAND_ACTION_WRITE &&
            (to.size==32 || to.size==64) && (from.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (from.reg.value!=to.reg.value && gpr_number(from.reg.value)!=4));
    }
    enum class Store { Unknown, Fixed, Flag, Move, Vector };
    static Store store(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops);

    // Inspect contiguous predecessors in the frozen graph. A preceding
    // CALL can be a reset boundary but is never crossed. Rendered rows
    // keep their own operands and additional entry barriers. A raw
    // owner instead supplies physical operand data from the graph.
    // A local entry audit stops *before* spending at a branch target
    // or the entry itself, and checks prefixes at the physical use.
    template<class Visit>
    static const FlowInstruction *before(const Image &image,const FunctionCFG &cfg,unsigned at,
                                         unsigned limit,unsigned &work,Visit visit,const FunctionCode *code=nullptr,
                                         const FlowListing *local=nullptr) {
        const auto rows=cfg.instructions;
        if (at>=rows.size()) return nullptr;
        decltype(FunctionCode::ops)::const_iterator decoded{};
        if (code) decoded=code->ops.find(rows[at].ip);
        for (unsigned depth=0;depth<limit && work;++depth) {
            if (local && (!at || std::ranges::binary_search(local->labels,rows[at].ip))) break;
            --work;
            if (!at) break;
            const auto &line=rows[--at];
            if (std::uint64_t(line.ip)+line.length!=rows[at+1].ip) break;
            const FunctionOp *source=nullptr;
            if (code) {
                if (decoded==code->ops.end() || decoded==code->ops.begin() || decoded->second.incoming ||
                    decoded->second.non_branch_entry || decoded->second.remote_label || line.stops()) break;
                source=&(--decoded)->second;
                if (decoded->first!=line.ip || source->ins.length!=line.length) break;
            }
            if (line.flow==Flow::Call) return &line;
            if (line.flow!=Flow::Next && line.flow!=Flow::Conditional) break;
            if (source) {
                if (!visit(Win64Setup{line,source,source->ins,source->ops,at,depth})) break;
            } else {
                const auto op=cfg.micro_ir().read(image,line.ip,line.length);
                if (!op || (!local && (op.ins->address_width!=64 ||
                    (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))) ||
                    !visit(Win64Setup{line,nullptr,*op.ins,op.operands.data(),at,depth})) break;
            }
        }
        return nullptr;
    }
};

// A single full-width GPR copy at an exact outgoing RSP offset.
// Save and reload evidence must agree on the physical register.
inline ZydisRegister win64_rsp_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                                    bool load,std::int64_t offset) {
    if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 || ins.address_width!=64 ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return ZYDIS_REGISTER_NONE;
    const auto &mem=ops[load],&reg=ops[!load];
    if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.size!=64 || mem.mem.base!=ZYDIS_REGISTER_RSP ||
        mem.mem.index!=ZYDIS_REGISTER_NONE || mem.mem.disp.value!=offset ||
        reg.type!=ZYDIS_OPERAND_TYPE_REGISTER || reg.size!=64 || gpr_number(reg.reg.value)<0)
        return ZYDIS_REGISTER_NONE;
    return reg.reg.value;
}

// A copy into a nonvolatile position can save an argument while
// leaving it available at the next call, just like a stack spill.
inline bool preserved_destination(const ZydisDecodedOperand &dst) {
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
    const auto reg=enclosing64(dst.reg.value);
    return win64_nonvolatile_gpr(reg) ||
        (dst.reg.value>=ZYDIS_REGISTER_XMM6 && dst.reg.value<=ZYDIS_REGISTER_XMM15);
}

// Shared by the local instruction view and the full caller replay.
inline bool pushed_literal(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    return ins.mnemonic==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64 &&
        ins.operand_count_visible==1 && ops[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        ((ins.opcode==0x6a && ins.length==2 && ins.raw.imm[0].size==8) ||
         (ins.opcode==0x68 && ins.length==5 && ins.raw.imm[0].size==32));
}

inline std::uint64_t pushed_number(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    const auto imm=ops[0].imm.value.u;
    return static_cast<std::uint64_t>(ins.length==2 ? std::int8_t(imm) : std::int32_t(imm));
}

inline std::uint64_t pushed_number(const FunctionOp &push) {
    return pushed_number(push.ins,push.ops);
}

inline bool popped_gpr(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    return ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_count_visible==1 &&
        ins.length<=2 && ins.opcode>=0x58 && ins.opcode<=0x5f &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
        ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].size==64 &&
        gpr_number(ops[0].reg.value)>=0 && ops[0].reg.value!=ZYDIS_REGISTER_RSP;
}

inline bool between_stack_copies(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (!visible_data(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &v=ops[i];
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)==4) return false;
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
            gpr_number(v.mem.base)==4 || gpr_number(v.mem.index)==4)) return false;
    }
    return true;
}

enum class StackContinuation { Unknown, Read, Restored };
StackContinuation stack_continuation(const Image &,const FunctionCode &,std::uint32_t pc,
                                     std::uint32_t writer,unsigned offset,unsigned bits);
// A result guard can bypass the reload on the failure arm. Use this
// only with an independent, complete audit of all callee inputs.
bool guarded_stack_reload(const Image &,const FunctionCode &,std::uint32_t pc,
                          std::uint32_t writer,unsigned offset,unsigned bits,int frame_base);

struct StackCallCache;
enum class RegisterPeer { Unknown, Group, Pointer, Competing, Split };
RegisterPeer confirm_register_peer(const Image &,const FunctionCFG &,std::uint32_t pc,
                                   const WinCallTrial &,std::shared_ptr<const StackCallCache> &cache);
bool confirm_forwarded_peer(const Image &,const FunctionCFG &,std::uint32_t pc,const WinCallTrial &,
                            unsigned count,std::shared_ptr<const StackCallCache> &cache);
bool confirm_stack_peer(const Image &,const FunctionCFG &,std::uint32_t pc,
                        const WinCallTrial &,unsigned &seen,std::shared_ptr<const StackCallCache> &cache);

// One analysis per caller. The function's register and stack evidence
// is independent of the order in which call sites are displayed.
class WinStackCalls {
    struct Index;
    std::unique_ptr<Index> index;
public:
    WinStackCalls();
    ~WinStackCalls();

    // A prior indirect store may initialize the next argument. Only
    // an exact frame alias can contradict an otherwise complete group.
    bool extra(const Image &,const FunctionCode &,std::uint32_t entry,const CallWindow *,
               std::uint32_t pc,const CallInputs &layout);

    // A fixed Win64 import still needs the actual setup on every edge.
    bool imported(const Image &,const FunctionCode &,std::uint32_t entry,
                  std::uint32_t pc,FunctionCode::KnownCall &call);

    bool bind_registers(const Image &,const FunctionCode &,std::uint32_t entry,
                        const CallWindow *,std::uint32_t pc,CallInputs &,
                        FunctionCode::KnownCall &call,bool setup);

    // A successful check replaces only the layout at this instruction.
    // The target's cached input summary is never strengthened here.
    bool bind(const Image &image,const FunctionCode &code,std::uint32_t entry,
              const CallWindow *window,std::uint32_t pc,CallInputs &layout,
              FunctionCode::KnownCall &call);
};
} // namespace dfa::native
