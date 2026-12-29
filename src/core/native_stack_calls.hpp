#pragma once
#include "native_function.hpp"
#include "native_decode.hpp"

namespace dfa::native {
struct CallInputs;
struct WinCallTrial;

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

inline std::uint64_t pushed_number(const FunctionOp &push) {
    const auto imm=push.ops[0].imm.value.u;
    return static_cast<std::uint64_t>(push.ins.length==2 ? std::int8_t(imm) : std::int32_t(imm));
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
struct FunctionCFG;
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
