#pragma once
#include "native_function.hpp"

namespace dfa::native::ir {
// One row holds at most a save bank or a handful of GPR assignments.
// Stop before the first unavailable, dependent or discontiguous input.
struct MoveGroup {
    static constexpr unsigned memory_limit=12, register_limit=5; // operations
    unsigned count=1;
    bool saved=false;
};

inline MoveGroup memory_moves(const FunctionOp &first,auto get) {
    MoveGroup result;
    const unsigned m=first.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
    const auto &mem=first.ops[m];
    if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || (mem.size!=32 && mem.size!=64)) return result;
    const auto base=mem.mem.base;
    if (base<ZYDIS_REGISTER_RAX || base>ZYDIS_REGISTER_R15) return result;
    const auto stride=static_cast<int>(mem.size/8);
    unsigned used=0;
    int step=0;
    for (unsigned j=0;j<MoveGroup::memory_limit;++j) {
        const auto *row=get(j);
        if (!row) break;
        const auto &next=*row;
        const auto &v=next.op->ops[m],&r=next.op->ops[1-m];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.base!=base || v.mem.index!=ZYDIS_REGISTER_NONE || v.size!=mem.size ||
            (v.mem.segment!=ZYDIS_REGISTER_SS && v.mem.segment!=ZYDIS_REGISTER_DS)) break;
        // Stores can reuse their source. Loads must preserve the
        // base and every earlier destination in this list.
        if (r.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto full=enclosing64(r.reg.value);
            if (r.size!=v.size || full<ZYDIS_REGISTER_RAX || full>ZYDIS_REGISTER_R15 ||
                full==ZYDIS_REGISTER_RSP || (m && full==base)) break;
            const auto bit=1u<<(full-ZYDIS_REGISTER_RAX);
            if (m && (used&bit)) break;
            used|=bit;
        } else if (m || r.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || r.imm.is_relative) break;
        const auto delta=v.mem.disp.value-mem.mem.disp.value;
        if (j==1) step=delta<0 ? -stride : stride;
        if (delta!=static_cast<int>(j)*step) break;
        result.saved|=next.saved_input;
        result.count=j+1;
    }
    return result;
}

// Repeated reads are fine. Check every alias of an earlier write.
inline unsigned register_moves(auto get) {
    unsigned n=0,used=0,written=0;
    for (;n<MoveGroup::register_limit;++n) {
        const auto *row=get(n);
        if (!row) break;
        const auto &next=*row;
        const auto &d=next.op->ops[0],&s=next.op->ops[1];
        if (d.type!=ZYDIS_OPERAND_TYPE_REGISTER || s.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            d.size<32 || d.size!=s.size || next.saved_input || next.result_bits || next.has_action()) break;
        const int dst=gpr_number(d.reg.value),src=gpr_number(s.reg.value);
        if (dst<0 || src<0 || dst>=16 || src>=16 || dst==4 || src==4 || dst==src ||
            (used&(1u<<dst)) || (written&(1u<<src))) break;
        used|=(1u<<dst)|(1u<<src);
        written|=1u<<dst;
    }
    return n;
}
void ordered_moves(const Image &,const FunctionCode &,FunctionBody &);
} // namespace dfa::native::ir
