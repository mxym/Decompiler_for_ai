#pragma once
#include "value_projection.hpp"
#include "total_integer.hpp"

namespace dfa::native::ir {
inline bool word(const ZydisDecodedOperand &v) {
    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || (v.size!=32 && v.size!=64)) return false;
    const auto id=gpr_number(v.reg.value);
    return id>=0 && id<16 && id!=4;
}

// The high half tracks explicit consumers that can see undefined flags.
inline bool visible_flags(const FunctionOp &op,const MicroOp &ir) {
    return ((op.live_flags_after>>16)|op.live_flags_after)&ir.flags().written;
}

// Only total integer steps may separate a definition from its new
// evaluation point. A protected call or a potentially faulting load can
// expose the state even when every normal successor overwrites it.
inline bool transparent(const FlowInstruction &item,const MicroOp &ir) {
    if (item.flow==Flow::Jump || item.flow==Flow::Conditional)
        return item.target!=FunctionCFG::absent && ir && plain(*ir.ins);
    if (item.flow!=Flow::Next) return false;
    return total_integer(ir);
}

struct ScalarProjection : ValueProjection {
    using ValueProjection::ValueProjection;
    bool editable(Index p) const {
        const auto i=visible[p];
        return i!=missing && !locked[i] && input[i].count==1 &&
            !body.ordered_inputs.contains(input[i].rva) &&
            !code.intersects_dispatch(input[i].rva,std::uint64_t(input[i].rva)+input[i].op->ins.length);
    }

    void reuse();
};
} // namespace dfa::native::ir
