#pragma once
#include "native_abi.hpp"
#include "native_callback_lanes.hpp"
#include "native_xref_decode.hpp"
#include <algorithm>

namespace dfa::native::xref {
// A value is one complete qword. The domain that produces its ID
// distinguishes fresh loads, literal RVAs and input numbers.
struct DispatchValue {
    enum Kind : unsigned { Unknown, Pointer, TableAddress, Code, Object, Member };
    std::uint32_t id=0;
    Kind kind:3=Unknown;
    unsigned abi:1=0,off:28=0;
    DispatchValue shifted(std::int64_t delta) const {
        if ((kind!=Pointer && kind!=Object) || delta < -std::int64_t(off) || delta>(1<<20)-std::int64_t(off))
            return {};
        return {id,kind,abi,static_cast<unsigned>(off+delta)};
    }
};
using DispatchPair=std::array<DispatchValue,2>;
using DispatchRegisters=std::array<DispatchValue,48>;
inline DispatchRegisters dispatch_inputs() {
    DispatchRegisters result{};
    for (auto i:win64_abi.gprs) result[i]={i,DispatchValue::Pointer};
    return result;
}

struct DispatchStep {
    using Operand=ZydisDecodedOperand;
    const Image &image;
    std::uint32_t ip;
    const ZydisDecodedInstruction &ins;
    const Operand *v;
    DispatchRegisters &regs;

    DispatchValue address(const Operand &op) const {
        if (ins.address_width!=64 || op.mem.index!=ZYDIS_REGISTER_NONE ||
            op.mem.segment==ZYDIS_REGISTER_FS || op.mem.segment==ZYDIS_REGISTER_GS) return {};
        const auto i=callback_register(op.mem.base);
        return i<16 ? regs[i].shifted(op.mem.disp.value) : DispatchValue{};
    }
    DispatchPair read(const Operand &op,auto &load) const {
        if (op.size!=64 && op.size!=128) return {};
        if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) return load(op,static_address(image,ip,ins,op));
        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto i=callback_register(op.reg.value);
        if (i>=regs.size()) return {};
        return {regs[i],i>=16 && op.size==128 ? regs[i+1] : DispatchValue{}};
    }

    // Read both lanes before any clobber. A load may have a fresh
    // identity, so fetch each source operand only once.
    void apply(auto &load,auto store,DispatchValue first={}) {
        if (resets_callback_lanes(ins.mnemonic)) std::fill(regs.begin()+16,regs.end(),DispatchValue{});
        DispatchPair value{first};
        if (ins.operand_count_visible==2 && (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_LEA))
            value[0]=read(v[1],load)[0];
        else if (ins.operand_count_visible && v[0].size<=128) {
            unsigned prior=UINT32_MAX;
            DispatchPair pair;
            for (unsigned i=0;i<2;++i) if (const auto from=callback_lane(ins,i)) {
                if (from->operand!=prior) pair=read(lane_operand(v,*from),load);
                prior=from->operand;
                value[i]=pair[from->lane];
            }
        }
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &dst=v[j];
            if (!(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64) store(j,dst,value);
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto i=callback_register(dst.reg.value);
            if (i>=regs.size()) continue;
            regs[i]=!j && dst.size>=64 ? value[0] : DispatchValue{};
            if (i>=16) regs[i+1]=!j && dst.size==128 ? value[1] : DispatchValue{};
        }
    }
};
} // namespace dfa::native::xref
