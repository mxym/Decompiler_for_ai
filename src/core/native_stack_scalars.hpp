#pragma once
#include "native_call_inputs.hpp"
#include "native_xmm.hpp"
#include <bit>

namespace dfa::native {
// One bit per Win64 stack position, doubles in the high half.
// Incoming bytes must reach a numeric low-lane use before any clobber.
// This changes spelling only, never the number or width of arguments.
struct StackScalars {
    std::uint32_t load=0,numeric=0,conflict=0;
    void address(unsigned slot,unsigned bits,bool whole) {
        const auto pos=1u<<slot;
        if (whole && (bits==32 || bits==64)) load=bits==32 ? pos : pos<<16;
        else conflict|=pos;
    }
    void use(std::uint32_t pos,unsigned bits) {
        if (bits && (pos&0xffff ? bits==32 : bits==64)) numeric|=pos;
        else conflict|=(pos|(pos>>16))&0xffff;
    }
    struct Local {
        bool operator==(const Local &) const = default;
        unsigned live=0;
        // Each live lane holds just one bit index in the masks above.
        std::array<std::uint8_t,16> lanes{};
        void intersect(const Local &other) {
            live&=other.live;
            for (auto bits=live;bits;bits&=bits-1) {
                const auto id=std::countr_zero(bits);
                if (lanes[id]!=other.lanes[id]) live&=~(1u<<id);
            }
        }
    };
    void consume(Local &local,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) {
            local.live=0;
            if (load) use(load,0);
            return;
        }
        const bool move=ins.mnemonic==ZYDIS_MNEMONIC_MOVSS || ins.mnemonic==ZYDIS_MNEMONIC_MOVSD ||
                        ins.mnemonic==ZYDIS_MNEMONIC_VMOVSS || ins.mnemonic==ZYDIS_MNEMONIC_VMOVSD;
        const auto width=xmm_numeric_source_bits(ins);
        const auto dest=ins.operand_count_visible && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
            xmm_id(ops[0].reg.value) : -1;
        std::uint32_t copy=0,written=0;
        if (load) {
            if (move && dest>=0 && xmm_load_copy(ins,ops)) copy=load;
            else use(load,width);
        }
        if (local.live) for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=ops[i];
            if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto id=xmm_id(op.reg.value);
            if (id<0 || id>=16 || !(local.live&(1u<<id))) continue;
            if (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) written|=1u<<id;
            if (!(op.actions&ZYDIS_OPERAND_ACTION_READ) || i>=ins.operand_count_visible) continue;
            const auto value=1u<<local.lanes[id];
            if (width && xmm_use_lanes(ins,ops,id)==(width==32 ? 1u : 3u)) use(value,width);
            else if (dest>=0 && i+1==ins.operand_count_visible &&
                     (xmm_full_copy(ins) || (move && xmm_scalar_result_bits(ins)==(value>>16 ? 64 : 32))))
                copy=value;
        }
        local.live&=~written;
        if (copy && dest>=0 && dest<16 && ops[0].actions==ZYDIS_OPERAND_ACTION_WRITE) {
            local.lanes[dest]=static_cast<std::uint8_t>(std::countr_zero(copy));
            local.live|=1u<<dest;
        }
    }
    unsigned mask(const WinStackWidths &widths) const {
        unsigned result=0;
        auto bits=((numeric^(numeric>>16))&0xffff)&~conflict;
        for (;bits;bits&=bits-1) {
            const auto i=std::countr_zero(bits);
            if (widths[i]==((numeric&(1u<<i)) ? 32 : 64)) result|=1u<<i;
        }
        return result;
    }
};
} // namespace dfa::native
