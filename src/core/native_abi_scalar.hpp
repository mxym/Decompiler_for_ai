#pragma once
#include "native_micro_ir.hpp"
#include "native_xmm.hpp"
#include <array>
#include <cstdint>

namespace dfa::native {
// Exponent extraction from one exact low scalar. The caller supplies
// the provenance of the XMM value. No evidence crosses a block or a
// call. The test does not by itself establish a floating argument.
struct ScalarExponent {
    struct Copy {
        std::uint8_t position=0,precision=0;
        unsigned fraction() const {return precision==2 ? 52 : 23;}
        unsigned exponent() const {return precision==2 ? 2047 : 255;}
    };
    std::array<Copy,16> copies{};
    unsigned live=0,stage=0,mask=0;
    int shifted=-1;
    Copy source;
    bool active() const {return live || stage;}

    static bool extract(ZydisMnemonic m) {
        return m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_VMOVD ||
               m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ;
    }

    template<class Origin>
    Copy step(const MicroOp &op,Origin origin) {
        const auto &ins=*op.ins;
        const auto *v=op.operands.data();
        const auto m=ins.mnemonic;
        if (!active() && !extract(m)) return {};
        const auto kind=ins.meta.category;
        if (kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_COND_BR ||
            kind==ZYDIS_CATEGORY_UNCOND_BR) {
            const bool checked=stage==3 && (m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ);
            live=stage=0;
            return checked ? source : Copy{};
        }
        const auto n=ins.operand_count_visible;
        const auto reg=[&](unsigned i) {
            if (i>=n || v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) return -1;
            const auto id=gpr_number(v[i].reg.value);
            return id<16 && id!=4 ? id : -1;
        };
        const auto to=reg(0),from=reg(1);
        Copy next;
        if (n==2 && to>=0 && v[0].size>=32) {
            if (extract(m) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto x=xmm_id(v[1].reg.value);
                if (x>=0 && x<16 && origin(unsigned(x),v[0].size))
                    next={static_cast<std::uint8_t>(x),static_cast<std::uint8_t>(v[0].size/32)};
            } else if (m==ZYDIS_MNEMONIC_MOV && from>=0 && (live&(1u<<from)) &&
                       v[0].size==32u*copies[from].precision) next=copies[from];
        }
        if (n==2 && to>=0 && v[0].size>=32 && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto value=v[1].imm.value.u;
            const bool high=copies[to].precision==2 && value==32;
            if (m==ZYDIS_MNEMONIC_SHR && (live&(1u<<to)) && v[0].size==32u*copies[to].precision &&
                (value==copies[to].fraction() || high)) {
                source=copies[to];
                shifted=to;
                stage=1;
                mask=source.exponent()<<(high ? 20 : 0);
            } else if (stage && stage<3 && to==shifted && value==mask &&
                       m==(stage==1 ? ZYDIS_MNEMONIC_AND : ZYDIS_MNEMONIC_CMP)) ++stage;
            else stage=0;
        } else if (stage==1 && mask>source.exponent() && m==ZYDIS_MNEMONIC_MOV &&
                   from==shifted && to>=0 && v[0].size==32) {
            // Testing bits 20..30 of the upper dword tests precisely
            // bits 52..62. A byte or word move loses that identity.
            shifted=to;
        } else stage=0;
        for (unsigned i=0;live && i<op.operands.size();++i)
            if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                if (const auto id=gpr_number(v[i].reg.value);id>=0 && id<16) live&=~(1u<<id);
        if (next.precision) {
            copies[to]=next;
            live|=1u<<to;
        }
        return {};
    }
};
} // namespace dfa::native
