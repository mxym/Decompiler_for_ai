#pragma once

#include "native_conditions.hpp"
#include "native_flow.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_value_bits.hpp"

namespace dfa::native::branch {
using Facts=fixed_width::Facts;
using U64=std::uint64_t;
using U32=std::uint32_t;

// Flags from TEST or CMP, including correlations that survive without a
// literal. An unsigned enclosure crossing the sign bit says nothing about
// signed order. All facts have first been sliced to the comparison width.
inline U32 comparisons(unsigned width,bool test,Facts a,Facts b) {
    using namespace xref::conditions;
    if (a.full() && b.full()) return known_flags(width,a.value,b.value,test);
    const auto sign=U64{1}<<(width-1);
    const auto v=Facts::arithmetic(test ? ZYDIS_MNEMONIC_AND : ZYDIS_MNEMONIC_SUB,width,a,b);
    auto states=~(zf&(sf|~pf));
    if (v.lo) states&=~zf;
    if (!v.hi) states&=zf;
    if (v.known&sign) states&=v.value&sign ? sf : ~sf;
    if ((v.known&255)==255) states&=std::popcount(std::uint8_t(v.value))%2 ? ~pf : pf;
    if (test) return states&~(of|cf);
    if ((a.value^b.value)&a.known&b.known) states&=~zf;
    auto order=[&](U64 bias,U32 below) {
        const auto lo=[&](Facts x) {return (x.lo^x.hi)&bias ? U64{0} : x.lo^bias;};
        const auto hi=[&](Facts x) {return (x.lo^x.hi)&bias ? fixed_width::low(width) : x.hi^bias;};
        if (hi(a)<lo(b)) states&=below&~zf;
        else if (hi(a)==lo(b)) states&=below|zf;
        if (lo(a)>hi(b)) states&=~(below|zf);
        else if (lo(a)==hi(b)) states&=~below;
    };
    order(0,cf);
    order(sign,sf^of);
    return states;
}

// Query only the operands of the last comparison, inside its own basic
// block. The same instruction limit covers both operands and all copies.
struct Values {
    static constexpr unsigned limit=16;
    const Image &image;
    std::span<const FlowInstruction> code;
    unsigned remaining=limit,definitions=0;

    Facts before(unsigned pos,ZydisRegister r) {
        const auto wanted=gpr_number(r);
        if (wanted<0 || wanted==4) return {};
        while (pos && remaining) {
            const auto &op=code[--pos];
            if (op.flow!=Flow::Next) return {};
            --remaining;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(op.ip,true),ins,args) || ins.length!=op.length ||
                fixed_width::literal_barrier(ins,image.pe.subsystem)) return {};
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &dst=args[i];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(dst.reg.value)!=wanted ||
                    !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                definitions|=1u<<pos;
                if (exhausted_counter(ins,dst.reg.value)) return Facts::exact(0);
                if (i || !ins.operand_count_visible || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
                const auto read=[&](ZydisRegister source,unsigned * = nullptr) {return before(pos,source);};
                if (dst.size>=32) return fixed_width::gpr_definition(ins,args,read);
                if ((dst.size!=8 && dst.size!=16) || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return {};
                Facts part;
                if (ins.meta.category==ZYDIS_CATEGORY_SETCC && dst.size==8) part=Facts::bits(~U64{1},0);
                else if (ins.operand_count_visible==2 && ins.mnemonic==ZYDIS_MNEMONIC_MOV)
                    part=operand(pos,args[1],dst.size);
                else if (ins.operand_count_visible==2 && args[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    args[1].reg.value==dst.reg.value &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB))
                    part=Facts::exact(0);
                else return {};
                const auto old=before(pos,r);
                const auto shift=fixed_width::byte_shift(dst.reg.value);
                const auto mask=fixed_width::low(dst.size)<<shift;
                return Facts::bits((old.known&~mask)|((part.known<<shift)&mask),
                                   (old.value&~mask)|((part.value<<shift)&mask));
            }
        }
        return {};
    }

    Facts operand(unsigned pos,const ZydisDecodedOperand &v,unsigned width) {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return Facts::exact(v.imm.value.u&fixed_width::low(width));
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER)
            return before(pos,v.reg.value).slice(width,fixed_width::byte_shift(v.reg.value));
        return Facts{}.slice(width);
    }

    std::optional<bool> fixed(U32 at,U32 predicate,std::string &evidence) {
        while (!code.empty() && code.back().ip>at) code=code.first(code.size()-1);
        if (code.size()<2 || code.back().ip!=at) return {};
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(at,true),ins,args) || ins.operand_count_visible!=2 ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_CMP && ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return {};
        const unsigned width=args[0].size;
        if (width!=8 && width!=16 && width!=32 && width!=64) return {};
        const bool same=args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            args[0].reg.value==args[1].reg.value;
        code=code.first(code.size()-1);
        if (code.size()>limit) code=code.last(limit);
        const auto evaluate=[&](Facts &a,Facts &b) -> std::optional<bool> {
            const auto pos=static_cast<unsigned>(code.size());
            a=operand(pos,args[0],width);
            b=same ? a : operand(pos,args[1],width);
            if (!definitions) return {};
            const auto states=comparisons(width,ins.mnemonic==ZYDIS_MNEMONIC_TEST,a,b);
            if (!states || ((states&predicate) && (states&~predicate))) return {};
            return (states&predicate)!=0;
        };
        Facts a,b;
        const auto result=evaluate(a,b);
        if (!result) return {};
        // A final OR, shift or narrow assignment can settle the comparison
        // regardless of its own inputs. Cite just that write if sufficient.
        if (!std::has_single_bit(definitions)) {
            const auto prefix=code;
            const auto all=definitions;
            code=code.subspan(std::bit_width(all)-1);
            definitions=0;
            remaining=limit;
            Facts x,y;
            if (evaluate(x,y)==result) { a=x; b=y; }
            else { code=prefix; definitions=all; }
        }
        evidence=" from +0x"+hex_rva(code[std::countr_zero(definitions)].ip);
        if (!std::has_single_bit(definitions))
            evidence+=(std::popcount(definitions)==2 ? ",+0x" : "...+0x")+hex_rva(code[std::bit_width(definitions)-1].ip);
        auto literal=[&](unsigned i,Facts v) {
            if (args[i].type==ZYDIS_OPERAND_TYPE_REGISTER && v.full())
                evidence+=" "+std::string(ZydisRegisterGetString(args[i].reg.value))+"="+
                    (v.value<=255 ? std::to_string(v.value) : "0x"+hex_rva(v.value));
        };
        literal(0,a);
        if (!same) literal(1,b);
        if (!a.full() && (!b.full() || args[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) &&
            std::has_single_bit(definitions)) {
            const auto &source=code[std::countr_zero(definitions)];
            evidence+=" "+format_flow_instruction(image,source.ip,source.length,{});
        }
        return result;
    }
};
} // namespace dfa::native::branch
