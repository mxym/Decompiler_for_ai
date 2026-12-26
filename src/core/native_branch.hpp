#pragma once

#include "native_conditions.hpp"
#include "native_flow.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"

namespace dfa::native::branch {
using Facts=fixed_width::Facts;
using U64=std::uint64_t;
using U32=std::uint32_t;

inline U32 result_states(unsigned width,Facts v) {
    using namespace xref::conditions;
    const auto sign=U64{1}<<(width-1);
    auto states=~(zf&(sf|~pf));
    if (v.lo) states&=~zf;
    if (!v.hi) states&=zf;
    if (v.known&sign) states&=v.value&sign ? sf : ~sf;
    if ((v.known&255)==255) states&=std::popcount(std::uint8_t(v.value))%2 ? ~pf : pf;
    return states;
}

// An unsigned enclosure crossing the sign bit says nothing about signed
// order. The two inputs have been sliced to the comparison width.
inline U32 comparisons(unsigned width,Facts a,Facts b) {
    using namespace xref::conditions;
    if (a.full() && b.full()) return known_flags(width,a.value,b.value,false);
    const auto sign=U64{1}<<(width-1);
    auto states=result_states(width,Facts::arithmetic(ZYDIS_MNEMONIC_SUB,width,a,b));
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

inline bool integer_writer(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_CMP:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTS: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTC:
        return true;
    default: return false;
    }
}

// Project only onto flags the instruction actually established. For
// example INC and DEC keep the incoming CF. No undefined shift flag
// or memory bit-string offset supplies a fact here.
inline U32 produced(ZydisMnemonic m,unsigned width,Facts a,Facts b,bool same) {
    using namespace xref::conditions;
    const auto mask=fixed_width::low(width),sign=U64{1}<<(width-1);
    const auto bit=[&](U64 at,U32 flag) { return !(a.known&at) ? UINT32_MAX : a.value&at ? flag : ~flag; };
    switch (m) {
    case ZYDIS_MNEMONIC_TEST: m=ZYDIS_MNEMONIC_AND; [[fallthrough]];
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: {
        const auto v=same ? (m==ZYDIS_MNEMONIC_XOR ? Facts::exact(0) : a) : Facts::arithmetic(m,width,a,b);
        return result_states(width,v)&~(of|cf);
    }
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_SUB: return comparisons(width,a,b);
    case ZYDIS_MNEMONIC_NEG: return comparisons(width,Facts::exact(0),a)&(cf^zf);
    case ZYDIS_MNEMONIC_DEC: return forget(comparisons(width,a,Facts::exact(1)),ZYDIS_CPUFLAG_CF);
    case ZYDIS_MNEMONIC_INC: b=Facts::exact(1); [[fallthrough]];
    case ZYDIS_MNEMONIC_ADD: {
        auto states=result_states(width,Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,a,b));
        if (m==ZYDIS_MNEMONIC_ADD) {
            if (a.hi<=mask-b.hi) states&=~cf;
            if (a.lo>mask-b.lo) states&=cf;
        }
        if (a.known&b.known&sign) {
            if ((a.value^b.value)&sign) states&=~of;
            else states&=a.value&sign ? sf^of : ~(sf^of);
        } else if (!a.hi || !b.hi) states&=~of;
        return states;
    }
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: {
        const auto count=unsigned(b.value)&(width==64 ? 63u : 31u);
        if (!b.full() || !count) return UINT32_MAX;
        const bool left=m==ZYDIS_MNEMONIC_SHL,arithmetic=m==ZYDIS_MNEMONIC_SAR;
        const auto v=count>=width && !arithmetic ? Facts::exact(0) :
            Facts::arithmetic(m,width,a,Facts::exact(std::min(count,width-1)));
        auto states=result_states(width,v);
        if (count<width) states&=bit(U64{1}<<(left ? width-count : count-1),cf);
        else if (arithmetic) states&=bit(sign,cf);
        if (count==1) states&=left ? ~(of^sf^cf) : arithmetic ? ~of : bit(sign,of);
        return states;
    }
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTS: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTC:
        if ((b.known&(width-1))==width-1) return bit(U64{1}<<(b.value&(width-1)),cf);
        return UINT32_MAX;
    default: return UINT32_MAX;
    }
}

// Query only the operands of the last flag writer. The same instruction
// limit covers both operands, their copies and one verified predecessor.
struct Values {
    static constexpr unsigned limit=16;
    const Image &image;
    std::span<const FlowInstruction> code;
    OriginCache &cache;
    const FlowInstruction *edge=nullptr;
    unsigned via_cc=16;
    bool via_taken=false;
    unsigned remaining=limit,definitions=0,stack_left=2*limit;
    unsigned earlier=8;
    U32 described=UINT32_MAX;

    // Share the exact frame-slot and alias proof with origin. The extra
    // budget covers all stack loads reached by this comparison together.
    std::optional<U64> stack(unsigned pos,const ZydisDecodedOperand &v,unsigned address_width) {
        if (!pos || !stack_left || !frame_slot(v,address_width) || !v.size || v.size>64 ||
            v.mem.disp.value<INT32_MIN || v.mem.disp.value>INT32_MAX) return {};
        std::array<U32,limit> path;
        unsigned first=pos;
        while (first && stack_left && code[first-1].flow==Flow::Next) {
            --first;
            --stack_left;
            path[first]=code[first].ip;
        }
        const auto source=stack_path_origin(image,std::span(path).subspan(first,pos-first),
            {0,v.size,0,static_cast<std::int32_t>(v.mem.disp.value),false,v.mem.base},cache);
        if (!source || source->stores.size()!=1 || !source->stores.front().literal) return {};
        const auto &store=source->stores.front();
        for (unsigned i=first;i<pos;++i)
            if (path[i]==store.line.rva || path[i]==store.literal->ip) definitions|=1u<<i;
        return store.literal->value;
    }

    Facts before(unsigned pos,ZydisRegister r) {
        const auto wanted=gpr_number(r);
        if (wanted<0 || wanted==4) return {};
        while (pos) {
            const auto &op=code[--pos];
            if (&op==edge) continue;
            // Crossing the verified edge must not consume the budget
            // reserved for the other operand in the current block.
            auto &budget=edge && &op<edge ? earlier : remaining;
            if (!budget || op.flow!=Flow::Next) return {};
            --budget;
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
                if (dst.size>=32 && ins.operand_count_visible==2 && args[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_MOVZX ||
                     ins.mnemonic==ZYDIS_MNEMONIC_MOVSX || ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD)) {
                    if (auto value=stack(pos,args[1],ins.address_width)) {
                        const bool sign=ins.mnemonic==ZYDIS_MNEMONIC_MOVSX || ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD;
                        return Facts::exact(*value).extend(args[1].size,sign).slice(dst.size);
                    }
                }
                if (dst.size>=32) return fixed_width::gpr_definition(ins,args,read);
                if ((dst.size!=8 && dst.size!=16) || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return {};
                Facts part;
                if (ins.meta.category==ZYDIS_CATEGORY_SETCC && dst.size==8) part=Facts::bits(~U64{1},0);
                else if (ins.operand_count_visible==2 && ins.mnemonic==ZYDIS_MNEMONIC_MOV)
                    part=operand(pos,args[1],dst.size,ins.address_width);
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

    Facts operand(unsigned pos,const ZydisDecodedOperand &v,unsigned width,unsigned address_width) {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return Facts::exact(v.imm.value.u&fixed_width::low(width));
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER)
            return before(pos,v.reg.value).slice(width,fixed_width::byte_shift(v.reg.value));
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==width)
            if (auto value=stack(pos,v,address_width)) return Facts::exact(*value);
        return Facts{}.slice(width);
    }

    // Keep the decoded compare in the answer, but use a proven scalar
    // in its condition. Trace both low lanes in the same backwards pass.
    std::optional<bool> floating(U32 at,U32 predicate,FloatOperands &values,std::string &evidence) {
        using namespace xref::conditions;
        while (!code.empty() && code.back().ip>at) code=code.first(code.size()-1);
        if (code.empty() || code.back().ip!=at) return {};
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read(image.at(at,true),ins,args) || ins.operand_count_visible!=2) return {};
        const auto bits=scalar_compare_width(ins.mnemonic);
        if (!bits) return {};
        std::array<StoredLiteral,2> sources{};
        std::array<U32,2> found{at,at};
        unsigned pending=0;
        for (unsigned i=0;i<2;++i) {
            const auto &op=args[i];
            if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(op.reg.value)>=0) {
                sources[i]={op.reg.value,bits};
                pending|=1u<<i;
            } else if (op.size==bits) {
                if (auto ptr=xref::static_address(image,at,ins,op)) values[i]=image.fixed_float_bits(*ptr,bits);
            }
        }
        for (auto pos=code.size()-1;pos && pending && remaining;--remaining) {
            const auto &op=code[--pos];
            if (&op==edge) continue;
            if (op.flow!=Flow::Next || !intel_decoder().read_data(image.at(op.ip,true),ins,args) ||
                ins.length!=op.length || fixed_width::literal_barrier(ins,image.pe.subsystem) ||
                ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) break;
            for (unsigned i=0;i<2;++i) {
                if (!(pending&(1u<<i)) ||
                    sources[i].trace(image,op.ip,ins,std::span(args).first(ins.operand_count))) continue;
                pending^=1u<<i;
                values[i]=sources[i].value;
                found[i]=op.ip;
            }
        }
        const auto sign=U64{1}<<(bits-1),fraction=fixed_width::low(bits==32 ? 23 : 52);
        const auto exponent=(sign-1)&~fraction;
        // Denormals can be treated as zero by MXCSR. Nonfinite data may
        // be a NaN, including a signalling NaN. Leave those operands raw.
        for (auto &raw:values)
            if (raw && ((*raw&exponent)==exponent || (!(*raw&exponent) && (*raw&fraction)))) raw.reset();
        if (!values[0] || !values[1]) return {};
        // Ordered finite comparisons. Use the bit order with signed zeros
        // coalesced, independent of the host floating-point environment.
        const auto key=[&](U64 raw) {return raw&sign ? sign-(raw&(sign-1)) : sign+raw;};
        const auto a=key(*values[0]),b=key(*values[1]);
        const auto state=~(of|sf|pf)&(a<b ? cf : ~cf)&(a==b ? zf : ~zf);
        for (unsigned i=0;i<2;++i) {
            if (found[i]==at || (i && found[i]==found[0])) continue;
            evidence+=(evidence.empty() ? " from +0x" : ",+0x")+hex_rva(found[i]);
        }
        return (state&predicate)!=0;
    }

    // A register copy can make two unknown inputs equal. The latest
    // definition encountered by either backwards walk is a candidate.
    // Check both aliases through the whole suffix, even if one walk
    // ran out of budget. Only bytes inside the original copy match.
    bool copied(const ZydisDecodedOperand *v,std::string &evidence) {
        if (!definitions || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size!=v[1].size) return false;
        const auto &op=code[std::bit_width(definitions)-1];
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand a[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(op.ip,true),ins,a) ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
             ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) ||
            ins.operand_count_visible!=2 || a[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            a[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto dst=gpr_number(a[0].reg.value),src=gpr_number(a[1].reg.value);
        if (dst<0 || src<0 || src==dst) return false;
        auto matches=[&](ZydisRegister x,ZydisRegister y) {
            using fixed_width::byte_shift;
            if (gpr_number(x)!=dst || gpr_number(y)!=src || byte_shift(x)<byte_shift(a[0].reg.value)) return false;
            const auto start=byte_shift(x)-byte_shift(a[0].reg.value);
            return start+v[0].size<=a[1].size && byte_shift(y)==byte_shift(a[1].reg.value)+start;
        };
        const auto x=v[0].reg.value,y=v[1].reg.value;
        if ((!matches(x,y) && !matches(y,x)) || !unchanged(&op+1,dst,src)) return false;
        described=op.ip;
        evidence=" from +0x"+hex_rva(op.ip)+" "+format_flow_instruction(image,op.ip,op.length,{});
        return true;
    }

    bool unchanged(const FlowInstruction *first,int left,int right) const {
        for (auto it=first;it!=code.data()+code.size();++it) {
            if (it==edge) continue;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            if (it->flow!=Flow::Next || !intel_decoder().read_data(image.at(it->ip,true),ins,args) ||
                fixed_width::literal_barrier(ins,image.pe.subsystem)) return false;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &dst=args[i];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto id=gpr_number(dst.reg.value);
                if (id==left || (right>=0 && id==right)) return false;
            }
        }
        return true;
    }

    // A fresh CMP or TEST discards the incoming flags. A known incoming
    // edge can still constrain the *operands* of this second comparison.
    // Reuse the bound from constant propagation only for an unchanged
    // register lane. Two reads from the same address need not be equal.
    std::optional<bool> retest(ZydisMnemonic m,const ZydisDecodedOperand *v,
                               const auto &decide,std::string &evidence) const {
        if (via_cc>=16 || !edge || edge==code.data() ||
            (m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto &prev=edge[-1];
        ZydisDecodedInstruction cmp;
        ZydisDecodedOperand p[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (prev.flow!=Flow::Next || !intel_decoder().read(image.at(prev.ip,true),cmp,p) ||
            (cmp.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
            cmp.operand_count_visible!=2 || p[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            p[0].reg.value!=v[0].reg.value) return {};
        const auto left=gpr_number(v[0].reg.value);
        const auto right=v[1].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(v[1].reg.value) : -1;
        if (left<0 || (right<0 && v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return {};
        const bool pair=right>=0 && v[1].reg.value!=v[0].reg.value;
        const bool test=cmp.mnemonic==ZYDIS_MNEMONIC_TEST;
        const bool self=p[1].type==ZYDIS_OPERAND_TYPE_REGISTER && p[1].reg.value==p[0].reg.value;
        if (pair) {
            if (m!=cmp.mnemonic || p[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                p[1].reg.value!=v[1].reg.value) return {};
        } else if (!(test && self) && p[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        if (!unchanged(edge+1,left,right)) return {};
        auto states=xref::conditions::condition_set(via_cc);
        if (!pair) {
            const unsigned width=v[0].size;
            const auto mask=fixed_width::low(width);
            const auto rhs=self ? mask : p[1].imm.value.u&mask;
            const bool same=right>=0;
            const auto arg=same ? mask : v[1].imm.value.u&mask;
            if (m!=cmp.mnemonic || rhs!=arg || (same && m!=ZYDIS_MNEMONIC_TEST)) states=UINT32_MAX;
            // TEST reg,reg has exactly the flags of CMP reg,0.
            const bool bits=test && rhs!=mask;
            const auto value=test && !bits ? 0 : rhs;
            auto a=Facts{}.slice(width);
            // TEST clears CF and OF. Its unsigned and signed branches
            // can constrain ZF or the sign bit alone.
            auto cc=via_cc;
            if (test && (cc==6 || cc==7)) cc-=2;
            if (test && (cc==8 || cc==9 || cc==12 || cc==13)) {
                const auto sign=rhs&(U64{1}<<(width-1));
                if (sign) a=a.constrain(sign,(cc&1) ? 0 : sign);
            } else if (cc==5 && !bits && !value) a=a.range(1,mask);
            else if (cc==5 && !bits && value==mask) a=a.range(0,mask-1);
            else if (!bits || cc==4 || cc==5)
                a=fixed_width::Bound(cc,width,0,value,nullptr,bits).apply(a).slice(width);
            if (test && cc==5 && rhs && m==ZYDIS_MNEMONIC_TEST && (arg&rhs)==rhs)
                states&=~xref::conditions::zf;
            states&=produced(m,width,a,same ? a : Facts::exact(arg),same);
        }
        const auto outcome=decide(states);
        if (outcome) evidence=" via +0x"+hex_rva(edge->ip)+(via_taken ? " taken" : " fall-through")+
                              " after +0x"+hex_rva(prev.ip);
        return outcome;
    }

    std::optional<bool> fixed(U32 at,U32 predicate,ZyanU32 supplied,std::string &evidence) {
        while (!code.empty() && code.back().ip>at) code=code.first(code.size()-1);
        if (code.size()<2 || code.back().ip!=at) return {};
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(at,true),ins,args) || !ins.operand_count_visible ||
            ins.operand_count_visible>2 || !integer_writer(ins.mnemonic)) return {};
        if (ins.operand_count_visible==1) args[1]={};
        const unsigned width=args[0].size;
        if (width!=8 && width!=16 && width!=32 && width!=64) return {};
        const bool same=args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            args[0].reg.value==args[1].reg.value;
        code=code.first(code.size()-1);
        if (code.size()>limit) code=code.last(limit);
        const auto decide=[&](U32 states) -> std::optional<bool> {
            states=xref::conditions::forget(states,~supplied);
            if (!states || ((states&predicate) && (states&~predicate))) return {};
            return (states&predicate)!=0;
        };
        const auto verdict=[&](Facts a,Facts b) {
            return decide(produced(ins.mnemonic,width,a,b,same));
        };
        const auto evaluate=[&](Facts &a,Facts &b) -> std::optional<bool> {
            const auto pos=static_cast<unsigned>(code.size());
            const auto address=ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST ? ins.address_width : 0;
            a=operand(pos,args[0],width,address);
            const auto left=definitions;
            definitions=0;
            b=same ? a : operand(pos,args[1],width,address);
            const auto right=definitions;
            definitions|=left;
            if (!definitions) return {};
            const auto outcome=verdict(a,b);
            if (outcome && left && right) {
                // Remove a dependency only if the verdict still holds
                // with every bit of that operand left unconstrained.
                const auto unknown=Facts{}.slice(width);
                if (verdict(a,unknown)==outcome) { b=unknown; definitions=left; }
                else if (verdict(unknown,b)==outcome) { a=unknown; definitions=right; }
            }
            return outcome;
        };
        auto literal=[&](unsigned i,Facts v) {
            if (!v.full()) return;
            if (args[i].type==ZYDIS_OPERAND_TYPE_REGISTER)
                evidence+=" "+std::string(ZydisRegisterGetString(args[i].reg.value));
            else if (args[i].type==ZYDIS_OPERAND_TYPE_MEMORY)
                evidence+=" mem"+std::to_string(width);
            else return;
            evidence+="="+(v.value<=255 ? std::to_string(v.value) : "0x"+hex_rva(v.value));
        };
        Facts a,b;
        const auto result=evaluate(a,b);
        if (!result) {
            if (!same && (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_SUB ||
                ins.mnemonic==ZYDIS_MNEMONIC_XOR)) {
                const auto equal=decide(xref::conditions::known_flags(width,0,0,false));
                if (equal && copied(args,evidence)) return equal;
            }
            if (auto outcome=retest(ins.mnemonic,args,decide,evidence)) return outcome;
            // A known threshold or mask still explains the comparison
            // when the other operand is variable. An immediate is visible.
            if (a.full()!=b.full() && args[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST)) {
                literal(0,a);
                literal(1,b);
            }
            return {};
        }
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
        literal(0,a);
        if (!same) literal(1,b);
        if (!a.full() && (!b.full() || args[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) &&
            std::has_single_bit(definitions)) {
            const auto &source=code[std::countr_zero(definitions)];
            evidence+=" "+format_flow_instruction(image,source.ip,source.length,{});
            described=source.ip;
        }
        return result;
    }
};
} // namespace dfa::native::branch
