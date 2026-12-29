#pragma once

#include "native_conditions.hpp"
#include "native_flow.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_known_write.hpp"
#include "native_known_query.hpp"
#include "native_function_cfg.hpp"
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
    if (a.is_bottom() || b.is_bottom()) return 0;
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

// Both local literals and edge-refined SSA facts use the same flag
// equation. Unreachable arms never force an outcome on their own.
inline std::optional<bool> integer_outcome(ZydisMnemonic m,unsigned width,U32 predicate,
                                           ZyanU32 supplied,bool same,const fixed_width::KnownFacts &a,
                                           const fixed_width::KnownFacts &b) {
    if (a.is_bottom() || b.is_bottom()) return {};
    const auto decide=[&](U32 states) -> std::optional<bool> {
        states=xref::conditions::forget(states,~supplied);
        if (!states || ((states&predicate) && (states&~predicate))) return {};
        return (states&predicate)!=0;
    };
    if (a.alternatives.count || b.alternatives.count) {
        const auto xs=a.domain(),ys=b.domain();
        if (xs.count && ys.count && xs.size()*ys.size()<=16) {
            U32 states=0;
            for (unsigned i=0;i<xs.size();++i) for (unsigned j=0;j<ys.size();++j) {
                if (same && i!=j) continue;
                states|=produced(m,width,Facts::exact(xs.items[i]),Facts::exact(ys.items[j]),same);
            }
            return decide(states);
        }
    }
    return decide(produced(m,width,a,b,same));
}

inline std::optional<bool> from_registers(const Image &image,const FlowListing &listing,
                                          const FunctionCFG &cfg,U32 entry,U32 at,U32 predicate,
                                          ZyanU32 supplied,unsigned hinted,std::string &evidence) {
    const auto pos=cfg.index_at(at);
    if (pos==FunctionCFG::absent) return {};
    const auto op=cfg.micro_ir().read(image,at,cfg.instructions[pos].length);
    if (!op || op.ins->operand_count_visible<1 || op.ins->operand_count_visible>2 ||
        !integer_writer(op.ins->mnemonic)) return {};
    const auto &a=op.operands[0];
    const auto b=op.ins->operand_count_visible==2 ? op.operands[1] : ZydisDecodedOperand{};
    const unsigned width=a.size;
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    const bool same=a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    a.reg.value==b.reg.value;
    ProofRange sources;
    const auto operand=[&](const auto &arg) -> fixed_width::KnownFacts {
        if (arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return Facts::exact(arg.imm.value.u&fixed_width::low(width));
        if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && arg.size==width) {
            auto fuel=integer_work(cfg,IntegerScope::Index);
            const auto fact=known_register(image,listing,cfg,entry,at,arg.reg.value,fuel);
            if (!fact.bounded && !fact.value.empty()) {
                sources.include(fact.witnesses);
                return fact.value.slice(width,fixed_width::byte_shift(arg.reg.value));
            }
        }
        return Facts{}.slice(width);
    };
    const auto x=operand(a),y=same ? x : operand(b);
    if (sources.first==UINT32_MAX) return {};
    const auto result=integer_outcome(op.ins->mnemonic,width,predicate,supplied,same,x,y);
    if (!result) return {};
    evidence=" from +0x"+hex_rva(sources.first);
    if (sources.last!=sources.first) evidence+="...+0x"+hex_rva(sources.last);
    const auto literal=[&](const auto &arg,const auto &v) {
        if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && v.full())
            evidence+=" "+std::string(ZydisRegisterGetString(arg.reg.value))+"="+
                      (v.value<=255 ? std::to_string(v.value) : "0x"+hex_rva(v.value));
    };
    if (!(hinted&1)) literal(a,x);
    if (!same && !(hinted&2)) literal(b,y);
    return result;
}

// Query only the operands of the last flag writer. The same instruction
// limit covers both operands, their copies and one verified predecessor.
struct Values {
    static constexpr unsigned limit=16;
    const Image &image;
    std::span<const FlowInstruction> code;
    OriginCache &cache;
    const FunctionCFG *cfg=nullptr;
    const FlowInstruction *edge=nullptr;
    unsigned via_cc=16;
    bool via_taken=false;
    unsigned remaining=limit,definitions=0,stack_left=2*limit;
    unsigned earlier=8,hint=0;
    U32 described=UINT32_MAX;

    const MicroIR &program() const { return cfg ? cfg->micro_ir() : cache.micro_ir(); }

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

    using Value=fixed_width::KnownFacts;
    Value before(unsigned pos,ZydisRegister r) {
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
            const auto item=program().read(image,op.ip,op.length);
            if (!item || fixed_width::literal_barrier(*item.ins,image.pe.subsystem)) return {};
            const auto write=item.gpr(wanted);
            if (!write.written) continue;
            definitions|=1u<<pos;
            const auto read=[&](ZydisRegister source,unsigned * =nullptr) {return before(pos,source);};
            const auto memory=[&](const auto &arg,unsigned address) {return stack(pos,arg,address);};
            return fixed_width::written_gpr(item,write,read,memory,true,true);
        }
        return {};
    }

    Value operand(unsigned pos,const ZydisDecodedOperand &v,unsigned width,unsigned address_width) {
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
        const auto compare=program().read(image,at,code.back().length);
        if (!compare || compare.ins->operand_count_visible!=2) return {};
        const auto &ins=*compare.ins;
        const auto *args=compare.operands.data();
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
            if (op.flow!=Flow::Next) break;
            const auto item=program().read(image,op.ip,op.length);
            if (!item || fixed_width::literal_barrier(*item.ins,image.pe.subsystem) ||
                item.ins->mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(item.ins->mnemonic)) break;
            for (unsigned i=0;i<2;++i) {
                if (!(pending&(1u<<i)) ||
                    sources[i].trace(image,op.ip,*item.ins,item.operands)) continue;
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
        const auto item=program().read(image,op.ip,op.length);
        if (!item) return false;
        const auto &ins=*item.ins;
        const auto *a=item.operands.data();
        if ((ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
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
            if (it->flow!=Flow::Next) return false;
            const auto item=program().read(image,it->ip,it->length);
            if (!item || fixed_width::literal_barrier(*item.ins,image.pe.subsystem)) return false;
            const auto touched=item.gprs().written;
            if ((touched&(1u<<left)) || (right>=0 && (touched&(1u<<right)))) return false;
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
        if (prev.flow!=Flow::Next) return {};
        const auto item=program().read(image,prev.ip,prev.length);
        if (!item) return {};
        const auto &cmp=*item.ins;
        const auto *p=item.operands.data();
        if ((cmp.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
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
        const auto item=program().read(image,at,code.back().length);
        if (!item) return {};
        const auto &ins=*item.ins;
        if (!ins.operand_count_visible || ins.operand_count_visible>2 || !integer_writer(ins.mnemonic)) return {};
        const ZydisDecodedOperand args[]{item.operands[0],
            ins.operand_count_visible==2 ? item.operands[1] : ZydisDecodedOperand{}};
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
        const auto verdict=[&](const Value &a,const Value &b) {
            return integer_outcome(ins.mnemonic,width,predicate,supplied,same,a,b);
        };
        const auto evaluate=[&](Value &a,Value &b) -> std::optional<bool> {
            const auto pos=static_cast<unsigned>(code.size());
            const auto address=ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST ? ins.address_width : 0;
            // Give each root its own finite slice. A fan-in (CMOV, LEA,
            // partial write) on the left cannot consume the right-hand
            // operand's evidence, or alter it when operands are swapped.
            const auto root=[&](unsigned n) {
                remaining=limit;
                earlier=8;
                stack_left=2*limit;
                return operand(pos,args[n],width,address);
            };
            a=root(0);
            const auto left=definitions;
            definitions=0;
            b=same ? a : root(1);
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
        Value a,b;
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
                if (!evidence.empty()) hint=a.full() ? 1 : 2;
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
            Value x,y;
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
