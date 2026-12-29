#pragma once

#include "native_integer.hpp"
#include <algorithm>
#include <array>
#include <vector>

namespace dfa::native::fixed_width {

// Facts about a physical GPR, always in its original 64-bit coordinates.
// Only the bits selected by known have a value. [lo,hi] is an unsigned
// enclosure. Neither an empty intersection nor an unfinished walk supplies
// a literal. A use can still prove a narrower projection on its own.
struct Facts {
    using U64=std::uint64_t;
    U64 known=0,value=0,lo=0,hi=UINT64_MAX;
    constexpr bool operator==(const Facts &) const = default;

    // No values (contradiction) and all values (no evidence) are
    // distinct, including at a join. Keep the old empty() convention
    // for consumers asking only whether any usable evidence exists.
    static constexpr Facts bottom() { return {0,0,1,0}; }
    static constexpr Facts top() { return {}; }
    constexpr bool is_bottom() const { return lo>hi; }
    constexpr bool is_top() const { return !known && !lo && hi==UINT64_MAX; }
    static constexpr Facts exact(U64 v) { return {UINT64_MAX,v,v,v}; }
    static constexpr Facts bits(U64 k,U64 v) { return {k,k&v,k&v,v|~k}; }
    constexpr bool full() const { return known==UINT64_MAX && !is_bottom(); }
    constexpr bool empty() const { return is_top() || is_bottom(); }

    // Smallest integer >= x matching (n & k) == v. At the highest
    // disagreement, a forced one wins immediately. A forced zero needs
    // a carry into the nearest higher free zero. No bit-by-bit loop.
    static constexpr U64 next(U64 x,U64 k,U64 v) {
        const auto diff=(x^v)&k;
        if (!diff) return x;
        auto bit=std::bit_floor(diff);
        if (x&bit) {
            const auto free=~(k|x|(bit-1));
            if (!free) return UINT64_MAX;
            bit=free&(~free+1);
        }
        return (x&~(bit-1))|bit|v;
    }

    constexpr Facts range(U64 first,U64 last) const {
        first=std::max(first,lo);
        last=std::min(last,hi);
        if (first>last) return bottom();
        if ((first^value)&known) first=next(first,known,value);
        if ((last^value)&known) last=~next(~last,known,known^value);
        if (first>last || ((first^value)&known) || ((last^value)&known)) return bottom();
        if (first==last) return exact(first);
        const auto prefix=~(2*std::bit_floor(first^last)-1);
        return {known|prefix,value|(first&prefix),first,last};
    }

    constexpr Facts constrain(U64 k,U64 v) const {
        if (is_bottom() || ((v^value)&known&k)) return bottom();
        return bits(known|k,value|(v&k)).range(lo,hi);
    }

    constexpr Facts join(Facts b) const {
        if (is_bottom()) return b;
        if (b.is_bottom()) return *this;
        if (is_top() || b.is_top()) return top();
        const auto common=known&b.known&~(value^b.value);
        return bits(common,value).range(std::min(lo,b.lo),std::max(hi,b.hi));
    }

    constexpr Facts slice(unsigned width,unsigned shift=0) const {
        if (is_bottom() || (width==64 && !shift)) return *this;
        const auto mask=low(width);
        const auto out=bits((known>>shift)|~mask,(value>>shift)&mask);
        if (((lo^hi)>>shift)&~mask) return out;
        return out.range((lo>>shift)&mask,(hi>>shift)&mask);
    }

    // A narrow write replaces only its selected bits. The prior range
    // need not hold after replacing an interior byte.
    constexpr Facts insert(unsigned width,unsigned shift,Facts part) const {
        if (is_bottom() || part.is_bottom()) return bottom();
        const auto mask=low(width)<<shift;
        const auto out=bits((known&~mask)|((part.known<<shift)&mask),
                            (value&~mask)|((part.value<<shift)&mask));
        // Above the selected lane the enclosing range still applies.
        // Lower untouched bits may range freely within each prefix.
        const auto piece=part.slice(width);
        const auto high=~low(width+shift);
        return out.range((lo&high)|(piece.lo<<shift),
                         (hi&high)|(piece.hi<<shift)|(shift ? low(shift) : 0));
    }

    // Adding a bound to a subregister never implies an upper-half write.
    // Preserve the interval as well if its upper part is already fixed.
    constexpr Facts restrict_low(unsigned width,U64 first,U64 last) const {
        const auto mask=low(width);
        if (!((lo^hi)&~mask))
            return range((lo&~mask)|first,(lo&~mask)|last);
        const auto part=slice(width).range(first,last);
        if (part.is_bottom()) return bottom();
        return constrain(part.known&mask,part.value);
    }

    constexpr Facts extend(unsigned width,bool sign,unsigned shift=0) const {
        const auto v=slice(width,shift);
        if (v.is_bottom() || !sign || width==64) return v;
        const auto high=~low(width),top=U64{1}<<(width-1);
        if (!(v.known&top)) return bits(v.known&~high,v.value);
        return v.value&top ? Facts{v.known,v.value|high,v.lo|high,v.hi|high} : v;
    }

    // Match the low contiguous known bits of modular arithmetic. Higher
    // bits can depend on carries from the first unknown bit.
    static constexpr Facts arithmetic(ZydisMnemonic op,unsigned width,Facts x,Facts y) {
        if (x.is_bottom() || y.is_bottom()) return bottom();
        const auto mask=low(width);
        if (x.full() && y.full()) {
            if (const auto result=fold(op,width,x.value,y.value)) return exact(*result);
            return {};
        }
        x=x.slice(width);
        y=y.slice(width);
        const auto common=x.known&y.known;
        const auto a=x.value,b=y.value;
        switch (op) {
        case ZYDIS_MNEMONIC_AND:
            return bits(common|(x.known&~a)|(y.known&~b),a&b).range(0,std::min(x.hi,y.hi));
        case ZYDIS_MNEMONIC_OR:
            return bits(common|a|b,a|b).range(std::max(x.lo,y.lo),mask);
        case ZYDIS_MNEMONIC_XOR:
            return bits(common,a^b);
        case ZYDIS_MNEMONIC_ADD:
        case ZYDIS_MNEMONIC_SUB:
        case ZYDIS_MNEMONIC_IMUL: {
            auto k=(common&~(common+1))|~mask;
            if (op==ZYDIS_MNEMONIC_IMUL) {
                const auto zeros=std::countr_zero(a|~x.known)+std::countr_zero(b|~y.known);
                if (zeros) k|=low(std::min(64,zeros));
                auto result=bits(k,(a*b)&mask);
                if (!x.hi || !y.hi) return exact(0);
                if (x.hi<=mask/y.hi) result=result.range(x.lo*y.lo,x.hi*y.hi);
                return result;
            }
            if (op==ZYDIS_MNEMONIC_ADD) {
                const auto result=bits(k,(a+b)&mask);
                // A wholly wrapped interval is still contiguous. Only
                // a sum straddling the modulus loses the interval.
                if (x.hi<=mask-y.hi || x.lo>mask-y.lo)
                    return result.range((x.lo+y.lo)&mask,(x.hi+y.hi)&mask);
                return result;
            }
            const auto result=bits(k,(a-b)&mask);
            if (x.lo>=y.hi || x.hi<y.lo)
                return result.range((x.lo-y.hi)&mask,(x.hi-y.lo)&mask);
            return result;
        }
        case ZYDIS_MNEMONIC_SHL:
        case ZYDIS_MNEMONIC_SHR:
        case ZYDIS_MNEMONIC_SAR: {
            // AL and AX use the same five-bit shift count as EAX.
            // Shifting one whole byte/word is not the identity.
            const auto count=width==64 ? 63u : 31u;
            if ((y.known&count)!=count) return bits(~mask,0);
            const auto n=static_cast<unsigned>(b&count);
            if (!n) return x;
            if (n>=width && op!=ZYDIS_MNEMONIC_SAR) return exact(0);
            if (op==ZYDIS_MNEMONIC_SHR)
                return bits((x.known>>n)|~low(width-n),a>>n).range(x.lo>>n,x.hi>>n);
            if (op==ZYDIS_MNEMONIC_SAR)
                return bits(*fold(op,width,x.known,n)|~mask,*fold(op,width,a,n));
            const auto result=bits((x.known<<n)|low(n)|~mask,(a<<n)&mask);
            return x.hi<=mask>>n ? result.range(x.lo<<n,x.hi<<n) : result;
        }
        default:return {};
        }
    }
};

// A bound is attached to one CFG edge. Retain its original width. A
// comparison of EDX constrains RDX only after a known upper-half write.
// Adjacent comparisons on the same unchanged lane can intersect even
// when their signed ranges straddle zero or the upper half is unknown.
struct Bound {
    using U64=std::uint64_t;
    struct Interval {
        U64 first,last;
        void intersect(const Interval &b) {
            first=std::max(first,b.first);
            last=std::min(last,b.last);
        }
        void clear() { first=1; last=0; }
        bool empty() const { return first>last; }
    };
    // Signed and unsigned order need independent bounds. Folding
    // either into the other can lose one complete comparison when
    // the signed interval crosses zero.
    Interval natural,signed_order;
    U64 known=0,value=0,nonzero=0;
    std::optional<U64> excluded;
    unsigned width,shift;
    // Exclusions and nonzero tests are not closed under intersection.
    // Borrow the corresponding guards from the enclosing query frames
    // until apply returns. No reference is carried by the result.
    const Bound *previous=nullptr;

    // A flipped sign bit puts a signed comparison in unsigned order.
    // Use the low nibble of Jcc, inverted on the fall-through edge.
    Bound(unsigned cc,unsigned bits,unsigned offset,U64 rhs,const Bound *pending,bool bit_test=false)
        : natural{0,fixed_width::low(bits)},signed_order(natural),width(bits),shift(offset) {
        rhs&=natural.last;
        if (bit_test) {
            if (cc==4) known=rhs;
            if (cc==5) {
                if (!rhs) natural.clear();
                else if (std::has_single_bit(rhs)) known=value=rhs;
                else nonzero=rhs;
            }
        } else {
            auto &r=cc>=12 ? signed_order : natural;
            const auto limit=cc>=12 ? rhs^(U64{1}<<(bits-1)) : rhs;
            switch (cc) {
            case 2: case 12: // below, less
                if (limit) r.last=limit-1;
                else r.clear();
                break;
            case 3: case 13: r.first=limit; break; // at least
            case 4: r.first=r.last=limit; break;   // equal
            case 5: excluded=rhs; break;           // unequal
            case 6: case 14: r.last=limit; break;  // at most
            case 7: case 15: // above, greater
                if (limit<r.last) r.first=limit+1;
                else r.clear();
                break;
            }
        }
        if (!pending || pending->width!=width || pending->shift!=shift) return;
        if ((pending->value^value)&pending->known&known) natural.clear();
        natural.intersect(pending->natural);
        signed_order.intersect(pending->signed_order);
        known|=pending->known;
        value|=pending->value;
        previous=pending->nonzero || pending->excluded ? pending : pending->previous;
    }

    Facts masked(Facts part) const {
        if (part.is_bottom() || !nonzero || (part.value&nonzero)) return part;
        auto possible=nonzero&~part.known;
        if (!possible) return Facts::bottom();
        if (std::has_single_bit(possible)) return part.constrain(possible,possible);
        // At a rejected endpoint all selected free bits are zero.
        // Setting the least of them gives the closest possible
        // successor. For the predecessor, borrow into that same bit.
        // Higher forced bits would require at least as large a step.
        const auto bit=possible&(~possible+1);
        const auto k=part.known|bit;
        const auto lo=(part.lo&nonzero) ? part.lo : Facts::next(part.lo,k,part.value|bit);
        const auto hi=(part.hi&nonzero) ? part.hi : ~Facts::next(~part.hi,k,part.known^part.value);
        part=part.range(lo,hi);
        possible&=~part.known;
        if (!(part.value&nonzero) && !possible) return Facts::bottom();
        if (!(part.value&nonzero) && std::has_single_bit(possible))
            return part.constrain(possible,possible);
        return part;
    }

    Facts filter(Facts part) const {
        if (part.is_bottom() || !excluded || *excluded<part.lo || *excluded>part.hi)
            return masked(part);
        const auto before=*excluded==part.lo ? Facts::bottom() : masked(part.range(part.lo,*excluded-1));
        const auto after=*excluded==part.hi ? Facts::bottom() : masked(part.range(*excluded+1,part.hi));
        return before.join(after);
    }

    Facts refine(Facts part) const {
        for (auto guard=this;guard && !part.is_bottom();guard=guard->previous)
            part=guard->filter(part);
        return part;
    }

    Facts apply(Facts x) const {
        if (natural.empty() || signed_order.empty() || x.is_bottom()) return Facts::bottom();
        const auto mask=fixed_width::low(width);
        auto part=x.slice(width,shift);
        if (known) part=part.constrain(known,value);
        if (natural.first || natural.last!=mask) part=part.range(natural.first,natural.last);
        if (part.is_bottom()) return part;
        if (signed_order.first || signed_order.last!=mask) {
            const auto sign=U64{1}<<(width-1);
            const auto lo=signed_order.first^sign,hi=signed_order.last^sign;
            if (lo<=hi) part=refine(part.range(lo,hi));
            else {
                // Test both sign halves before joining their hull.
                const auto neg=refine(part.range(lo,mask)),pos=refine(part.range(0,hi));
                part=neg.join(pos);
            }
        } else part=refine(part);
        if (part.is_bottom() || width==64) return part;
        x=x.constrain((part.known&mask)<<shift,part.value<<shift);
        if (!shift) x=x.restrict_low(width,part.lo,part.hi);
        return x;
    }
};

inline unsigned byte_shift(ZydisRegister r) {
    return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH ? 8 : 0;
}

// Keep the identity of a value across register copies and AND masks.
// Each conditional transfer supplied to step() must be an actual edge
// on the path. Unknown writes, alternate entries and memory operations
// terminate the proof in the caller.
class EdgeConstraints {
    using U64=std::uint64_t;
    struct Source {
        unsigned id;
        U64 mask;
        std::optional<U64> literal{};
    };
    struct Operand {
        Source source;
        unsigned width,shift;
        U64 right;
        bool test;
    };
    struct Edge {
        unsigned id,width,shift,cc;
        U64 value;
        bool test;
        U64 retained=UINT64_MAX;

        Facts apply(Facts x,unsigned offset) const {
            if (retained!=UINT64_MAX && retained!=low(width)) {
                // Compare the projected value, then lift back only
                // bits actually copied from the original register.
                // A zero introduced by AND cannot constrain its input.
                const auto prior=x.slice(width,offset);
                if (prior.is_bottom()) return prior;
                const auto masked=Facts::bits(prior.known|~retained,prior.value&retained);
                const auto part=Bound(cc,width,0,value,nullptr).apply(masked);
                if (part.is_bottom()) return part;
                return x.constrain((part.known&retained)<<offset,(part.value&retained)<<offset);
            }
            return Bound(cc,width,offset,value,nullptr,test).apply(x);
        }
    };
    std::array<Source,16> regs{};
    unsigned next=0;
    std::optional<Operand> flags;
    std::vector<Edge> path;

    static bool ordinary(const ZydisDecodedInstruction &ins) {
        return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK)) &&
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR;
    }
    static bool conditional(const ZydisDecodedInstruction &ins) {
        return ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
            ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
             (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
    }
    std::optional<Edge> edge(const ZydisDecodedInstruction &ins,bool taken) const {
        if (!flags || !ordinary(ins) || !conditional(ins)) return {};
        auto cc=unsigned(ins.opcode&15)^!taken;
        const auto &[source,width,shift,right,test]=*flags;
        const auto mask=(source.mask>>shift)&low(width);
        if (test) {
            if (cc<=3) // OF and CF are clear.
                return Edge{source.id,width,shift,cc&1 ? 4u : 5u,0,true};
            if (cc==6 || cc==7) cc-=2;
            if (cc==8 || cc==9 || cc==12 || cc==13)
                return Edge{source.id,width,shift,cc&1 ? 4u : 5u,mask&right&(U64{1}<<(width-1)),true};
            if (cc==14 || cc==15) return Edge{source.id,width,shift,cc,0,false,mask&right};
            if (cc!=4 && cc!=5) return {};
            return Edge{source.id,width,shift,cc,mask&right,true};
        }
        if (cc<2 || (cc>7 && cc<12)) return {};
        if (!right && (cc==4 || cc==5)) return Edge{source.id,width,shift,cc,mask,true};
        return Edge{source.id,width,shift,cc,right,false,mask};
    }
    bool possible(const Edge &last) const {
        auto physical=Facts::top();
        for (const auto &e:path) if (e.id==last.id)
            physical=e.apply(physical,e.shift);
        physical=last.apply(physical,last.shift);
        // An earlier exclusion or multi-bit nonzero test may only become
        // decisive after the last comparison fixes the relevant bits.
        for (auto it=path.rbegin();it!=path.rend();++it) if (it->id==last.id)
            physical=it->apply(physical,it->shift);
        if (physical.is_bottom()) return false;
        // Keep the two sign halves separate. Joining them too early
        // loses a bound such as i32(x)<5 when RAX[63:32] is unknown.
        const auto sign=U64{1}<<(last.width-1);
        const auto part=physical.slice(last.width,last.shift);
        auto positive=part.range(0,sign-1);
        auto negative=part.range(sign,low(last.width));
        const auto intersect=[&](const Edge &e) {
            positive=e.apply(positive,0);
            negative=e.apply(negative,0);
        };
        for (const auto &e:path)
            if (e.id==last.id && e.width==last.width && e.shift==last.shift) intersect(e);
        intersect(last);
        for (auto it=path.rbegin();it!=path.rend();++it)
            if (it->id==last.id && it->width==last.width && it->shift==last.shift) intersect(*it);
        return !positive.is_bottom() || !negative.is_bottom();
    }
public:
    EdgeConstraints() {
        for (auto &r:regs) r={next++,UINT64_MAX};
    }
    void literal(unsigned reg,U64 value) {
        if (reg<regs.size()) regs[reg]={next++,UINT64_MAX,value};
    }
    bool step(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,bool taken=false) {
        if (!ordinary(ins)) return false;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) return true;
        if (conditional(ins)) {
            if (const auto e=edge(ins,taken)) path.push_back(*e);
            // A Jcc observes the flags without changing them. Another
            // Jcc may use the same writer after flag-preserving moves.
            return true;
        }
        if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto left=gpr_number(v[0].reg.value);
        const auto right=v[1].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(v[1].reg.value) : -1;
        const bool literal=v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        if (left<0 || (right<0 && !literal)) return false;
        const unsigned width=v[0].size;
        if (width!=8 && width!=16 && width!=32 && width!=64) return false;
        const auto mask=low(width);
        auto &src=regs[left];
        const auto immediate=literal ? v[1].imm.value.u&mask : mask;
        if (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP) {
            const bool test=m==ZYDIS_MNEMONIC_TEST;
            if (literal || (test && v[0].reg.value==v[1].reg.value))
                flags=Operand{src,width,byte_shift(v[0].reg.value),immediate,test};
            else if (!test && v[0].reg.value==v[1].reg.value)
                flags=Operand{Source{next++,mask,U64{0}},width,0,0,false};
            else if (right>=0 && regs[right].literal) {
                const auto &rhs=regs[right];
                const auto known=((*rhs.literal&rhs.mask)>>byte_shift(v[1].reg.value))&mask;
                flags=Operand{src,width,byte_shift(v[0].reg.value),known,test};
            }
            else flags.reset();
            return true;
        }
        if (width!=32 && width!=64) return false;
        if (m==ZYDIS_MNEMONIC_MOVZX && right>=0 && !byte_shift(v[1].reg.value)) {
            src=regs[right];
            src.mask&=low(v[1].size);
            return true;
        }
        if (m==ZYDIS_MNEMONIC_MOV) {
            src=literal ? Source{next++,mask,immediate} : regs[right];
            src.mask&=mask;
            return true;
        }
        if (m==ZYDIS_MNEMONIC_AND && literal) {
            src.mask&=immediate;
            flags=Operand{src,width,0,mask,true};
            return true;
        }
        if (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_ADD ||
            m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_SUB) {
            const bool clear=right==left && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB);
            std::optional<U64> number;
            if (clear) number=0;
            else if (src.literal && (literal || regs[right].literal))
                number=fold(m,width,*src.literal&src.mask,
                            literal ? immediate : *regs[right].literal&regs[right].mask);
            src={next++,mask,number};
            if (clear || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND)
                flags=Operand{src,width,0,mask,true};
            else flags.reset();
            return true;
        }
        return false;
    }

    // Only publish a direction when one arm is proven impossible
    // and the other still has values. An already-unreachable branch
    // cannot supply a useful flag predicate.
    std::optional<bool> forced(const ZydisDecodedInstruction &branch) const {
        if (flags && flags->source.literal && ordinary(branch) && conditional(branch)) {
            const auto &[source,width,shift,right,test]=*flags;
            const auto cc=unsigned(branch.opcode&15);
            const auto lhs=((*source.literal&source.mask)>>shift)&low(width);
            const auto result=test ? lhs&right : (lhs-right)&low(width);
            const auto sign=U64{1}<<(width-1);
            if (cc<=1) return bool(!test && ((lhs^right)&(lhs^result)&sign))!=bool(cc&1);
            if (cc==8 || cc==9) return bool(result&sign)!=bool(cc&1);
            if (cc==10 || cc==11) return unsigned(std::popcount(std::uint8_t(result))&1)==(cc&1);
            // TEST establishes the same arithmetic flags as comparing
            // the masked value against zero.
            if ((cc>=2 && cc<=7) || cc>=12)
                return !Bound(cc,width,0,test ? 0 : right,nullptr)
                    .apply(Facts::exact(test ? lhs&right : lhs)).is_bottom();
        }
        const auto yes=edge(branch,true),no=edge(branch,false);
        if (!yes || !no) return {};
        const auto a=possible(*yes),b=possible(*no);
        if (a==b) return {};
        return a;
    }
};

inline bool literal_barrier(const ZydisDecodedInstruction &ins,unsigned subsystem) {
    return ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || ins.meta.category==ZYDIS_CATEGORY_CALL ||
           ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSTEM ||
           ins.meta.category==ZYDIS_CATEGORY_SYSCALL || ins.meta.category==ZYDIS_CATEGORY_UINTR ||
           ins.meta.category==ZYDIS_CATEGORY_VTX || ins.meta.category==ZYDIS_CATEGORY_SGX ||
           ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN || terminal_instruction(ins,subsystem);
}

// Unknown one-operand forms do not request a value (or consume a
// predecessor budget). INC/DEC/NOT and NEG all wrap at operand width.
template<class Result>
inline Result unary(ZydisMnemonic m,unsigned width,const auto &read) {
    switch (m) {
    case ZYDIS_MNEMONIC_INC: return Result::arithmetic(ZYDIS_MNEMONIC_ADD,width,read(),Result::exact(1));
    case ZYDIS_MNEMONIC_DEC: return Result::arithmetic(ZYDIS_MNEMONIC_SUB,width,read(),Result::exact(1));
    case ZYDIS_MNEMONIC_NEG: return Result::arithmetic(ZYDIS_MNEMONIC_SUB,width,Result::exact(0),read());
    case ZYDIS_MNEMONIC_NOT: return Result::arithmetic(ZYDIS_MNEMONIC_XOR,width,read(),Result::exact(low(width)));
    default: return {};
    }
}

// A full 32- or 64-bit register definition. Each caller supplies its own
// predecessor walk and budget. Only a full-width copy can pass a request
// for a stack address through to the defining instruction.
template<class Result=Facts>
inline Result gpr_definition(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                            const auto &read,unsigned *stack_offset=nullptr) {
    using U64=std::uint64_t;
    const auto m=ins.mnemonic;
    const auto count=ins.operand_count_visible;
    if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (v[0].size!=32 && v[0].size!=64) ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK))
        return {};
    const unsigned width=v[0].size;
    if (const auto n=direct_gpr_literal(ins,v)) return Result::exact(*n);
    if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        ins.address_width==64) {
        const auto &mem=v[1].mem;
        if (mem.base==ZYDIS_REGISTER_RIP) return {};
        if (stack_offset && width==64 && mem.base==ZYDIS_REGISTER_RSP &&
            mem.index==ZYDIS_REGISTER_NONE && mem.disp.value>=32 && mem.disp.value<=INT32_MAX) {
            *stack_offset=static_cast<unsigned>(mem.disp.value);
            return {};
        }
        const auto base=mem.base==ZYDIS_REGISTER_NONE ? Result::exact(0) : read(mem.base);
        auto add=Result::exact(U64(mem.disp.value));
        if (mem.index!=ZYDIS_REGISTER_NONE) {
            // Two uses of one physical input are correlated. Evaluating
            // separate addends loses parity and invents cross-products
            // of sparse alternatives. Reduce modulo the destination width.
            if (mem.index==mem.base) {
                const auto product=Result::arithmetic(ZYDIS_MNEMONIC_IMUL,width,base,Result::exact(1+mem.scale));
                return Result::arithmetic(ZYDIS_MNEMONIC_ADD,width,product,add);
            }
            const auto scaled=Result::arithmetic(ZYDIS_MNEMONIC_IMUL,width,read(mem.index),Result::exact(mem.scale));
            add=Result::arithmetic(ZYDIS_MNEMONIC_ADD,width,scaled,add);
        }
        return Result::arithmetic(ZYDIS_MNEMONIC_ADD,width,base,add);
    }
    if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
        m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
        const auto &arg=v[1];
        if (!arg.size || arg.size>64) return {};
        const bool reg=arg.type==ZYDIS_OPERAND_TYPE_REGISTER;
        const auto src=reg ? read(arg.reg.value,
            m==ZYDIS_MNEMONIC_MOV && width==64 && arg.size==64 ? stack_offset : nullptr) : Result{};
        const bool sign=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
        return src.extend(arg.size,sign,reg ? byte_shift(arg.reg.value) : 0).slice(width);
    }
    if (count==1) return unary<Result>(m,width,[&] { return read(v[0].reg.value); });
    if (count==2 && (m==ZYDIS_MNEMONIC_ADC || m==ZYDIS_MNEMONIC_SBB)) {
        // CF is unconstrained at this entry point. Both results have
        // to be covered, even where only one wraps through the modulus.
        if (v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER)
            return {};
        const auto op=m==ZYDIS_MNEMONIC_ADC ? ZYDIS_MNEMONIC_ADD : ZYDIS_MNEMONIC_SUB;
        const auto x=read(v[0].reg.value);
        const auto y=v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Result::exact(v[1].imm.value.u) :
                     v[1].reg.value==v[0].reg.value ? x : read(v[1].reg.value);
        const auto plain=Result::arithmetic(op,width,x,y);
        return plain.join(Result::arithmetic(op,width,plain,Result::exact(1)));
    }
    if (count!=2 && !(count==3 && m==ZYDIS_MNEMONIC_IMUL)) return {};
    switch (m) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_IMUL:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: break;
    default: return {};
    }
    const auto &x=v[count-2],&y=v[count-1];
    if (x.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (y.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE && y.type!=ZYDIS_OPERAND_TYPE_REGISTER)) return {};
    const auto l=read(x.reg.value);
    const auto right=y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Result::exact(y.imm.value.u) :
                     y.reg.value==x.reg.value ? l : read(y.reg.value);
    return Result::arithmetic(m,width,l,right);
}
} // namespace dfa::native::fixed_width
