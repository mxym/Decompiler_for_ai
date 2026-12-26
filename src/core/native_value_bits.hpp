#pragma once

#include "native_integer.hpp"
#include <algorithm>

namespace dfa::native::fixed_width {

// Facts about a physical GPR, always in its original 64-bit coordinates.
// Only the bits selected by known have a value. [lo,hi] is an unsigned
// enclosure. Neither an empty intersection nor an unfinished walk supplies
// a literal. A use can still prove a narrower projection on its own.
struct Facts {
    using U64=std::uint64_t;
    U64 known=0,value=0,lo=0,hi=UINT64_MAX;

    static constexpr Facts exact(U64 v) { return {UINT64_MAX,v,v,v}; }
    static constexpr Facts bits(U64 k,U64 v) { return {k,k&v,k&v,v|~k}; }
    constexpr bool full() const { return known==UINT64_MAX; }
    constexpr bool empty() const { return !known && !lo && hi==UINT64_MAX; }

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
        if ((first^value)&known) first=next(first,known,value);
        if ((last^value)&known) last=~next(~last,known,known^value);
        if (first>last || ((first^value)&known) || ((last^value)&known)) return {};
        if (first==last) return exact(first);
        const auto prefix=~(2*std::bit_floor(first^last)-1);
        return {known|prefix,value|(first&prefix),first,last};
    }

    constexpr Facts constrain(U64 k,U64 v) const {
        if ((v^value)&known&k) return {};
        return bits(known|k,value|(v&k)).range(lo,hi);
    }

    constexpr Facts join(Facts b) const {
        if (empty() || b.empty()) return {};
        const auto common=known&b.known&~(value^b.value);
        return bits(common,value).range(std::min(lo,b.lo),std::max(hi,b.hi));
    }

    constexpr Facts slice(unsigned width,unsigned shift=0) const {
        if (width==64 && !shift) return *this;
        const auto mask=low(width);
        const auto out=bits((known>>shift)|~mask,(value>>shift)&mask);
        if (((lo^hi)>>shift)&~mask) return out;
        return out.range((lo>>shift)&mask,(hi>>shift)&mask);
    }

    // Adding a bound to a subregister never implies an upper-half write.
    // Preserve the interval as well if its upper part is already fixed.
    constexpr Facts restrict_low(unsigned width,U64 first,U64 last) const {
        const auto mask=low(width);
        if (!((lo^hi)&~mask))
            return range((lo&~mask)|first,(lo&~mask)|last);
        const auto part=slice(width).range(first,last);
        return constrain(part.known&mask,part.value);
    }

    constexpr Facts extend(unsigned width,bool sign,unsigned shift=0) const {
        const auto v=slice(width,shift);
        if (!sign || width==64) return v;
        const auto high=~low(width),top=U64{1}<<(width-1);
        if (!(v.known&top)) return bits(v.known&~high,v.value);
        return v.value&top ? Facts{v.known,v.value|high,v.lo|high,v.hi|high} : v;
    }

    // Match the low contiguous known bits of modular arithmetic. Higher
    // bits can depend on carries from the first unknown bit.
    static constexpr Facts arithmetic(ZydisMnemonic op,unsigned width,Facts x,Facts y) {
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
            return bits(common|(x.known&~a)|(y.known&~b),a&b);
        case ZYDIS_MNEMONIC_OR:
            return bits(common|a|b,a|b);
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
                return x.hi<=mask-y.hi ? result.range(x.lo+y.lo,x.hi+y.hi) : result;
            }
            const auto result=bits(k,(a-b)&mask);
            return x.lo>=y.hi ? result.range(x.lo-y.hi,x.hi-y.lo) : result;
        }
        case ZYDIS_MNEMONIC_SHL:
        case ZYDIS_MNEMONIC_SHR:
        case ZYDIS_MNEMONIC_SAR: {
            const auto count=width-1;
            if ((y.known&count)!=count) return bits(~mask,0);
            const auto n=static_cast<unsigned>(b&count);
            if (!n) return x;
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
    U64 first,last,bias,known=0,value=0;
    unsigned width,shift;

    // A flipped sign bit puts a signed comparison in unsigned order.
    // Use the low nibble of Jcc, inverted on the fall-through edge.
    Bound(unsigned cc,unsigned bits,unsigned offset,U64 rhs,const Bound *pending,bool bit_test=false)
        : first(0),last(fixed_width::low(bits)),bias(cc>=12 ? U64{1}<<(bits-1) : 0),
          width(bits),shift(offset) {
        if (bit_test) {
            if (cc==4) known=rhs;
            if (cc==5 && std::has_single_bit(rhs)) known=value=rhs;
        } else {
            const auto limit=rhs^bias;
            switch (cc) {
            case 2: case 12: // below, less
                if (limit) last=limit-1;
                break;
            case 3: case 13: first=limit; break; // at least
            case 4: first=last=limit; break;     // equal
            case 6: case 14: last=limit; break;  // at most
            case 7: case 15: // above, greater
                if (limit<last) first=limit+1;
                break;
            }
        }
        if (!pending || pending->width!=width || pending->shift!=shift) return;
        if (!((pending->value^value)&pending->known&known)) {
            known|=pending->known;
            value|=pending->value;
        }
        if (pending->bias==bias) {
            first=std::max(first,pending->first);
            last=std::min(last,pending->last);
        } else if (bit_test) {
            first=pending->first;
            last=pending->last;
            bias=pending->bias;
        }
    }

    Facts apply(Facts x) const {
        if (first>last) return {};
        const auto mask=fixed_width::low(width);
        auto part=x.slice(width,shift);
        if (known) {
            part=part.constrain(known,value);
            if (part.empty()) return {};
        }
        const auto lo=first^bias,hi=last^bias;
        if (lo<=hi) part=part.range(lo,hi);
        else {
            // The negative and non-negative halves can each be empty
            // after a bit test. Both have a known sign if reachable.
            const auto neg=part.range(lo,mask),pos=part.range(0,hi);
            part=neg.empty() ? pos : pos.empty() ? neg : neg.join(pos);
        }
        if (part.empty()) return {};
        if (width==64) return part;
        x=x.constrain((part.known&mask)<<shift,part.value<<shift);
        if (!shift) x=x.restrict_low(width,part.lo,part.hi);
        return x;
    }
};

inline unsigned byte_shift(ZydisRegister r) {
    return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH ? 8 : 0;
}

inline bool literal_barrier(const ZydisDecodedInstruction &ins,unsigned subsystem) {
    return ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || ins.meta.category==ZYDIS_CATEGORY_CALL ||
           ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSTEM ||
           ins.meta.category==ZYDIS_CATEGORY_SYSCALL || ins.meta.category==ZYDIS_CATEGORY_UINTR ||
           ins.meta.category==ZYDIS_CATEGORY_VTX || ins.meta.category==ZYDIS_CATEGORY_SGX ||
           ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN || terminal_instruction(ins,subsystem);
}

// A full 32- or 64-bit register definition. Each caller supplies its own
// predecessor walk and budget. Only a full-width copy can pass a request
// for a stack address through to the defining instruction.
inline Facts gpr_definition(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                            const auto &read,unsigned *stack_offset=nullptr) {
    using U64=std::uint64_t;
    const auto m=ins.mnemonic;
    const auto count=ins.operand_count_visible;
    if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (v[0].size!=32 && v[0].size!=64) ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK))
        return {};
    const unsigned width=v[0].size;
    const auto mask=fixed_width::low(width);
    if (const auto n=direct_gpr_literal(ins,v)) return Facts::exact(*n);
    if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        ins.address_width==64) {
        const auto &mem=v[1].mem;
        if (mem.base==ZYDIS_REGISTER_RIP) return {};
        if (stack_offset && width==64 && mem.base==ZYDIS_REGISTER_RSP &&
            mem.index==ZYDIS_REGISTER_NONE && mem.disp.value>=32 && mem.disp.value<=INT32_MAX) {
            *stack_offset=static_cast<unsigned>(mem.disp.value);
            return {};
        }
        const auto base=mem.base==ZYDIS_REGISTER_NONE ? Facts::exact(0) : read(mem.base);
        auto add=Facts::exact(U64(mem.disp.value));
        if (mem.index!=ZYDIS_REGISTER_NONE) {
            const auto index=mem.index==mem.base ? base : read(mem.index);
            const auto scaled=Facts::arithmetic(ZYDIS_MNEMONIC_IMUL,width,index,Facts::exact(mem.scale));
            add=Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,scaled,add);
        }
        return Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,base,add);
    }
    if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
        m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
        const auto &arg=v[1];
        if (!arg.size || arg.size>64) return {};
        const bool reg=arg.type==ZYDIS_OPERAND_TYPE_REGISTER;
        const auto src=reg ? read(arg.reg.value,
            m==ZYDIS_MNEMONIC_MOV && width==64 && arg.size==64 ? stack_offset : nullptr) : Facts{};
        const bool sign=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
        return src.extend(arg.size,sign,reg ? byte_shift(arg.reg.value) : 0).slice(width);
    }
    if (count==1 && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
                     m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT)) {
        auto a=read(v[0].reg.value);
        if (m==ZYDIS_MNEMONIC_INC) return Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,a,Facts::exact(1));
        if (m==ZYDIS_MNEMONIC_DEC) return Facts::arithmetic(ZYDIS_MNEMONIC_SUB,width,a,Facts::exact(1));
        if (m==ZYDIS_MNEMONIC_NEG) return Facts::arithmetic(ZYDIS_MNEMONIC_SUB,width,Facts::exact(0),a);
        return Facts::arithmetic(ZYDIS_MNEMONIC_XOR,width,a,Facts::exact(mask));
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
    const auto right=y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Facts::exact(y.imm.value.u) :
                     y.reg.value==x.reg.value ? l : read(y.reg.value);
    return Facts::arithmetic(m,width,l,right);
}
} // namespace dfa::native::fixed_width
