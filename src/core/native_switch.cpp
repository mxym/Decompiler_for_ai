#include "native_switch.hpp"
#include "native_resume.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include "native_noreturn.hpp"
#include "native_unwind.hpp"
#include "native_xref_flow.hpp"
#include <bitset>
#include <cstring>

namespace dfa::native {
namespace {
struct Instruction {
    std::uint32_t ip;
    ZydisMnemonic m;
    unsigned length, address_width;
    ZydisDecodedOperand a, b;
    unsigned double_shift=0;
};
bool reg(const ZydisDecodedOperand &op, unsigned width = 0) {
    return op.type == ZYDIS_OPERAND_TYPE_REGISTER && (!width || op.size == width);
}
ZydisRegister parent(ZydisRegister r) { return enclosing64(r); }
bool high_byte(ZydisRegister r) { return r >= ZYDIS_REGISTER_AH && r <= ZYDIS_REGISTER_BH; }
std::uint64_t low(unsigned width) { return width >= 64 ? UINT64_MAX : (UINT64_C(1) << width)-1; }
bool upper_guard(ZydisMnemonic m) { return m==ZYDIS_MNEMONIC_JNBE || m==ZYDIS_MNEMONIC_JNB; }
bool range_branch(ZydisMnemonic m) { return upper_guard(m) || m==ZYDIS_MNEMONIC_JB; }
bool modeled(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVSX ||
           m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_LEA ||
           m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || range_branch(m);
}
// These operations may precede a selector comparison. A 32-bit write
// proves zero high bits even when the arithmetic result itself is unknown.
bool before_guard(ZydisMnemonic m,const ZydisDecodedOperand *ops) {
    switch (m) {
    case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_JZ: case ZYDIS_MNEMONIC_JNZ: return true;
    case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_XOR: return reg(ops[0],32);
    case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR:
        return reg(ops[0],32) && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && (ops[1].imm.value.u&31);
    default: return false;
    }
}
// These instructions may be scheduled between the range branch and the
// indirect jump. Only the explicit first operand can write a GPR. Match
// SIMD operations by their explicit destination. Never infer independence
// from a mnemonic shared with a string operation or from implicit writes.
bool scheduled_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_BT:
        return reg(ops[0]);
    case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_INC:
        return reg(ops[0],64);
    case ZYDIS_MNEMONIC_XOR:
        return reg(ops[0]) && reg(ops[1]) && ops[0].size>=32 && ops[0].reg.value!=ops[1].reg.value;
    case ZYDIS_MNEMONIC_CWD: case ZYDIS_MNEMONIC_CDQ: case ZYDIS_MNEMONIC_CQO:
        return reg(ops[0]) && parent(ops[0].reg.value)==ZYDIS_REGISTER_RDX;
    case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_SHL:
        return ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (reg(ops[0],64) || (reg(ops[0],32) && (ops[1].imm.value.u&31)));
    case ZYDIS_MNEMONIC_IMUL:
        // The one-operand form has hidden RDX:RAX destinations.
        return ins.operand_count_visible>=2 && (reg(ops[0],32) || reg(ops[0],64));
    case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_MOVSD:
        return reg(ops[0]) && ZydisRegisterGetClass(ops[0].reg.value)==ZYDIS_REGCLASS_XMM;
    case ZYDIS_MNEMONIC_CVTTSD2SI: case ZYDIS_MNEMONIC_CVTTSS2SI:
        return reg(ops[0],32) || reg(ops[0],64);
    default: break;
    }
    // A vector spill does not change a GPR. Keep its full memory write
    // in the window so a reloaded memory selector still checks aliases.
    if (ins.operand_count_visible==2 && ins.operand_count==2 && ops[0].size==128 &&
        frame_slot(ops[0],ins.address_width) && ops[0].actions==ZYDIS_OPERAND_ACTION_WRITE &&
        reg(ops[1],128) && ZydisRegisterGetClass(ops[1].reg.value)==ZYDIS_REGCLASS_XMM &&
        ops[1].actions==ZYDIS_OPERAND_ACTION_READ)
        return ins.mnemonic==ZYDIS_MNEMONIC_MOVUPS || ins.mnemonic==ZYDIS_MNEMONIC_MOVAPS ||
               ins.mnemonic==ZYDIS_MNEMONIC_MOVDQU || ins.mnemonic==ZYDIS_MNEMONIC_MOVDQA;
    if (!ins.operand_count_visible || ins.operand_count!=ins.operand_count_visible ||
        !reg(ops[0]) || !(ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
    const auto cls=ZydisRegisterGetClass(ops[0].reg.value);
    if (cls!=ZYDIS_REGCLASS_XMM && cls!=ZYDIS_REGCLASS_YMM && cls!=ZYDIS_REGCLASS_ZMM) return false;
    for (unsigned i=1;i<ins.operand_count_visible;++i)
        if (ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return false;
    return true;
}
using Window = std::span<const Instruction>;
int writer(Window w, int before, ZydisRegister r) {
    for (int i=before-1;i>=0;--i) {
        const auto &v=w[i];
        if (v.m==ZYDIS_MNEMONIC_PUSH) {
            if (r==ZYDIS_REGISTER_RSP) return i;
            continue;
        }
        if (v.m!=ZYDIS_MNEMONIC_CMP && v.m!=ZYDIS_MNEMONIC_TEST && v.m!=ZYDIS_MNEMONIC_NOP && v.m!=ZYDIS_MNEMONIC_BT &&
            reg(v.a) && parent(v.a.reg.value)==r)
            return i;
    }
    return -1;
}
struct Producer {
    ZydisRegister reg;
    int before, definition;
};
// A copy keeps the source's old value even if that register is later reused.
Producer producer(Window w,int before,ZydisRegister r) {
    for (;;) {
        const int at=writer(w,before,r);
        if (at<0 || w[at].m!=ZYDIS_MNEMONIC_MOV || !reg(w[at].a,64) || !reg(w[at].b,64))
            return {r,before,at};
        r=w[at].b.reg.value;
        before=at;
    }
}
struct Bits {
    int definition;
    ZydisRegister source;
    std::uint64_t mask;
    bool operator==(const Bits &) const = default;
};
// Prove equality of the checked bits and the entire 64-bit table index.
// 32-bit writes clear upper bits. An 8/16-bit AND preserves the other bits.
Bits value_before(Window w, int before, ZydisRegister r, std::uint64_t mask, std::uint32_t &first) {
    for (;;) {
        r=parent(r);
        const int at=writer(w,before,r);
        if (at<0) return {at,r,mask};
        const auto &v=w[at];
        first=std::min(first,v.ip);
        if (high_byte(v.a.reg.value)) return {at,r,mask};
        const auto written=low(v.a.size);
        if (v.a.size==32) mask &= UINT32_MAX;
        if (v.m==ZYDIS_MNEMONIC_AND && v.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            mask &= ~written | (v.b.imm.value.u & written);
        } else if ((v.m==ZYDIS_MNEMONIC_MOV || v.m==ZYDIS_MNEMONIC_MOVZX ||
                   ((v.m==ZYDIS_MNEMONIC_MOVSX || v.m==ZYDIS_MNEMONIC_MOVSXD) && !(mask & ~low(v.b.size)))) &&
                   !(mask & ~written)) {
            mask &= low(v.b.size);
            if (!reg(v.b) || high_byte(v.b.reg.value)) return {at,r,mask};
            r=v.b.reg.value;
        } else return {at,r,mask};
        before=at;
    }
}

// Track both ends of an extracted field. Distinct output positions
// need distinct input bits, even if one path copies the source before
// the other shifts it. Every iteration consumes an earlier definition.
struct Field { Bits input; std::uint64_t output; };
std::optional<Field> field(Window w,Bits bits,std::uint32_t &first) {
    int offset=0;
    while (bits.definition>=0 && bits.mask) {
        const auto &op=w[bits.definition];
        if (high_byte(op.a.reg.value) || (bits.mask & ~low(op.a.size))) return {};
        auto source=op.a.reg.value;
        unsigned shift;
        const bool right=op.m==ZYDIS_MNEMONIC_SHR;
        if ((right || op.m==ZYDIS_MNEMONIC_SHL) && op.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            shift=static_cast<unsigned>(op.b.imm.value.u)&(op.a.size==64 ? 63 : 31);
            if (!shift || shift>=op.a.size) return {};
        } else if (op.m==ZYDIS_MNEMONIC_LEA && op.address_width==64 &&
                   op.b.mem.base==ZYDIS_REGISTER_NONE && !op.b.mem.disp.value &&
                   ZydisRegisterGetClass(op.b.mem.index)==ZYDIS_REGCLASS_GPR64) {
            source=op.b.mem.index;
            shift=op.b.mem.scale==8 ? 3 : op.b.mem.scale==4 ? 2 : op.b.mem.scale==2 ? 1 : 0;
        } else if ((op.m==ZYDIS_MNEMONIC_MOV || op.m==ZYDIS_MNEMONIC_MOVZX) &&
                   op.b.type==ZYDIS_OPERAND_TYPE_MEMORY) break;
        else return {};
        const auto mask=right ? ((bits.mask<<shift)&low(op.a.size)) : (bits.mask>>shift);
        offset+=right ? -static_cast<int>(shift) : static_cast<int>(shift);
        bits=value_before(w,bits.definition,source,mask,first);
    }
    if (!bits.mask || offset<=-64 || offset>=64) return {};
    return Field{bits,offset<0 ? bits.mask>>(-offset) : bits.mask<<offset};
}

// Clang often selects LEA for two disjoint bit fields. With no carry
// between their positions the scaled addition is equivalent to OR.
std::optional<std::uint64_t> packed_mask(Window w,const Bits &index,std::uint32_t &first) {
    const auto &op=w[index.definition];
    if (index.mask!=low(op.a.size) || op.a.size<32) return {};
    ZydisRegister a,b;
    std::uint64_t scale=1;
    unsigned drop=0;
    if ((op.m==ZYDIS_MNEMONIC_OR || op.double_shift) && reg(op.b)) {
        a=op.a.reg.value;
        b=op.b.reg.value;
        // SHRD uses the upper bits of the first operand followed by
        // the low bits of the second, read before either is changed.
        if (op.double_shift) {
            drop=op.double_shift;
            scale=UINT64_C(1)<<(op.a.size-drop);
        }
    } else if (op.m==ZYDIS_MNEMONIC_LEA && op.address_width==64 && !op.b.mem.disp.value &&
               ZydisRegisterGetClass(op.b.mem.base)==ZYDIS_REGCLASS_GPR64 &&
               ZydisRegisterGetClass(op.b.mem.index)==ZYDIS_REGCLASS_GPR64) {
        a=op.b.mem.base;
        b=op.b.mem.index;
        scale=op.b.mem.scale;
    } else return {};
    if (!scale || a==b) return {};
    const auto left=field(w,value_before(w,index.definition,a,(index.mask<<drop)&index.mask,first),first);
    const auto right=field(w,value_before(w,index.definition,b,index.mask/scale,first),first);
    if (!left || !right || ((left->output>>drop) & (right->output*scale))) return {};
    // Different register names do not imply independent bits when
    // both chains end in memory reads that could alias.
    const bool same=left->input.source==right->input.source;
    if (same && left->input.definition!=right->input.definition) return {};
    if ((same || (left->input.definition>=0 && right->input.definition>=0)) &&
        (left->input.mask & right->input.mask)) return {};
    return (left->output>>drop) | (right->output*scale);
}

bool table_address(const Instruction &v) {
    return v.m==ZYDIS_MNEMONIC_LEA && reg(v.a,64) && v.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        v.address_width==64 && v.b.mem.base==ZYDIS_REGISTER_RIP && v.b.mem.index==ZYDIS_REGISTER_NONE;
}

// Find the two inputs of the address calculation. Both ADD orders and
// LEA dst,[origin+offset] occur, including copies on either side of the sum.
struct Dispatch {
    int load, sum;
    ZydisRegister origin;
    std::int64_t displacement;
    bool pointers=false;
    // Address formation and the memory read can be separated by register
    // reuse. The subscript and table base belong to the earlier instruction.
    int address=-1;
};
// Non-PIE binaries often use the indexed memory operand directly in
// JMP. A separate MOV can load the same pointer before a register jump.
bool pointer_load(unsigned address_width,const ZydisDecodedOperand &op) {
    if (address_width!=64 || op.type!=ZYDIS_OPERAND_TYPE_MEMORY || op.size!=64) return false;
    const auto &m=op.mem;
    return m.type==ZYDIS_MEMOP_TYPE_MEM && m.scale==8 &&
           (m.base==ZYDIS_REGISTER_NONE || ZydisRegisterGetClass(m.base)==ZYDIS_REGCLASS_GPR64) &&
           ZydisRegisterGetClass(m.index)==ZYDIS_REGCLASS_GPR64 && m.base!=m.index &&
           (m.segment==ZYDIS_REGISTER_DS || m.segment==ZYDIS_REGISTER_SS);
}
bool indexed_load(const Instruction &v) {
    if (v.address_width!=64 || v.b.type!=ZYDIS_OPERAND_TYPE_MEMORY) return false;
    const auto &m=v.b.mem;
    return m.type==ZYDIS_MEMOP_TYPE_MEM && ZydisRegisterGetClass(m.base)==ZYDIS_REGCLASS_GPR64 &&
           ZydisRegisterGetClass(m.index)==ZYDIS_REGCLASS_GPR64 && m.base!=m.index &&
           m.scale*8==v.b.size && (m.segment==ZYDIS_REGISTER_DS || m.segment==ZYDIS_REGISTER_SS);
}
bool simple_memory(unsigned bits,const ZydisDecodedOperand &op) {
    return bits==64 && op.type==ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           (op.mem.segment==ZYDIS_REGISTER_DS || op.mem.segment==ZYDIS_REGISTER_SS) &&
           ZydisRegisterGetClass(op.mem.base)==ZYDIS_REGCLASS_GPR64 && op.mem.index==ZYDIS_REGISTER_NONE;
}
int address_definition(Window w,int at,const ZydisDecodedOperand &op) {
    if (!simple_memory(w[at].address_width,op)) return -1;
    const int pos=producer(w,at,op.mem.base).definition;
    if (pos<0) return -1;
    const auto &v=w[pos];
    if (v.m!=ZYDIS_MNEMONIC_LEA || !reg(v.a,64) || v.address_width!=64 ||
        v.b.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.b.mem.scale*8!=op.size ||
        ZydisRegisterGetClass(v.b.mem.base)!=ZYDIS_REGCLASS_GPR64 ||
        ZydisRegisterGetClass(v.b.mem.index)!=ZYDIS_REGCLASS_GPR64 ||
        v.b.mem.base==v.b.mem.index) return -1;
    return pos;
}
std::optional<Dispatch> dispatch(Window w,int jump) {
    if (pointer_load(w[jump].address_width,w[jump].a))
        return Dispatch{jump,jump,ZYDIS_REGISTER_NONE,0,true};
    if (!reg(w[jump].a,64)) {
        if (w[jump].a.size==64)
            if (const auto at=address_definition(w,jump,w[jump].a);at>=0)
                return Dispatch{jump,jump,ZYDIS_REGISTER_NONE,0,true,at};
        return {};
    }
    const int sum=producer(w,jump,w[jump].a.reg.value).definition;
    if (sum<0 || !reg(w[sum].a,64)) return {};
    const auto &op=w[sum];
    if (op.m==ZYDIS_MNEMONIC_MOV && pointer_load(op.address_width,op.b))
        return Dispatch{sum,sum,ZYDIS_REGISTER_NONE,0,true};
    if (op.m==ZYDIS_MNEMONIC_MOV && op.b.size==64)
        if (const auto at=address_definition(w,sum,op.b);at>=0)
            return Dispatch{sum,sum,ZYDIS_REGISTER_NONE,0,true,at};
    ZydisRegister left,right;
    std::int64_t displacement=0;
    // A pointer-sized label difference can be added directly from memory.
    if (op.m==ZYDIS_MNEMONIC_ADD && op.b.size==64 && indexed_load(op))
        return Dispatch{sum,sum,op.a.reg.value,0};
    if (op.m==ZYDIS_MNEMONIC_ADD && reg(op.b,64)) {
        left=op.a.reg.value;
        right=op.b.reg.value;
    } else if (op.m==ZYDIS_MNEMONIC_LEA && op.address_width==64 &&
               op.b.type==ZYDIS_OPERAND_TYPE_MEMORY && op.b.mem.scale==1 &&
               ZydisRegisterGetClass(op.b.mem.base)==ZYDIS_REGCLASS_GPR64 &&
               ZydisRegisterGetClass(op.b.mem.index)==ZYDIS_REGCLASS_GPR64) {
        left=op.b.mem.base;
        right=op.b.mem.index;
        displacement=op.b.mem.disp.value;
    } else return {};
    if (left==right) return {};
    for (auto r:{left,right}) {
        const int load=producer(w,sum,r).definition;
        if (load<0) continue;
        const auto &v=w[load];
        const auto address=address_definition(w,load,v.b);
        if (address<0 && !indexed_load(v)) continue;
        // A MOVSX into EAX would clear RAX's upper half, so it cannot
        // represent a negative byte/word delta in a 64-bit address.
        if ((v.m==ZYDIS_MNEMONIC_MOVSXD && reg(v.a,64) && v.b.size==32) ||
            (v.m==ZYDIS_MNEMONIC_MOV && (reg(v.a,32) || reg(v.a,64))) ||
            ((v.b.size==8 || v.b.size==16) && ((v.m==ZYDIS_MNEMONIC_MOVSX && reg(v.a,64)) ||
             (v.m==ZYDIS_MNEMONIC_MOVZX && (reg(v.a,32) || reg(v.a,64))))))
            return Dispatch{load,sum,r==left ? right : left,displacement,false,address};
    }
    return {};
}

// GCC label differences can be narrower than an RVA. Read exactly one
// slot and extend it in the same way as the instruction feeding the ADD.
std::int64_t table_delta(const std::uint8_t *p,unsigned width,bool sign) {
    if (width==1) return sign ? static_cast<std::int8_t>(*p) : *p;
    if (width==2) {
        std::uint16_t value;
        std::memcpy(&value,p,2);
        return sign ? static_cast<std::int16_t>(value) : value;
    }
    if (width==4) {
        std::uint32_t value;
        std::memcpy(&value,p,4);
        return sign ? std::int64_t(static_cast<std::int32_t>(value)) : std::int64_t(value);
    }
    std::int64_t value;
    std::memcpy(&value,p,8);
    return value;
}

// MOV, LEA and alignment padding preserve the condition codes. SUB sets
// the same flags as CMP, but its input needs a separate saved-value proof.
int compare_for(Window w,int guard,bool allow_sub=false) {
    for (int i=guard-1;i>=0;--i) {
        switch (w[i].m) {
        case ZYDIS_MNEMONIC_CMP: return i;
        case ZYDIS_MNEMONIC_SUB: return allow_sub && reg(w[i].a) ? i : -1;
        case ZYDIS_MNEMONIC_JNLE: {
            // CMP x,N; JG other; JA default. The first branch
            // preserves flags and cannot remove an in-range index
            // when N is nonnegative in the comparison width.
            if (i!=guard-1 || !i || !upper_guard(w[guard].m)) return -1;
            const auto &cmp=w[i-1];
            if (cmp.m!=ZYDIS_MNEMONIC_CMP || !reg(cmp.a) || !cmp.a.size ||
                cmp.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                (cmp.b.imm.value.u&(UINT64_C(1)<<(cmp.a.size-1)))) return -1;
            break;
        }
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_NOP: break;
        default: return -1;
        }
    }
    return -1;
}

// GCC sometimes computes the bucket before comparing the original
// input. Both reads must see the same value, at the same width. A
// comparison of the already shifted register is a normal guard.
unsigned bucket_shift(Window w,int compare,const Bits &index,std::uint32_t &first) {
    if (index.definition<0 || index.definition>=compare) return 0;
    const auto &op=w[index.definition];
    const auto &checked=w[compare].a;
    if (op.m!=ZYDIS_MNEMONIC_SHR || !reg(op.a) || high_byte(op.a.reg.value) ||
        op.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !reg(checked,op.a.size) ||
        high_byte(checked.reg.value) || index.mask!=low(op.a.size)) return 0;
    // A byte/word shift needs an independent zero-extension. Its count
    // still uses five bits, not the logarithm of the operand width.
    const auto amount=static_cast<unsigned>(op.b.imm.value.u)&(op.a.size==64 ? 63u : 31u);
    if (!amount || amount>=op.a.size) return 0;
    auto begin=first;
    const auto source=value_before(w,index.definition,op.a.reg.value,index.mask,begin);
    // A zero-extended byte or word can cover the whole guarded range
    // even when both the comparison and shift use dword registers.
    if ((source.mask & (source.mask+1)) || (w[compare].b.imm.value.u & index.mask)>source.mask ||
        (source.definition>=0 && w[source.definition].m==ZYDIS_MNEMONIC_MOV &&
        w[source.definition].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
        source!=value_before(w,compare,checked.reg.value,index.mask,begin)) return 0;
    first=begin;
    return amount;
}

// The guard and the load can recompute the same biased index in
// different registers. Compare the low bits actually used, after
// proving that the full address index has no unaccounted high bits.
// A register copy can carry a common input across the guard. A second
// memory load, or even a partial write to a source, is a new definition.
struct SelectorSum {
    ZydisRegister base=ZYDIS_REGISTER_NONE,term=ZYDIS_REGISTER_NONE;
    int scale=0;
    std::uint64_t displacement=0;
};
std::optional<SelectorSum> selector_sum(const Instruction &op,std::uint64_t mask) {
    if (!reg(op.a) || high_byte(op.a.reg.value) || (mask&~low(op.a.size))) return {};
    if (op.m==ZYDIS_MNEMONIC_LEA && op.address_width==64) {
        const auto &m=op.b.mem;
        if ((m.base!=ZYDIS_REGISTER_NONE && ZydisRegisterGetClass(m.base)!=ZYDIS_REGCLASS_GPR64) ||
            (m.index!=ZYDIS_REGISTER_NONE && ZydisRegisterGetClass(m.index)!=ZYDIS_REGCLASS_GPR64)) return {};
        return SelectorSum{m.base,m.index,m.index==ZYDIS_REGISTER_NONE ? 0 : m.scale,
                           static_cast<std::uint64_t>(m.disp.value)&mask};
    }
    if (op.m!=ZYDIS_MNEMONIC_ADD && op.m!=ZYDIS_MNEMONIC_SUB) return {};
    const bool subtract=op.m==ZYDIS_MNEMONIC_SUB;
    SelectorSum result{parent(op.a.reg.value)};
    if (reg(op.b,op.a.size) && !high_byte(op.b.reg.value)) {
        result.term=parent(op.b.reg.value);
        result.scale=subtract ? -1 : 1;
    } else if (op.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto imm=op.b.imm.value.u;
        result.displacement=(subtract ? 0-imm : imm)&mask;
    } else return {};
    return result;
}

bool same_index(Window w,const Bits &a,const Bits &b,std::uint32_t &first) {
    if (a==b) return true;
    if (a.definition<0 || b.definition<0 || a.mask!=b.mask || !a.mask) return false;
    const auto x=selector_sum(w[a.definition],a.mask);
    if (!x) return false;
    const auto y=selector_sum(w[b.definition],b.mask);
    if (!y || x->scale!=y->scale || x->displacement!=y->displacement) return false;
    auto begin=first;
    const auto same=[&](ZydisRegister p,ZydisRegister q) {
        if (p==ZYDIS_REGISTER_NONE || q==ZYDIS_REGISTER_NONE) return p==q;
        if (p==q && writer(w,a.definition,p)==writer(w,b.definition,q)) return true;
        // A sparse mask after addition cannot also mask its inputs.
        // A changed low bit could carry into a bit that was retained.
        if (a.mask&(a.mask+1)) return false;
        const auto left=value_before(w,a.definition,p,a.mask,begin);
        return left==value_before(w,b.definition,q,a.mask,begin);
    };
    if (!same(x->base,y->base) || (x->scale && !same(x->term,y->term))) {
        if (x->scale!=1) return false;
        begin=first;
        if (!same(x->base,y->term) || !same(x->term,y->base)) return false;
    }
    first=begin;
    return true;
}

bool checked_index(Window w,int compare,const Bits &index,unsigned count,std::uint32_t &first) {
    const auto &op=w[compare].a;
    if (high_byte(op.reg.value)) return false;
    const auto checked=value_before(w,compare,op.reg.value,low(op.size),first);
    if (same_index(w,checked,index,first)) return true;
    // Narrowing an already bounded operand is exact if the retained low
    // bits hold the entire accepted interval. Do not admit extra high bits.
    if (index.mask!=checked.mask && !(index.mask & ~checked.mask) &&
        !(index.mask & (index.mask+1)) && count-1<=index.mask &&
        same_index(w,{checked.definition,checked.source,index.mask},index,first)) return true;
    if (index.definition<0) return false;
    const auto &ext=w[index.definition];
    // Clang narrows the comparison after a full-width logical shift.
    // For example SHR EAX,16 leaves AX equal to the complete RAX index.
    // Mask the immediate as the processor does. A variable count, SAR
    // or a partial-register shift cannot certify the omitted high bits.
    if (index.definition==checked.definition && index.source==checked.source &&
        ext.m==ZYDIS_MNEMONIC_SHR && (ext.a.size==32 || ext.a.size==64) &&
        ext.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto shift=ext.b.imm.value.u&(ext.a.size-1);
        const auto remaining=low(ext.a.size)>>shift;
        return !((checked.mask^index.mask)&remaining) && count-1<=(remaining&index.mask);
    }
    if ((ext.m!=ZYDIS_MNEMONIC_MOVSXD && ext.m!=ZYDIS_MNEMONIC_MOVSX) ||
        (reg(ext.b) && high_byte(ext.b.reg.value)) || ext.b.size>=64 || op.size<ext.b.size ||
        (ext.a.size<32 && (index.mask & ~low(ext.a.size))) ||
        (index.mask & low(ext.b.size))!=low(ext.b.size) ||
        count>(UINT64_C(1)<<(ext.b.size-1))) return false;
    // Zero and sign extension agree below the source sign bit.
    // Start at the extension output. A register source can be traced
    // through it. A load must be that very definition, not a second
    // read of the same address.
    const auto source=value_before(w,index.definition+1,ext.a.reg.value,low(ext.b.size),first);
    return same_index(w,source,value_before(w,compare,op.reg.value,low(ext.b.size),first),first);
}

// The first operand at 'at' either compares a memory value or saves the
// register that will be compared. The subscript must use those same bytes.
bool same_memory_index(Window w,int at,const Bits &index,unsigned count,bool *possible_alias=nullptr) {
    const auto &access=w[at];
    const auto &slot=access.a;
    if (slot.type!=ZYDIS_OPERAND_TYPE_MEMORY || index.definition<0 || access.address_width!=64 ||
        slot.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !slot.size || slot.size>64 ||
        (slot.mem.segment!=ZYDIS_REGISTER_DS && slot.mem.segment!=ZYDIS_REGISTER_SS)) return false;
    const auto &read=w[index.definition];
    if (!reg(read.a) || high_byte(read.a.reg.value) || slot.size!=read.b.size) return false;
    if (read.m==ZYDIS_MNEMONIC_MOVSX || read.m==ZYDIS_MNEMONIC_MOVSXD) {
        // A signed load agrees with the unsigned guard only below the
        // sign bit. Partial writes must not leave high index bits live.
        if (count>(UINT64_C(1)<<(slot.size-1)) || (index.mask & ~low(read.a.size)) ||
            (index.mask & low(slot.size))!=low(slot.size)) return false;
    } else if ((read.m!=ZYDIS_MNEMONIC_MOV && read.m!=ZYDIS_MNEMONIC_MOVZX) ||
               index.mask!=low(slot.size)) return false;
    const auto &a=slot.mem;
    if ((a.base!=ZYDIS_REGISTER_NONE && a.base!=ZYDIS_REGISTER_RIP &&
         ZydisRegisterGetClass(a.base)!=ZYDIS_REGCLASS_GPR64) ||
        (a.index!=ZYDIS_REGISTER_NONE && ZydisRegisterGetClass(a.index)!=ZYDIS_REGCLASS_GPR64)) return false;
    // A SIB may have an index and no base. For IP-relative references
    // equal displacements refer to different bytes at different sites.
    const auto matches=[&](const Instruction &ins,const ZydisDecodedOperand &v) {
        return ins.address_width==64 && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
               v.mem.type==ZYDIS_MEMOP_TYPE_MEM && a.segment==v.mem.segment &&
               a.base==v.mem.base && a.index==v.mem.index && a.scale==v.mem.scale;
    };
    const auto offset=[&](const Instruction &ins,const ZydisDecodedOperand &v) {
        auto n=static_cast<std::uint64_t>(v.mem.disp.value);
        if (a.base==ZYDIS_REGISTER_RIP) n+=std::uint64_t(ins.ip)+ins.length;
        return n;
    };
    const auto checked=offset(access,slot);
    if (!matches(read,read.b) || checked!=offset(read,read.b)) return false;
    // Skip the defining store. A load like MOV eax,[rax+disp] may reuse
    // the address register at the last read, but must be included in the
    // clobber check when a memory CMP still needs the original address.
    const auto begin=index.definition<at ? index.definition : at+1;
    for (auto i=begin; i<std::max(at,index.definition); ++i) {
        if (w[i].m==ZYDIS_MNEMONIC_PUSH) return false;
        const auto &v=w[i].a;
        if (!(v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // Compare byte intervals modulo 2^64. Only scalar stores
            // through the same, unmodified address terms can be excluded.
            if (w[i].m!=ZYDIS_MNEMONIC_MOV || !v.size || v.size>64 || v.size%8) return false;
            if (!matches(w[i],v)) {
                // Only an independent decode-root search may cross an
                // ambiguous store. A range proof still requires no alias.
                if (!possible_alias) return false;
                const auto indirect=[](const auto &op,unsigned width) {
                    return width==64 && op.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        op.mem.type==ZYDIS_MEMOP_TYPE_MEM && op.mem.segment==ZYDIS_REGISTER_DS &&
                        op.mem.index==ZYDIS_REGISTER_NONE &&
                        ZydisRegisterGetClass(op.mem.base)==ZYDIS_REGCLASS_GPR64 &&
                        op.mem.base!=ZYDIS_REGISTER_RSP && op.mem.base!=ZYDIS_REGISTER_RBP;
                };
                const bool object_write=frame_slot(slot,access.address_width) && indirect(v,w[i].address_width);
                // Optimizers also schedule stack initialization between
                // the check and a second load of an object field. RBP
                // can be a saved object pointer, not a frame pointer.
                const bool stack_write=frame_slot(v,w[i].address_width) && v.mem.base==ZYDIS_REGISTER_RSP &&
                    (indirect(slot,access.address_width) || (frame_slot(slot,access.address_width) &&
                     slot.mem.base==ZYDIS_REGISTER_RBP));
                if (!object_write && !stack_write) return false;
                *possible_alias=true;
                continue;
            }
            const auto pos=offset(w[i],v);
            if (pos-checked<slot.size/8u || checked-pos<v.size/8u) return false;
        } else if (reg(v) && ((a.base!=ZYDIS_REGISTER_NONE && parent(v.reg.value)==a.base) ||
                              (a.index!=ZYDIS_REGISTER_NONE && parent(v.reg.value)==a.index))) return false;
    }
    return true;
}

// Clang can spill a selector before a destructive unsigned comparison.
// Require a save of the exact register version consumed by the guard and
// a reload on the in-range edge. A branch past the save skips this proof.
bool checked_spill(Window w,int compare,int guard,const Bits &index,unsigned count,std::uint32_t &first) {
    const auto &op=w[compare].a;
    if (index.definition<=guard || (!reg(op,32) && !reg(op,64))) return false;
    const auto &read=w[index.definition];
    if (!frame_slot(read.b,read.address_width) || read.b.size!=op.size) return false;
    const auto previous=writer(w,compare,parent(op.reg.value));
    for (int i=compare-1;i>previous;--i) {
        const auto &save=w[i];
        if (save.m!=ZYDIS_MNEMONIC_MOV || !same_frame_slot(read.b,save.a,save.address_width)) continue;
        if (!reg(save.b,op.size) || save.b.reg.value!=op.reg.value || !same_memory_index(w,i,index,count))
            return false;
        first=std::min(first,save.ip);
        return true;
    }
    return false;
}

std::string checked_memory_index(Window w,int compare,const Bits &index,unsigned count,std::uint32_t &first) {
    if (!same_memory_index(w,compare,index,count)) return {};
    first=std::min(first,w[index.definition].ip);
    const auto &slot=w[compare].a;
    const auto &a=slot.mem;
    auto text="mem"+std::to_string(slot.size)+"[";
    if (a.base!=ZYDIS_REGISTER_NONE) text+=ZydisRegisterGetString(a.base);
    if (a.index!=ZYDIS_REGISTER_NONE) {
        if (a.base!=ZYDIS_REGISTER_NONE) text+="+";
        text+=ZydisRegisterGetString(a.index);
        if (a.scale!=1) text+="*"+std::to_string(a.scale);
    }
    if (text.back()!='[' && a.disp.value>0) text+="+";
    if (text.back()=='[' || a.disp.value) text+=std::to_string(a.disp.value);
    return text+"]";
}
// GCC can hoist the table address into a callee-saved register before the
// dispatch loop. Establish one entry path; alternate entrances stay partial.
std::optional<Instruction> entry_base(const Image &image, std::uint32_t start, std::uint32_t load,
                                      ZydisRegister base,std::uint32_t required_start=0,
        std::bitset<switch_entry_window> *entries=nullptr) {
    const auto fn=image.function_range(load);
    if (!fn || fn->first!=start) return {};
    std::optional<Instruction> definition;
    NoReturnCalls exits(image);
    for (auto ip=start; ip<load;) {
        if (ip==required_start) required_start=0;
        if (entries && ip-start<entries->size()) entries->reset(ip-start);
        const auto bytes=image.at(ip,true);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(bytes.first(std::min<std::size_t>(bytes.size(),load-ip)),ins,ops)) return {};
        const auto after=ip+ins.length;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL) {
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            const auto target=ins.raw.imm[0].is_relative && dest>=0 && dest<image.pe.image_size ?
                std::optional{static_cast<std::uint32_t>(dest)} : std::nullopt;
            if (exits.stops(ip,target)) return {};
            if (image.go_code(ip) || !nonvolatile_gpr(base,image.sysv_abi())) definition.reset();
        } else if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET ||
                   cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
                   ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)) return {};
        for (unsigned i=0;i<ins.operand_count;++i)
            if (ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER && parent(ops[i].reg.value)==base &&
                (ops[i].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) definition.reset();
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && reg(ops[0],64) && ops[0].reg.value==base) {
            const Instruction v{ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
            if (table_address(v)) definition=v;
        }
        ip=after;
    }
    return required_start ? std::nullopt : definition;
}

// A worklist pops from the back. Keeping the last case that names each
// destination preserves the old traversal order, even under a work budget.
void group_aliases(SwitchTable &table,std::span<const std::uint32_t> starts,bool address_order=false) {
    const auto count=static_cast<std::uint32_t>(table.targets.size());
    if (address_order) {
        if (starts.size()==count && std::ranges::equal(starts,table.targets)) return;
    } else if (count<32 || starts.size()>count/4) return;
    if (starts.size()==1) {
        table.aliases.push_back({starts[0],count,count-1});
        return;
    }
    table.aliases.reserve(starts.size());
    for (auto ip:starts) table.aliases.push_back({ip,0,0});
    std::array<std::uint32_t,64> recent{};
    for (std::uint32_t i=0;i<count;++i) {
        const auto ip=table.targets[i];
        auto &slot=recent[(ip^(ip>>7))%recent.size()];
        if (starts[slot]!=ip)
            slot=static_cast<std::uint32_t>(std::lower_bound(starts.begin(),starts.end(),ip)-starts.begin());
        auto &dest=table.aliases[slot];
        ++dest.count;
        dest.last_case=i;
    }
    if (!address_order)
        std::sort(table.aliases.begin(),table.aliases.end(),[](const auto &a,const auto &b){return a.last_case<b.last_case;});
}

// read_switch tries a short suffix, a longer proof and sometimes an
// independent suffix. Their local evidence may differ, but an identical
// whole-function query sees the same immutable tables until we return.
struct BoundQuery {
    std::uint32_t load,jump;
    unsigned index,base;
    bool probe;
    unsigned field_limit;
    int checked;
    std::vector<std::uint32_t> rows;
    std::optional<SwitchBound> result;
};

// Confirm an instruction or an outgoing edge using only direct control
// flow. Case labels can be additional roots, but never follow a CALL.
template<bool Interior=false,class Mark>
bool direct_path(const Image &image,FunctionRegions::Span from,FunctionRegions::Span to,
                 std::span<const std::uint32_t> extra,unsigned left,Mark mark) {
    std::array<std::uint32_t,128> pending;
    unsigned count=0;
    for (std::size_t i=0;i<extra.size()+!Interior && left;++i) {
        const auto root=i<extra.size() ? extra[i] : from.first;
        if (Interior && root>=to.first && root<to.second) return true;
        pending[count++]=root;
        while (count && left) {
            auto ip=pending[--count];
            while (ip>=from.first && ip<from.second && left) {
                if (!mark(ip)) break;
                if (!Interior && ip>=to.first && ip<to.second) return true;
                --left;
                const auto bytes=image.at(ip,true);
                ZydisDecodedInstruction ins;
                if (!intel_decoder().read(bytes.first(std::min<std::size_t>(bytes.size(),from.second-ip)),ins,nullptr)) {
                    if (Interior) return true;
                    break;
                }
                if (terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT) break;
                ip+=ins.length;
                const auto kind=ins.meta.category;
                if (Interior && kind==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative) {
                    const auto dest=std::int64_t(ip)+ins.raw.imm[0].value.s;
                    if (dest>=to.first && dest<to.second) return true;
                }
                if (kind!=ZYDIS_CATEGORY_UNCOND_BR && kind!=ZYDIS_CATEGORY_COND_BR) continue;
                if (!ins.raw.imm[0].is_relative) break;
                const auto dest=std::int64_t(ip)+ins.raw.imm[0].value.s;
                if (dest>=to.first && dest<to.second) return true;
                if (dest>=from.first && dest<from.second) {
                    if (count<pending.size()) pending[count++]=static_cast<std::uint32_t>(dest);
                    else if (Interior) return true;
                }
                if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
            }
        }
    }
    return Interior && !left;
}

// A literal on the initial path may be just the first loop state.
// Follow the entry, default and all candidate cases before delegating
// to the exact-value resolver. Direct arrivals inside the suffix, an
// incomplete scan or a case entering the suffix retain the table.
bool bypasses_index(const Image &image,FunctionRegions::Span range,const SwitchTable &table,
                    std::uint32_t first,std::uint32_t load) {
    if (table.targets.size()>256 || first>=load || !table.other_local.empty()) return true;
    std::array<std::uint32_t,258> entries;
    auto end=std::copy(table.targets.begin(),table.targets.end(),entries.begin());
    // Without a local guard the prefix may itself be a forward
    // join of constants. Transfer analysis will check every input.
    if (table.otherwise) {
        *end++=*table.otherwise;
        *end++=range.first;
    }
    std::array<std::uint32_t,256> visited;
    visited.fill(UINT32_MAX);
    return direct_path<true>(image,range,{first+1,load+1},std::span(entries.begin(),end),2048,[&](auto ip) {
        auto &seen=visited[(ip^(ip>>8))%visited.size()];
        if (seen==ip) return false;
        seen=ip;
        return true;
    });
}

// GCC may put all cold cases in a separate unwind range. Look for an
// independent direct branch between the two ranges.
bool connects(const Image &image,FunctionRegions::Span from,FunctionRegions::Span to,
              std::optional<std::uint32_t> other) {
    std::array<std::uint32_t,256> visited;
    visited.fill(UINT32_MAX);
    std::span<const std::uint32_t> extra;
    if (other && *other>from.first && *other<from.second) extra={&*other,1};
    return direct_path(image,from,to,extra,1024,[&](auto ip) {
        auto &seen=visited[(ip^(ip>>8))%visited.size()];
        if (seen==ip) return false;
        seen=ip;
        return true;
    });
}

// Keep a split case as an outgoing edge. Matching unwind layouts alone
// do not join functions. Require a link from the switch or a direct path,
// then verify every interior label against the cold row's boundaries.
bool cold_cases(const Image &image,FunctionRegions::Span home,const Image::RuntimePiece &row,
                std::uint32_t load,std::uint32_t fallback,std::span<const std::uint32_t> starts) {
    const FunctionRegions::Span span{row.begin,row.end};
    if (row.end<=row.begin || row.end-row.begin>65536 || !image.matches_cold_frame(load,row) ||
        !image.readonly_section(row.begin,row.end-row.begin,true) ||
        !image.contiguous_code(row.begin,row.end-row.begin)) return false;
    auto first=std::lower_bound(starts.begin(),starts.end(),row.begin);
    const auto last=std::lower_bound(first,starts.end(),row.end);
    const bool direct=fallback>=row.begin && fallback<row.end;
    if (first==last) return false;
    const bool anchored=*first==row.begin && last-first>1;
    if (!direct && !anchored && !connects(image,home,span,fallback)) return false;
    auto code=image.at(row.begin,true);
    if (code.size()<row.end-row.begin) return false;
    code=code.first(row.end-row.begin);
    for (auto ip=row.begin;!code.empty();) {
        ZydisDecodedInstruction ins;
        if (!intel_decoder().read(code,ins,nullptr)) return false;
        if (first!=last && *first==ip) ++first;
        const auto after=ip+ins.length;
        if ((first!=last && *first<after) || (direct && fallback>ip && fallback<after)) return false;
        code=code.subspan(ins.length);
        ip=after;
    }
    return first==last;
}

// Physical evidence can bound storage, never prove a selector domain.
// Accumulate a single compact instruction stream. Edges into immediates
// stay out of the CFG, including on backward branches and table aliases.
struct TableStream {
    FlowListing code;
    bool aligned(std::uint32_t ip) const {
        return std::ranges::binary_search(code.ops,ip,{},&FlowInstruction::ip);
    }
    const FlowInstruction &append(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
        auto &row=code.ops.emplace_back(decoded_flow(image,ip,ins));
        // A possible resume is not evidence for a neighboring table.
        if (row.interrupt) row.flow=Flow::Stop;
        return row;
    }
};

struct PointerBoundary {
    TableStream stream;
    std::uint32_t uses=0,nearest=0;
    bool scan(const Image &image,FunctionRegions::Span range,std::uint32_t address,unsigned distance) {
        const auto [start,end]=range;
        if (end<=start || end-start>32768 || !image.readonly_section(start,end-start,true) ||
            !image.contiguous_code(start,end-start)) return false;
        auto bytes=image.at(start,true);
        if (bytes.size()<end-start) return false;
        bytes=bytes.first(end-start);
        stream.code.ops.clear();
        stream.code.ops.reserve((end-start)/4+1);
        uses=0;
        nearest=distance;
        for (auto ip=start;ip<end;) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(bytes.subspan(ip-start),ins,ops)) return false;
            const auto &row=stream.append(image,ip,ins);
            if (row.flow==Flow::IndirectJump && ins.mnemonic==ZYDIS_MNEMONIC_JMP &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && pointer_load(ins.address_width,ops[0]) &&
                ops[0].mem.base==ZYDIS_REGISTER_NONE) {
                const auto slot=image.from_va(static_cast<std::uint64_t>(ops[0].mem.disp.value));
                if (slot && *slot>address && *slot-address<nearest) {
                    nearest=*slot-address;
                    uses=ip;
                }
            }
            ip+=ins.length;
        }
        return true;
    }
    bool label(std::uint32_t ip) const {
        return ip>stream.code.ops.front().ip && stream.aligned(ip);
    }
    // The consuming JMP ends its block. Each case can be an interior
    // instruction of a reaching block. Never follow a CALL into its target.
    bool reached(std::span<const std::uint32_t> cases={},
                 const std::map<std::uint32_t,SwitchTable> *known=nullptr,
                 std::uint32_t jump=0,std::uint32_t address=0) const {
        if (!uses) return false;
        const FunctionCFG cfg(stream.code);
        const auto live=cfg.reaching(cfg.block_at(uses));
        if (live.empty()) return false;
        if (live.front()) return true;
        const auto feeds=[&](std::uint32_t ip) {
            const auto block=cfg.block_at(ip);
            return block!=FunctionCFG::absent && live[block];
        };
        if (std::ranges::any_of(cases,feeds)) return true;
        if (!known) return false;
        unsigned left=1024;
        for (const auto &[ip,t]:*known) {
            // A third table can supply the root. Conditional dependencies
            // may only proceed in increasing storage address order.
            if (ip==jump || ip==uses || (t.possible() && (!t.prefix || t.pointer_base>=address))) continue;
            if (t.targets.size()>left) break;
            left-=static_cast<unsigned>(t.targets.size());
            if (std::ranges::any_of(t.targets,feeds)) return true;
        }
        return false;
    }
};

unsigned adjacent_slots(const Image &image,std::uint32_t jump,FunctionRegions::Span range,std::uint32_t address,
                        std::array<std::uint32_t,256> &labels,
                        const std::map<std::uint32_t,SwitchTable> *known) {
    if (address%8 || image.function_range(jump)!=range) return 0;
    xref::FilePointers pointers(image);
    std::optional<std::uint32_t> foreign;
    unsigned count=0;
    for (;count<labels.size();++count) {
        if (std::uint64_t(address)+8*(count+1)>image.pe.image_size) break;
        const auto p=pointers.get(address+count*8);
        if (!p) break;
        if (*p<=range.first || *p>=range.second) { foreign=p; break; }
        labels[count]=*p;
    }
    // A whole local byte table can be shared at different offsets.
    if (count<2 || count==labels.size()) return 0;
    PointerBoundary owner;
    if (!owner.scan(image,range,address,count*8+1) || (jump!=range.first && !owner.label(jump)) ||
        (!owner.uses && !foreign)) return 0;
    if (!owner.uses) owner.nearest=count*8;
    if (owner.nearest%8) return 0;
    const auto n=owner.nearest/8;
    if (n<2) return 0;
    for (unsigned i=0;i<n;++i)
        if (labels[i]==jump || !owner.label(labels[i])) return 0;
    if (owner.uses) {
        if (n+1<count) {
            if (!owner.label(labels[n]) || !owner.label(labels[n+1])) return 0;
        } else {
            // A separate cold default can occupy the first slot of the
            // next table. Its direct jump must also have a local case.
            if (!foreign || n!=count || std::uint64_t(address)+8*(n+2)>image.pe.image_size) return 0;
            const auto second=pointers.get(address+8*(n+1));
            if (!second || !owner.label(*second)) return 0;
        }
        if (!owner.reached(std::span(labels).first(n),known,jump,address)) return 0;
    } else {
        if (!foreign || std::uint64_t(address)+8*(n+2)>image.pe.image_size) return 0;
        const auto next=image.function_range(*foreign);
        if (!next || (next->first<range.second && range.first<next->second)) return 0;
        const auto second=pointers.get(address+8*(n+1));
        if (!second || !owner.scan(image,*next,address,n*8+1) || owner.nearest!=n*8 ||
            !owner.label(*foreign) || !owner.label(*second) || !owner.reached()) return 0;
    }
    return n;
}

// A byte may be a program-defined enum with no explicit range check.
// Keep only the immutable slots between two independently checked tables
// in this function. Their storage bounds cannot prove a selector bound.
unsigned pointer_prefix(const Image &image, std::uint32_t address,
                        const std::map<std::uint32_t,SwitchTable> &known) {
    if (known.size()<2 || known.size()>1024) return 0;
    bool previous=false;
    std::uint32_t distance=256*8;
    for (const auto &[ip,t]:known) {
        if (!t.pointer_slots || t.possible()) continue;
        const auto end=std::uint64_t(t.pointer_base)+std::uint64_t(t.pointer_slots)*8;
        if (t.pointer_base>address) distance=std::min(distance,t.pointer_base-address);
        else if (end>address) return 0;
        else previous|=end==address;
    }
    if (!previous || distance==256*8 || distance<16 || distance%8) return 0;
    // A complete threaded interpreter takes precedence even when several
    // instructions use overlapping slices of its table.
    if (xref::FilePointers(image).byte_table(address)) return 0;
    return distance/8;
}

// Reject a locally manufactured index even when the general constant
// evaluator stopped at an unmodelled operation (e.g. INC after XOR).
bool variable_selector(const Image &image,std::span<const std::uint32_t> ips,const ZydisDecodedOperand &src) {
    auto field=[](const auto &op) {
        return op.type==ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
            ZydisRegisterGetClass(op.mem.base)==ZYDIS_REGCLASS_GPR64 &&
            op.mem.index==ZYDIS_REGISTER_NONE && (op.mem.segment==ZYDIS_REGISTER_DS || op.mem.segment==ZYDIS_REGISTER_SS);
    };
    if (!reg(src)) return field(src);
    if (high_byte(src.reg.value)) return false;
    auto input=parent(src.reg.value);
    for (auto i=ips.size()-1;i;--i) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ips[i-1],true),ins,ops) || ins.length!=ips[i]-ips[i-1]) return false;
        // An earlier definition of EAX cannot characterize a returned
        // selector. As for a field load, its domain stays unproved.
        if (ins.meta.category==ZYDIS_CATEGORY_CALL && !nonvolatile_gpr(input,image.sysv_abi()))
            return input==ZYDIS_REGISTER_RAX && src.size==32 && ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.raw.imm[0].is_relative;
        for (unsigned k=0;k<ins.operand_count;++k) {
            const auto &op=ops[k];
            if (!reg(op) || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || parent(op.reg.value)!=input) continue;
            if (k || high_byte(op.reg.value) || op.size<src.size) return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && reg(ops[1]) && op.size>=32) {
                input=parent(ops[1].reg.value);
                if (input==ZYDIS_REGISTER_RSP) return false;
                break;
            }
            return (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_MOVZX) && field(ops[1]);
        }
    }
    return true;
}

// Several adjacent signed-offset tables can have targets in the very
// same function. A displacement read with the wrong base can even point
// to a valid instruction. Look for another complete LEA / load / sum /
// transfer using that later base. Only trim conditional candidates,
// never shorten a proved guard or manufacture a new edge.
struct RelativeRun {
    unsigned size;
    std::uint32_t repeat_end=0;
};
// Preserve the instruction boundaries already decoded to separate
// neighboring tables. Only an independently bounded distant case can
// require more than the short relative scan.
struct RelativeBoundaries : TableStream {
    static constexpr unsigned reach=8192;
    std::uint32_t first,next;
    bool boundary=true;
    explicit RelativeBoundaries(std::uint32_t at) : first(at),next(at) {}
    void observe(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
        const auto &op=append(image,ip,ins);
        if (ip<first) return;
        if (boundary) code.labels.push_back(ip);
        next=ip+op.length;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_NOP)
            boundary=op.flow==Flow::Conditional || op.flow==Flow::Jump || op.flow==Flow::IndirectJump ||
                op.flow==Flow::Call || ins.meta.category==ZYDIS_CATEGORY_RET || ins.mnemonic==ZYDIS_MNEMONIC_INT3;
    }
    bool through(const Image &image,std::uint32_t end,std::uint32_t last) {
        if (last>=end || last<first || !image.contiguous_code(first,last-first+1) ||
            !image.readonly_section(first,last-first+1,true)) return false;
        if (next>last) return true;
        const auto bytes=image.at(first,true);
        if (bytes.size()<=last-first) return false;
        while (next<=last) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(bytes.subspan(next-first),ins,nullptr) || ins.length>end-next) return false;
            observe(image,next,ins);
        }
        return true;
    }
};
RelativeRun relative_run(const Image &image,std::uint32_t start,std::uint32_t end,
                         std::uint32_t table,unsigned count,RelativeBoundaries *direct=nullptr,
                         std::uint32_t scan_end=UINT32_MAX,std::uint32_t begin=0) {
    RelativeRun run{count};
    if ((count<4 && !direct) || start>=end || start>=scan_end) return run;
    const auto bytes=image.at(start,true);
    const auto limit=std::min<std::size_t>({bytes.size(),end-start,scan_end-start,std::size_t(begin)+RelativeBoundaries::reach});
    const auto offsets=image.at(table);
    if (offsets.size()<4*count) return run;
    // A table base may be hoisted out of a loop. Keep its candidate
    // while walking the instruction stream, but require the actual
    // indexed load, matching ADD and register jump in a short suffix.
    std::array<Instruction,12> sequence;
    std::array<std::uint32_t,12> checked;
    unsigned n=0,from=0,depth=0;
    std::int64_t fallback=-1;
    ZydisRegister base=ZYDIS_REGISTER_NONE,loaded=ZYDIS_REGISTER_NONE;
    unsigned overwritten=0;
    for (unsigned offset=begin;offset<limit;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT]{};
        const auto ip=start+offset;
        if (!intel_decoder().read_data(bytes.subspan(offset,limit-offset),ins,ops)) break;
        offset+=ins.length;
        if (direct) direct->observe(image,ip,ins);
        const Instruction op{ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
        if (op.m==ZYDIS_MNEMONIC_CMP) {
            checked[0]=ip;
            depth=1;
            fallback=-1;
        } else if (depth && depth<checked.size()) {
            checked[depth++]=ip;
            if (upper_guard(op.m) && ins.raw.imm[0].is_relative)
                fallback=std::int64_t(start)+offset+ins.raw.imm[0].value.s;
        } else depth=0;
        if (table_address(op)) {
            const auto at=std::int64_t(ip)+op.length+op.b.mem.disp.value;
            if (at>=table && at-table<4*run.size && !(at&3)) {
                base=op.a.reg.value;
                n=0;
                from=static_cast<unsigned>(at-table)/4;
                continue;
            }
        }
        if (base==ZYDIS_REGISTER_NONE && !n) continue;
        // The table base is needed until the sum consumes it. The sum
        // may overwrite the base itself, and independent argument setup
        // after the sum need not preserve that old value until the JMP.
        if (base!=ZYDIS_REGISTER_NONE) {
            for (unsigned i=0;i<ins.operand_count;++i)
                if (reg(ops[i]) && parent(ops[i].reg.value)==base &&
                    (ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                    overwritten=n;
                    base=ZYDIS_REGISTER_NONE;
                    break;
                }
            if (ins.meta.category==ZYDIS_CATEGORY_CALL && !nonvolatile_gpr(base,image.sysv_abi())) {
                base=ZYDIS_REGISTER_NONE;
                n=0;
                continue;
            }
        }
        if (base!=ZYDIS_REGISTER_NONE && op.m==ZYDIS_MNEMONIC_MOVSXD && indexed_load(op) &&
            op.b.mem.base==base && !op.b.mem.disp.value) {
            loaded=base;
            overwritten=static_cast<unsigned>(sequence.size());
            n=0;
            sequence[n++]=op;
            continue;
        }
        if (!n) continue;
        if (op.m==ZYDIS_MNEMONIC_JMP && reg(op.a,64) && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            sequence[n]=op;
            const Window suffix{sequence.data(),n+1u};
            if (auto use=dispatch(suffix,n);use && use->load==0 && !use->pointers &&
                !use->displacement && use->origin==loaded && unsigned(use->sum)<=overwritten) {
                // A second use of overlapping storage is not enough.
                // Require a target at the following instruction, or
                // slot zero equal to this dispatch's checked default.
                // Both independently corroborate the later base.
                const auto next=std::int64_t(table)+4*from;
                const auto rows=std::min<std::size_t>(256,offsets.size()/4-from);
                for (unsigned i=0;i<rows;++i) {
                    const auto dest=next+table_delta(offsets.data()+4*(from+i),4,true);
                    if (dest<start || dest>=end) break;
                    if (dest!=start+offset && !(from && !i && depth && dest==fallback)) continue;
                    if (!from) run.repeat_end=start+offset;
                    else if (image.readonly_section(table,(from+i+1)*4) &&
                             image.loader_unchanged(table,(from+i+1)*4)) run.size=from;
                    break;
                }
                // A compiler can put the default block immediately
                // after the indirect jump. No slot then goes there.
                // Verify the adjacent load and guard together, locally.
                if (from && from<run.size && depth && fallback==start+offset) {
                    const auto local=read_switch(image,std::span(checked).first(depth),start,end,SwitchView::Local);
                    if (local && !local->possible() && !local->prefix && local->otherwise==start+offset &&
                        !local->remap_load && local->table_load==sequence.front().ip &&
                        image.readonly_section(table,from*4) && image.loader_unchanged(table,from*4))
                        run.size=from;
                }
            }
            base=ZYDIS_REGISTER_NONE;
            n=0;
        } else if (n+1<sequence.size() && !range_branch(op.m) &&
                   (modeled(op.m) || scheduled_write(ins,ops))) sequence[n++]=op;
        else n=0;
    }
    return run;
}

// A second base can be selected by CMOV, so none of its targets need
// follow its JMP. Only fence a conditional run. Never reinterpret or
// discard slots already proved by an explicit range check.
unsigned partition_labels(const Image &image,std::uint32_t after,std::uint32_t end,
                          std::uint32_t table,unsigned count,unsigned second=0,std::span<const FlowInstruction> known={}) {
    if (count<4 || count>256 || !after) return count;
    const auto owner=image.function_range(after-1);
    if (!owner || owner->second!=end || end-owner->first>65536) return count;
    const auto [start,stop]=*owner;
    const auto code=image.at(start,true);
    const auto offsets=image.at(table);
    const auto size=stop-start;
    if (offsets.size()<4*count || code.size()<size || !image.contiguous_code(start,size) ||
        !image.readonly_section(table,4*count) || !image.loader_unchanged(table,4*count)) return count;

    // An interior byte can often decode on its own. Require boundaries
    // in the stream that actually contains the dispatch instruction.
    std::bitset<65536> heads;
    for (unsigned at=0;at<size;) {
        while (!known.empty() && known.front().ip<start+at) known=known.subspan(1);
        heads.set(at);
        if (!known.empty() && known.front().ip==start+at) {
            at+=known.front().length;
            known=known.subspan(1);
        } else {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(code.subspan(at,size-at),ins,nullptr) || !ins.length) return count;
            at+=ins.length;
        }
    }
    if (after<end && !heads.test(after-start)) return count;
    auto at=[&](unsigned i) {return std::int64_t(table)+table_delta(offsets.data()+4*i,4,true);};
    auto aligned=[&](std::int64_t target) {
        return target>=start && target<end && heads.test(static_cast<unsigned>(target-start));
    };
    unsigned cut=0;
    while (cut<count && aligned(at(cut))) ++cut;
    if (cut==count) return count;
    if (second) {
        if (second>cut) return count;
        cut=second;
    }
    if (cut<2 || count-cut<2) return count;
    unsigned changed=0;
    bool distinct=false;
    for (auto i=cut;i<count;++i) {
        const auto dest=at(i);
        if (!aligned(dest+4*cut)) return count;
        distinct|=dest!=at(cut);
        changed+=!aligned(dest);
    }
    // Without an independent address calculation, insist on multiple
    // conflicting destinations and a strict majority of invalid rows.
    return distinct && (second ? changed!=0 : changed>=2 && 2*changed>count-cut) ? cut : count;
}

// Two dispatches can use the same hoisted base for both sums while
// addressing disjoint slices via [base + idx*4 + offset]. The bytes
// are only a filter. Require an independently reached load, a complete
// transfer using the same origin, and a checked extent to the end of
// this run. Never change a proved switch or promote the preview.
unsigned displaced_tail(const Image &image,std::uint32_t start,std::uint32_t end,
                        std::span<const std::uint8_t> bytes,std::uint32_t table,unsigned count) {
    if (bytes.size()<10 || count<4) return count;
    const auto *p=bytes.data()+1,*stop=bytes.data()+bytes.size()-5;
    unsigned checks=0;
    while (p<stop) {
        const auto *op=static_cast<const std::uint8_t *>(std::memchr(p,0x63,stop-p));
        if (!op) break;
        p=op+1;
        if ((op[-1]&0xf8)!=0x48 || (op[1]&7)!=4 || (op[2]>>6)!=2 ||
            ((op[1]&0xc0)!=0x40 && (op[1]&0xc0)!=0x80)) continue;
        const auto load=start+static_cast<std::uint32_t>(op-1-bytes.data());
        std::array<Instruction,12> sequence;
        auto at=load;
        for (unsigned i=0;i<sequence.size() && at<end;++i) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT]{};
            if (!intel_decoder().read_data(bytes.subspan(at-start),ins,args)) break;
            auto &x=sequence[i];
            x={at,ins.mnemonic,ins.length,ins.address_width,args[0],args[1]};
            const auto &read=sequence.front();
            if (!i) {
                if (!indexed_load(x) || x.m!=ZYDIS_MNEMONIC_MOVSXD || x.b.size!=32 ||
                    x.b.mem.disp.value<8 || (x.b.mem.disp.value&3) ||
                    x.b.mem.disp.value>4*(count-2)) break;
            } else if (x.m==ZYDIS_MNEMONIC_JMP && reg(x.a,64) && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
                const auto form=dispatch({sequence.data(),i+1},i);
                if (!form || form->load || form->address>=0 || form->pointers ||
                    form->displacement || form->origin!=read.b.mem.base) break;
                if (++checks>4) return count;
                const auto bound=switch_bound(image,start,end,load,at,ZydisRegisterGetId(read.b.mem.index),
                                              ZydisRegisterGetId(read.b.mem.base),{});
                const auto prior=static_cast<unsigned>(read.b.mem.disp.value/4);
                if (bound && bound->base==table && bound->maximum==count-prior-1 &&
                    image.readonly_section(table,4*count) && image.loader_unchanged(table,4*count))
                    count=prior;
                break;
            } else if (range_branch(x.m) || (!modeled(x.m) && !scheduled_write(ins,args))) break;
            at+=ins.length;
        }
    }
    return count;
}

// The next physical table can be used *before* this jump, or many
// blocks later. A byte match is only a negative filter. Verify the LEA
// boundary in one instruction stream, then require the complete second
// dispatch using the normal decoder. Carry a few prior instructions for
// a checked default immediately preceding the table load.
unsigned local_preview_slots(const Image &image,std::uint32_t after,std::uint32_t end,
                             std::uint32_t table,unsigned count) {
    if (count<4 || count>256 || !after) return count;
    const auto owner=image.function_range(after-1);
    if (!owner || owner->second!=end || end-owner->first>65536)
        return relative_run(image,after,end,table,count).size;
    const auto start=owner->first;
    const auto bytes=image.at(start,true);
    const auto length=end-start;
    if (length<7 || bytes.size()<length || !image.contiguous_code(start,length))
        return relative_run(image,after,end,table,count).size;

    count=displaced_tail(image,start,end,bytes.first(length),table,count);
    const auto *p=bytes.data()+1;
    const auto *stop=bytes.data()+length-5;
    std::array<std::uint32_t,12> history;
    unsigned decoded=0,cursor=0,attempts=0;
    while (p<stop && count>=4) {
        const auto *lea=static_cast<const std::uint8_t *>(std::memchr(p,0x8d,stop-p));
        if (!lea) break;
        p=lea+1;
        if ((lea[-1]&0xf8)!=0x48 || (lea[1]&0xc7)!=5) continue;
        const auto at=static_cast<unsigned>(lea-bytes.data()-1);
        const auto address=std::int64_t(start)+at+7+table_delta(lea+2,4,true);
        if (address<=table || address-table>=4*count || (address&3)) continue;
        if (++attempts>16) break;
        if (at>=after-start && cursor<after-start) {
            cursor=after-start;
            decoded=0;
        }
        while (cursor<at) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(bytes.subspan(cursor,length-cursor),ins,nullptr) || !ins.length)
                return std::min(count,relative_run(image,after,end,table,count).size);
            history[decoded++%history.size()]=cursor;
            cursor+=ins.length;
        }
        if (cursor!=at) continue;
        const auto first=decoded<history.size() ? (decoded ? history[0] : cursor) : history[decoded%history.size()];
        count=relative_run(image,start,end,table,count,nullptr,end,first).size;
        const auto second=static_cast<unsigned>(address-table)/4;
        if (second<count) count=partition_labels(image,after,end,table,count,second);
    }
    return count;
}

// A tail word from another function's table can still point inside this
// function when decoded using the old base. For a new base at row i the
// real target would be exactly 4*i bytes higher. Probe only owners in this
// small collision window and require a second, fully matched dispatch.
// This is a limit on a speculative prefix, never on a proved selector.
unsigned separate_function_table(const Image &image,std::uint32_t end,std::uint32_t table,unsigned count) {
    if (count<4 || count>256 || end>=image.pe.image_size) return count;
    const auto offsets=image.at(table);
    if (offsets.size()<4*count) return count;
    std::uint32_t first=0,last=0;
    unsigned budget=4;
    for (unsigned i=1;i<count && budget;++i) {
        const auto shifted=std::int64_t(table)+4*i+table_delta(offsets.data()+4*i,4,true);
        if (shifted<end || shifted-end>=4*i || shifted>=image.pe.image_size ||
            (shifted>=first && shifted<last)) continue;
        const auto next=image.runtime_piece(static_cast<std::uint32_t>(shifted));
        if (!next || next->begin<end || next->entry!=next->begin) continue;
        first=next->begin;
        last=next->end;
        --budget;
        const auto stop=first+std::min<std::uint32_t>(last-first,4*count+64);
        count=relative_run(image,first,last,table,count,nullptr,stop).size;
    }
    return count;
}

// A spilled branch target can be consumed directly by JMP [rsp+k].
// Allow disjoint stack saves between the store and the load. Do not
// feed a synthesized register jump into the ordinary edge resolver.
bool spilled_jump(Window w,ZydisDecodedOperand &source) {
    const auto &jump=w.back();
    if (!frame_slot(jump.a,jump.address_width) || jump.a.size!=64) return false;
    unsigned changed=0;
    for (auto i=w.size()-1;i;--i) {
        const auto &op=w[i-1];
        if (op.m==ZYDIS_MNEMONIC_NOP) continue;
        // Register scheduling after a spill is independent of the
        // stored target. The address and the synthetic jump source
        // must still name the same versions at the end of the window.
        if ((op.m==ZYDIS_MNEMONIC_MOV || op.m==ZYDIS_MNEMONIC_LEA ||
             op.m==ZYDIS_MNEMONIC_INC || op.m==ZYDIS_MNEMONIC_DEC) &&
            reg(op.a) && (op.a.size==32 || op.a.size==64)) {
            const auto gpr=parent(op.a.reg.value);
            if (ZydisRegisterGetClass(gpr)!=ZYDIS_REGCLASS_GPR64 || gpr==jump.a.mem.base) return false;
            changed|=1u<<ZydisRegisterGetId(gpr);
            continue;
        }
        if (op.m!=ZYDIS_MNEMONIC_MOV || !frame_slot(op.a,op.address_width) ||
            op.a.mem.base!=jump.a.mem.base || !op.a.size || op.a.size>64 || op.a.size%8) return false;
        if (same_frame_slot(jump.a,op.a,op.address_width)) {
            if (!reg(op.b,64) || op.b.reg.value==jump.a.mem.base ||
                (changed&(1u<<ZydisRegisterGetId(op.b.reg.value)))) return false;
            source=op.b;
            return true;
        }
        const auto distance=op.a.mem.disp.value-jump.a.mem.disp.value;
        if (distance<8 && distance>-int(op.a.size/8)) return false;
    }
    return false;
}

// The check and a second read of a field can straddle a possible
// alias. The test suggests a physical table length only if it matches
// the actual contiguous run. It cannot establish a dispatch edge.
unsigned frame_extent(Window w,int load,ZydisRegister reg,bool memory_only=false) {
    for (int guard=load-1;guard>=0;--guard) if (range_branch(w[guard].m)) {
        if (!upper_guard(w[guard].m)) return 0;
        const auto cmp=compare_for(w,guard);
        if (cmp<0 || w[cmp].b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
        const auto last=w[cmp].b.imm.value.u;
        if (last>255) return 0;
        const auto count=static_cast<unsigned>(last)+(w[guard].m==ZYDIS_MNEMONIC_JNBE);
        // A dword test of a qword reload is evidence for the layout,
        // never proof that the upper half of the index is zero.
        if (!memory_only && w[cmp].a.type==ZYDIS_OPERAND_TYPE_REGISTER && w[cmp].a.size==32 &&
            parent(w[cmp].a.reg.value)==reg && writer(w,cmp,reg)==writer(w,load,reg))
            return count>=3 ? count : 0;
        if (w[cmp].a.type!=ZYDIS_OPERAND_TYPE_MEMORY) return 0;
        auto begin=w[load].ip;
        const auto field=value_before(w,load,reg,UINT64_MAX,begin);
        bool alias=false;
        return count>=3 && field.definition>guard &&
               same_memory_index(w,cmp,field,count,&alias) && alias ? count : 0;
    }
    return 0;
}

// A narrow tag can be checked before the compiler subtracts its
// first value modulo the tag width. Without a lower bound this gives
// only a candidate length. Require an exact physical run as well.
unsigned wrapped_extent(Window w,int load,int extend,int &source) {
    const auto &low_tag=w[extend].b;
    if (!reg(low_tag) || (low_tag.size!=8 && low_tag.size!=16) || high_byte(low_tag.reg.value)) return 0;
    const auto update=writer(w,extend,parent(low_tag.reg.value));
    if (update<0) return 0;
    const auto &op=w[update];
    if (!reg(op.a) || op.a.size<low_tag.size || high_byte(op.a.reg.value)) return 0;
    auto input=parent(op.a.reg.value);
    std::uint64_t delta;
    if (op.m==ZYDIS_MNEMONIC_LEA && op.address_width==64 && op.b.mem.index==ZYDIS_REGISTER_NONE &&
        ZydisRegisterGetClass(op.b.mem.base)==ZYDIS_REGCLASS_GPR64) {
        input=op.b.mem.base;
        delta=op.b.mem.disp.value;
    } else if ((op.m==ZYDIS_MNEMONIC_SUB || op.m==ZYDIS_MNEMONIC_ADD) &&
               op.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        delta=op.m==ZYDIS_MNEMONIC_SUB ? 0-op.b.imm.value.u : op.b.imm.value.u;
    } else return 0;
    for (int i=load-1;i>=0;--i) {
        if (!range_branch(w[i].m) && w[i].m!=ZYDIS_MNEMONIC_JZ && w[i].m!=ZYDIS_MNEMONIC_JNZ) continue;
        if (!upper_guard(w[i].m) || i>=update) return 0;
        const auto cmp=compare_for(w,i);
        if (cmp<0 || !reg(w[cmp].a,low_tag.size) || high_byte(w[cmp].a.reg.value) ||
            parent(w[cmp].a.reg.value)!=input || w[cmp].b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            writer(w,update,input)!=writer(w,cmp,input)) return 0;
        const auto mask=low(low_tag.size);
        const auto first=(-delta)&mask;
        const auto end=(w[cmp].b.imm.value.u&mask)+(w[i].m==ZYDIS_MNEMONIC_JNBE);
        if (!first || end<first+3 || end-first>255) return 0;
        source=cmp;
        return static_cast<unsigned>(end-first);
    }
    return 0;
}

// An unrelated string or vector operation can end the short proof
// window. A normalized dword is still a useful *decoding* input when
// every intervening instruction, including implicit writes, preserves it.
std::optional<Instruction> earlier_index(const Image &image,std::span<const std::uint32_t> ips,
                                          ZydisRegister index) {
    for (auto i=ips.size()-1;i;--i) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT]{};
        if (!intel_decoder().read_data(image.at(ips[i-1],true),ins,ops) || ips[i-1]+ins.length!=ips[i]) break;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL && (!nonvolatile_gpr(index,image.sysv_abi()) ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !ins.raw.imm[0].is_relative)) break;
        if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET) break;
        for (unsigned k=0;k<ins.operand_count;++k) {
            const auto &a=ops[k];
            if (!reg(a) || parent(a.reg.value)!=index || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (k || !reg(a,32) || ins.mnemonic!=ZYDIS_MNEMONIC_DEC ||
                !variable_selector(image,ips.first(i),a)) return {};
            return Instruction{ips[i-1],ins.mnemonic,ins.length,ins.address_width,a,{}};
        }
    }
    return {};
}

// Keep unproved storage out of selector proofs. Both table formats
// borrow the same suffix and use the same physical instruction stream.
struct ConditionalSlots {
    const Image &image;
    Window w;
    std::span<const std::uint32_t> ips;
    FunctionRegions::Span range;
    SwitchView view;
    const std::map<std::uint32_t,SwitchTable> *known;
    std::optional<SwitchTable> relative() const;
    std::optional<SwitchTable> pointers() const;
};

// Same-function displacements only supply independent decoding roots.
std::optional<SwitchTable> ConditionalSlots::relative() const {
    if ((!known && view!=SwitchView::Destinations) || w.size()<4 || !reg(w.back().a,64)) return {};
    const auto form=dispatch(w,static_cast<int>(w.size())-1);
    if (!form || form->pointers || form->displacement || form->address>=0) return {};
    const auto &load=w[form->load];
    const auto &mem=load.b.mem;
    if (load.m!=ZYDIS_MNEMONIC_MOVSXD || mem.disp.value || form->origin!=mem.base) return {};
    const auto base=producer(w,form->load,mem.base).definition;
    if ((base>=0 && !table_address(w[base])) || producer(w,form->sum,form->origin).definition!=base) return {};
    int index=writer(w,form->load,mem.index);
    const auto preceding=ips.size()-w.size();
    const auto prior=index<0 && preceding ? earlier_index(image,ips.first(preceding+1),mem.index) :
                                          std::optional<Instruction>{};
    if (index<0 && !prior) return {};
    const auto update_at=index;
    const auto &update=prior ? *prior : w[update_at];
    std::int64_t bias=0;
    if (reg(update.a,32) && update.m==ZYDIS_MNEMONIC_LEA && update.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        update.address_width==64 && update.b.mem.index==ZYDIS_REGISTER_NONE &&
        ZydisRegisterGetClass(update.b.mem.base)==ZYDIS_REGCLASS_GPR64) {
        bias=-update.b.mem.disp.value;
        index=writer(w,index,update.b.mem.base);
    } else if (reg(update.a,32) && (update.m==ZYDIS_MNEMONIC_ADD || update.m==ZYDIS_MNEMONIC_SUB) &&
               update.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        bias=static_cast<std::int32_t>(update.b.imm.value.u);
        if (update.m==ZYDIS_MNEMONIC_ADD) bias=-bias;
        index=writer(w,index,mem.index);
    }
    if (update.m==ZYDIS_MNEMONIC_DEC && reg(update.a,32)) {
        bias=1;
        index=writer(w,index,mem.index);
    }
    if (bias<0 || bias>254) return {};
    // A separate spill witnesses normalization even when the compiler
    // schedules it after the indexed load. Follow this exact version.
    bool saved=false;
    if (bias && !prior) for (unsigned i=update_at+1;i+1<w.size();++i) {
        const auto &op=w[i];
        if (op.m==ZYDIS_MNEMONIC_MOV && frame_slot(op.a,op.address_width) &&
            reg(op.b,64) && op.b.reg.value==mem.index) {
            saved=writer(w,i,mem.index)==update_at;
            break;
        }
    }
    const bool arithmetic=update.m==ZYDIS_MNEMONIC_SUB || update.m==ZYDIS_MNEMONIC_ADD ||
                          update.m==ZYDIS_MNEMONIC_DEC;
    const bool normalized=bias && arithmetic && (index<0 ||
        (w[index].m!=ZYDIS_MNEMONIC_MOVZX && (saved ||
         (update.m==ZYDIS_MNEMONIC_DEC && w[index].m==ZYDIS_MNEMONIC_MOV && reg(w[index].b,32)))));
    if (normalized) index=update_at;
    if (index<0 && !prior) return {};
    const auto &extend=prior ? *prior : w[index];
    const bool byte=extend.m==ZYDIS_MNEMONIC_MOVZX && reg(extend.a) && extend.a.size>=32 && extend.b.size==8;
    const bool word=extend.m==ZYDIS_MNEMONIC_MOVZX && reg(extend.a) && extend.a.size>=32 && extend.b.size==16;
    const bool dword=extend.m==ZYDIS_MNEMONIC_MOV && reg(extend.a,32) && extend.b.size==32;
    const bool reload=extend.m==ZYDIS_MNEMONIC_MOV && reg(extend.a,64) && frame_slot(extend.b,extend.address_width);
    const bool masked=bias && extend.m==ZYDIS_MNEMONIC_AND && reg(extend.a,32) &&
        extend.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && extend.b.imm.value.u<=255 &&
        !(extend.b.imm.value.u&(extend.b.imm.value.u+1)) && extend.b.imm.value.u>static_cast<unsigned>(bias);
    if (!byte && !word && !dword && !reload && !normalized && !masked) return {};
    // A direct dword field load clears the high half just like a
    // register copy. Ignore branches before this fresh definition.
    // Keep stack slots on the separate comparison/alias check below.
    const bool field=dword && extend.address_width==64 && extend.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        !frame_slot(extend.b,extend.address_width);
    // Only a fresh register copy after an unrelated comparison can
    // ignore that comparison. An earlier check of its own source may
    // have excluded some physical rows.
    const bool fresh=dword && reg(extend.b,32) &&
        std::none_of(w.begin(),w.begin()+index,[&](const auto &op) {
            return (op.m==ZYDIS_MNEMONIC_CMP || op.m==ZYDIS_MNEMONIC_TEST) &&
                ((reg(op.a) && parent(op.a.reg.value)==parent(extend.b.reg.value)) ||
                 (reg(op.b) && parent(op.b.reg.value)==parent(extend.b.reg.value)));
        });
    // Keep only independently attested instruction boundaries. A
    // matching length does not prove disjointness of the store.
    const unsigned guarded=!prior && !bias && (word || field) ?
        frame_extent(w,form->load,mem.index,true) : 0;
    unsigned extent=guarded;
    int wrapped=-1;
    if (std::any_of(w.begin()+(reload || field || fresh ? index : 0),w.end(),[&](const auto &op) {
            if (prior && (op.m==ZYDIS_MNEMONIC_JZ || op.m==ZYDIS_MNEMONIC_JNZ) &&
                op.a.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.a.imm.is_relative &&
                std::int64_t(op.ip)+op.length+op.a.imm.value.s>w.back().ip) return false;
            return range_branch(op.m) || op.m==ZYDIS_MNEMONIC_JZ || op.m==ZYDIS_MNEMONIC_JNZ;
        })) {
        if (bias || prior) return {};
        if ((byte || word) && reg(extend.b)) extent=wrapped_extent(w,form->load,index,wrapped);
        else if (!word && !extent && frame_slot(extend.b,extend.address_width))
            extent=frame_extent(w,form->load,mem.index);
        if (!extent) return {};
    } else if ((word && !guarded) || (dword && !field && !reg(extend.b,32)) || (dword && bias) ||
               (reload && bias && !saved)) return {};
    const auto &jump=w.back();
    if (image.function_range(jump.ip)!=range) return {};
    std::int64_t addr;
    if (base>=0) addr=std::int64_t(w[base].ip)+w[base].length+w[base].b.mem.disp.value;
    else {
        if ((!dword && !reload) || range.second-range.first>32768 || image.go_code(load.ip)) return {};
        const auto earlier=switch_base(image,range.first,range.second,load.ip,ZydisRegisterGetId(mem.base),known);
        if (!earlier) return {};
        addr=*earlier;
    }
    if (addr<0 || addr>=image.pe.image_size || (addr&3)) return {};
    const auto table=static_cast<std::uint32_t>(addr);
    const auto bytes=image.at(table);
    auto n=std::min<std::size_t>(bytes.size()/4,256-static_cast<unsigned>(bias));
    // The next mapped GNU unwind header is an independent boundary.
    // Its PC-relative fields can look just like additional case offsets.
    const auto header=image.is_elf() ? image.symbols->load(image).elf_frame_header : 0u;
    const bool fenced=header>table && (header-table)%4==0 && (header-table)/4<=n;
    if (fenced) n=(header-table)/4;
    if (n<3 || !image.readonly_section(table,n*4) || !image.loader_unchanged(table,static_cast<unsigned>(n)*4))
        return {};
    const auto after=jump.ip+jump.length;
    std::array<std::uint32_t,256> labels;
    unsigned used=0,forward=0;
    bool gap=false;
    for (unsigned i=0;i<n;++i) {
        const auto dest=addr+table_delta(bytes.data()+i*4,4,true);
        if (dest<range.first || dest>=range.second) continue;
        // A gap disqualifies this run unless an independently
        // identified adjacent table ends our run strictly before it.
        if (i!=used) { gap=true; break; }
        if (forward==used && dest>=after) ++forward;
        labels[used++]=static_cast<std::uint32_t>(dest);
    }
    if (forward<2) return {};
    const auto contiguous=used;
    const auto &source=wrapped>=0 ? w[wrapped].a : normalized || masked ? extend.a : extend.b;
    if (!prior && !variable_selector(image,ips.first(preceding+(wrapped>=0 ? wrapped : index)+1),source)) return {};
    if ((!byte || wrapped>=0) && xref::TransferPaths::literal_index(image,ips.first(ips.size()-w.size()+form->load+1),mem.index))
        return {};
    // Table order need not match code order. When a suffix points
    // backwards, require a separate indexed dispatch for that suffix.
    // A back edge in this table still disqualifies the whole run.
    RelativeBoundaries stream(after);
    const bool separate=std::find(labels.begin(),labels.begin()+forward,after)==labels.begin()+forward;
    if ((forward<used || separate) && after-range.first<=8192)
        used=relative_run(image,range.first,range.second,table,used,&stream,after).size;
    auto run=relative_run(image,after,range.second,table,used,&stream);
    if (!extent) {
        run.size=separate_function_table(image,range.second,table,run.size);
        run.size=partition_labels(image,after,range.second,table,run.size,0,stream.code.ops);
    }
    if (run.size>forward || (gap && run.size==contiguous) || (run.size==n && !fenced) ||
        (extent && run.size!=extent) || run.size<2 ||
        (masked && run.size+static_cast<unsigned>(bias)>extend.b.imm.value.u+1)) return {};
    std::array<std::uint32_t,256> physical,fallthrough;
    std::copy_n(labels.begin(),run.size,physical.begin());
    unsigned pending=0;
    std::sort(labels.begin(),labels.begin()+run.size);
    const auto last=std::unique(labels.begin(),labels.begin()+run.size);
    if (last-labels.begin()<(byte && !extent ? 2 : 3) ||
        last[-1]-after>(guarded ? 65536u : RelativeBoundaries::reach) ||
        !stream.through(image,range.second,last[-1])) return {};
    CFGIncoming incoming;
    incoming.build(after,stream.code.ops,{},{});
    if (!extent && labels.front()!=after && labels.front()!=run.repeat_end && incoming.into(after).empty()) return {};
    const bool extended=guarded && last[-1]-after>=RelativeBoundaries::reach;
    for (auto it=labels.begin();it!=last;++it) {
        const auto ip=*it;
        if (!stream.aligned(ip)) return {};
        if (std::ranges::binary_search(stream.code.labels,ip)) continue;
        // A direct arrival can justify a fall-through boundary, including
        // a backward branch from a later case. A remote target cannot
        // borrow a short prefix's unverified instruction stream.
        const auto refs=incoming.into(ip);
        if (ip-after<RelativeBoundaries::reach ? !refs.empty() : extended &&
            std::ranges::any_of(refs,[&](const auto &e) {return e.from>=after;})) continue;
        if (physical[0]!=after || (!extended && ((!field && !byte && !word) || bias))) return {};
        fallthrough[pending++]=ip;
    }
    // A resumable function can enter directly after ordinary field
    // initialization. Alignment alone is not evidence for such an entry.
    if (pending && !corroborate_resume_labels(image,{range,jump.ip,load.ip,unsigned(gpr_number(mem.index)),extend.ip},
            std::span(physical).first(run.size),std::span(fallthrough).first(pending))) return {};
    SwitchTable out{load.ip,{},base>=0 ? std::min(extend.ip,w[base].ip) : extend.ip,{},{}};
    out.prefix=out.partial_paths=out.roots_only=true;
    out.targets.assign(labels.begin(),last);
    out.distinct_targets=static_cast<unsigned>(out.targets.size());
    return out;
}

// Keep this last. A proven branch, mask or constant must never be
// widened merely because another indexed jump uses adjacent storage.
std::optional<SwitchTable> ConditionalSlots::pointers() const {
    const auto &jump=w.back();
    if (!pointer_load(jump.address_width,jump.a) || jump.a.mem.base!=ZYDIS_REGISTER_NONE) return {};
    const auto address=image.from_va(static_cast<std::uint64_t>(jump.a.mem.disp.value));
    if (!address) return {};
    const auto subscript=jump.a.mem.index;
    auto first=jump.ip;
    const auto bits=value_before(w,static_cast<int>(w.size())-1,subscript,UINT64_MAX,first);
    if (bits.mask<255 || (bits.mask & (bits.mask+1))) return {};
    if (bits.definition>=0) {
        const auto &op=w[bits.definition];
        if (op.m==ZYDIS_MNEMONIC_MOV && op.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        if (bits.mask>255 && ((op.m!=ZYDIS_MNEMONIC_MOV && op.m!=ZYDIS_MNEMONIC_MOVZX) ||
                             op.b.type!=ZYDIS_OPERAND_TYPE_MEMORY)) return {};
    }
    unsigned expected=0;
    for (int i=static_cast<int>(w.size())-2;i>=0;--i) if (range_branch(w[i].m)) {
        const auto cmp=compare_for(w,i);
        if (cmp<0 || !upper_guard(w[i].m)) return {};
        // A fresh byte load after an unrelated size check has its own
        // domain. Do not attach the size check as a selector guard.
        if (bits.mask==255 && first>w[i].ip && reg(w[cmp].a) &&
            parent(w[cmp].a.reg.value)!=bits.source &&
            (reg(w[cmp].b) || (w[cmp].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (w[cmp].b.imm.value.u & low(w[cmp].a.size))>=256))) break;
        if (w[cmp].b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        const auto bound=w[cmp].b.imm.value.u & low(w[cmp].a.size);
        if (bound>=256) return {};
        expected=static_cast<unsigned>(bound)+(w[i].m==ZYDIS_MNEMONIC_JNBE);
        if (expected<2) return {};
        break;
    }
    if (known && known->size()>1024) return {};
    bool preceding=false;
    if (known) for (const auto &[ip,t]:*known) {
        if (!t.pointer_slots || t.pointer_base>*address) continue;
        const auto end=std::uint64_t(t.pointer_base)+std::uint64_t(t.pointer_slots)*8;
        if (end>*address && t.pointer_base!=*address) return {};
        preceding|=end==*address;
    }
    if (!expected && bits.mask>255 && bits.definition<0 && w.front().ip>range.first && !preceding) return {};
    std::array<std::uint32_t,256> labels;
    const auto n=adjacent_slots(image,jump.ip,range,*address,labels,known);
    if (!n || (expected && n!=expected) || !image.readonly_section(*address,8*n) ||
        !image.loader_unchanged(*address,8*n)) return {};
    if (xref::TransferPaths::literal_index(image,ips,subscript)) return {};
    if (bits.definition<0 && w.front().ip>range.first) {
        // A zeroing idiom or a taken branch just outside the local
        // window may already select a single row or a smaller interval.
        const auto earlier=switch_bound(image,range.first,range.second,jump.ip,jump.ip,
                                        ZydisRegisterGetId(subscript),fixed_switch_base,{},known);
        if (earlier && !earlier->partial && earlier->maximum+1<n) return {};
    }
    SwitchTable out{jump.ip,{},jump.ip,ZydisRegisterGetString(subscript),{}};
    out.prefix=out.partial_paths=true;
    out.table_load=jump.ip;
    out.pointer_base=*address;
    out.pointer_slots=n;
    if (view==SwitchView::Cases) {
        out.targets.assign(labels.begin(),labels.begin()+n);
        unsigned groups=1;
        for (unsigned i=1;i<n;++i)
            if (labels[i]!=labels[i-1] && !(groups++%8)) out.case_pages.push_back(i);
    }
    std::sort(labels.begin(),labels.begin()+n);
    const auto last=std::unique(labels.begin(),labels.begin()+n);
    out.distinct_targets=static_cast<unsigned>(last-labels.begin());
    if (view==SwitchView::Destinations) out.targets.assign(labels.begin(),last);
    else {
        group_aliases(out,{labels.data(),out.distinct_targets});
        // A byte can bound all *local* transitions without proving which
        // slots belong to the enum. Check all 256 pointers independently.
        // An entry bypassing the zero-extension invalidates this proof.
        if (bits.mask==255 && first<jump.ip) {
            xref::FilePointers slots(image);
            if (const auto *all=slots.byte_table(*address)) {
                FunctionRegions regions{image,range,true};
                out.local_complete=true;
                out.proof_start=first;
                for (unsigned i=0;i<all->distinct;++i) {
                    const auto ip=all->sorted[i];
                    if (!std::binary_search(labels.begin(),last,ip) && regions.locate(ip,true).second)
                        out.other_local.push_back(ip);
                }
            }
        }
    }
    return out;
}

std::optional<SwitchTable> resolve(const Image &image, Window w, std::uint32_t start, std::uint32_t end,
                                   SwitchView view,const std::map<std::uint32_t,SwitchTable> *known,
                                   std::vector<BoundQuery> &queries,bool *proposed,bool scheduled_update,SwitchFacts *facts) {
    if (w.empty() || (w.size()<=2 && !pointer_load(w.back().address_width,w.back().a))) return {};
    const bool closing=view==SwitchView::Closure;
    const bool inputs=view==SwitchView::Inputs;
    if (closing || inputs) view=SwitchView::Cases;
    const int jump=static_cast<int>(w.size())-1;
    const auto form=dispatch(w,jump);
    if (!form) return {};
    const auto [access,add,base,displacement,pointers,address]=*form;
    const auto &v=w[access];
    auto mem=access==jump ? v.a : v.b;
    const int load=address>=0 ? address : access;
    if (address>=0) {
        const auto &indexed=w[address].b.mem;
        mem.mem.base=indexed.base;
        mem.mem.index=indexed.index;
        mem.mem.scale=indexed.scale;
        mem.mem.disp.value+=indexed.disp.value;
        // Scheduled writes after the address was formed cannot change
        // the selected slot. producer() already checked every use.
        scheduled_update=false;
    }
    const bool fixed=pointers && mem.mem.base==ZYDIS_REGISTER_NONE;
    const unsigned width=mem.mem.scale;
    const bool rva_table=!image.symbols && v.m==ZYDIS_MNEMONIC_MOV && width==4 && reg(v.a,32);
    const bool relative32=v.m==ZYDIS_MNEMONIC_MOVSXD;
    const bool signed_delta=relative32 || v.m==ZYDIS_MNEMONIC_MOVSX || width==8;
    int guard=jump-1;
    while (guard>=0 && !range_branch(w[guard].m)) --guard;
    // Clang can retain the loop's range check and the switch's own JA
    // back-to-back. On fall-through only the first can supply a default,
    // even if the second names a different continuation.
    while (guard>0 && upper_guard(w[guard].m) && w[guard-1].m==w[guard].m) --guard;
    // A zero-filled suffix can look like many jumps to the origin label.
    // Require a local range check for label-difference tables. Keep the
    // wider loop and detached-block proofs limited to 32-bit entries.
    if (width!=4 && !pointers && guard<0) return {};
    // A callback array can have the same shape. Require a known owning
    // function and validate every destination against its code regions.
    if (pointers && !image.function_range(w[jump].ip)) return {};
    std::uint32_t first=w[load].ip, selector_ip=w[load].ip;
    // Each base is consumed at its own instruction. In particular, the
    // selector, offset table and origin can use unrelated RIP-relative LEAs.
    auto base_at=[&](ZydisRegister r,int before) -> std::optional<std::int64_t> {
        const auto p=producer(w,before,r);
        std::optional<Instruction> hoisted;
        if (p.definition<0) {
            if (view==SwitchView::Local || w[jump].ip-start>switch_entry_window) return {};
            hoisted=entry_base(image,start,w[p.before].ip,p.reg);
            if (!hoisted) return {};
        }
        const auto &lea=hoisted ? *hoisted : w[p.definition];
        if (pointers && lea.m==ZYDIS_MNEMONIC_MOV && reg(lea.a) && lea.a.size>=32 &&
            lea.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            first=std::min(first,lea.ip);
            return image.from_va(lea.b.imm.value.u);
        }
        if (!table_address(lea)) return {};
        first=std::min(first,lea.ip);
        return std::int64_t(lea.ip)+lea.length+lea.b.mem.disp.value;
    };
    // With scale one GCC can place the LEA-derived address in either
    // SIB field. Prove the base independently of the selector.
    if (width==1 && !base_at(mem.mem.base,load)) std::swap(mem.mem.base,mem.mem.index);
    auto index=value_before(w,load,mem.mem.index,UINT64_MAX,first);
    auto selector_load=load;
    auto selector_base=mem.mem.base;
    auto selector_reg=mem.mem.index;
    std::optional<std::int64_t> remap;
    std::optional<std::uint32_t> shared_origin;
    auto remap_begin=v.ip;
    unsigned stride=0;
    // MSVC compresses sparse switches with an unsigned byte/word lookup.
    // The check applies to the original selector, before this lookup.
    if (index.definition>guard) {
        const auto &lookup=w[index.definition];
        if (lookup.m==ZYDIS_MNEMONIC_MOVZX && lookup.a.size>=32 && (lookup.b.size==8 || lookup.b.size==16) &&
            index.mask==low(lookup.b.size) && indexed_load(lookup)) {
            const auto &m=lookup.b.mem;
            auto selector=m.index;
            const auto before_origin=first;
            remap=base_at(m.base,index.definition);
            if (!remap && m.scale==1) {
                remap=base_at(m.index,index.definition);
                selector=m.base;
            }
            // An unsigned RVA lookup can reuse the same loop-invariant
            // origin for both reads and the final addition. Do not guess
            // it from either displacement. Probe the first indexed read,
            // then check the origin again on the completed case graph.
            if (!remap && rva_table && guard>=0 && upper_guard(w[guard].m) &&
                base==mem.mem.base && writer(w,add,base)<0 &&
                (m.base==base || (m.scale==1 && m.index==base))) {
                if (view==SwitchView::Local) return {};
                shared_origin=switch_base(image,start,end,lookup.ip,ZydisRegisterGetId(base),known);
                remap=shared_origin;
                selector=m.base==base ? m.index : m.base;
            }
            if (remap) {
                // Keep the address definition separate from the first
                // instruction needed to prove the actual selector.
                remap_begin=first;
                first=before_origin;
                *remap+=m.disp.value;
                stride=m.scale;
                selector_ip=lookup.ip;
                selector_load=index.definition;
                selector_base=selector==m.index ? m.base : m.index;
                selector_reg=selector;
                index=value_before(w,index.definition,selector,UINT64_MAX,first);
            }
        }
    }
    // A mask can prove the sign bit clear before an unguarded
    // sign extension. Keep the actual selector register at the load.
    if (guard<0 && index.definition>=0) {
        const auto &ext=w[index.definition];
        if ((ext.m==ZYDIS_MNEMONIC_MOVSXD || ext.m==ZYDIS_MNEMONIC_MOVSX) &&
            ext.a.size>=32 && reg(ext.b) && !high_byte(ext.b.reg.value) && ext.b.size<64 &&
            (index.mask&low(ext.b.size))==low(ext.b.size)) {
            auto begin=first;
            const auto src=value_before(w,index.definition,ext.b.reg.value,low(ext.b.size),begin);
            if (src.mask && src.mask<=255 && src.mask<=low(ext.b.size-1) && !(src.mask&(src.mask+1))) {
                index=src;
                first=begin;
            }
        }
    }
    std::string selector;
    unsigned count;
    std::optional<std::uint32_t> otherwise;
    std::optional<SwitchBound> computed;
    const auto same_base=!pointers && base==mem.mem.base && writer(w,load,base)==writer(w,add,base);
    // A logical shift bounds any source, including the low product
    // of IMUL. Width matters: SHR dil,5 needs a separate zero extension.
    if (guard<0 && index.definition>=0 && w[index.definition].m==ZYDIS_MNEMONIC_SHR) {
        const auto &op=w[index.definition];
        if (op.a.size>=32 && op.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto shift=op.b.imm.value.u & (op.a.size-1);
            const auto high=low(op.a.size)>>shift;
            if (shift && high<=255) index.mask&=high;
        } else if (op.a.size<32 && index.mask==low(op.a.size)) {
            auto begin=first;
            if (const auto slice=field(w,index,begin)) {
                first=begin;
                index.mask=slice->output;
            }
        }
    }
    // A mask following a shift can prove the full index locally, even
    // when separate tests select which of several tables consumes it.
    const bool masked=guard<0 && index.mask && index.mask<=255 && !(index.mask & (index.mask+1));
    // A masked immediate selects one row, not the entire mask range.
    // Leave it to the exact transfer proof, which also visits bypasses.
    if (masked && !remap && relative32 && same_base && index.definition>=0 &&
        w[index.definition].m==ZYDIS_MNEMONIC_MOV && w[index.definition].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        reg(w[index.definition].a) && w[index.definition].a.size>=32) return {};
    const auto base_write=writer(w,selector_load,selector_base);
    // Prefer the independent mask and base proof if both are local. A
    // missing edge elsewhere in the function cannot invalidate that pair.
    // The local shift bounds the subscript, not a hoisted base. A sibling
    // dispatch can still be provisional when its first edge reaches us.
    // Try the joint proof before falling back to the local mask. Otherwise
    // masked_loop requires an already complete graph and each table waits
    // for the other. Partial-width shifts still require a zero extension.
    const auto shifted=width==4 && !remap && same_base && index.definition>guard &&
        (!masked || (base_write<0 && relative32 && w[index.definition].a.size>=32)) &&
        w[index.definition].m==ZYDIS_MNEMONIC_SHR && w[index.definition].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        w[index.definition].b.imm.value.u;
    // Query at the first indexed read, before MOVZX can replace the
    // selector or the following LEA reuses its base for a second table.
    const auto bound_ip=w[selector_load].ip;
    const bool copied_byte=masked && index.mask==255 && load && w[load-1].m==ZYDIS_MNEMONIC_MOVZX &&
        reg(w[load-1].b,8) && parent(w[load-1].a.reg.value)==mem.mem.index;
    // A taken JB/JBE may enter an isolated table block. Its fall-through
    // can contain a complete epilogue or an unrelated path. Follow the
    // actual incoming edges, including earlier switches, without treating
    // the bytes preceding the LEA as part of the local instruction proof.
    // An independent register clear or counter update may be scheduled
    // after a local upper bound. Retain it so writer() still invalidates
    // a clobbered selector, table base, offset or final destination.
    // A compiler may reload the same origin after using the table
    // register as the destination. Require both RIP-relative LEAs
    // here and compare their actual addresses below.
    const auto local_address=[&](int at) {return at>=0 && table_address(w[at]);};
    if (scheduled_update && ((!relative32 && !rva_table) ||
        (!same_base && (!rva_table || remap || !local_address(base_write) || !local_address(writer(w,add,base)))) ||
        (remap && (!rva_table || selector_base!=base || writer(w,load,base)!=base_write)) ||
        guard<0 || guard>=selector_load ||
        !upper_guard(w[guard].m) || (base_write>=0 && !table_address(w[base_write])))) return {};
    const bool detached=relative32 && guard<0 && index.definition<0 &&
        w.front().ip>start && base_write>=0 && table_address(w[base_write]) &&
        (base_write==0 || index.mask==UINT32_MAX);
    // Independent address setup can separate a predecessor guard
    // from the final LEA. A decremented one-based tag is another common
    // scheduling choice. Require a full incoming range, including zero,
    // without borrowing a nearby branch as a default.
    const bool incoming=relative32 && same_base && !remap && guard<0 && w.front().ip>start &&
        base_write>0 && table_address(w[base_write]) && index.mask==UINT64_MAX &&
        (index.definition<0 || (w[index.definition].m==ZYDIS_MNEMONIC_DEC &&
                                 reg(w[index.definition].a,64)));
    // A taken branch may go straight to an indexed JMP, with the check
    // in a distant predecessor. Only its full address index can bound it.
    const bool split_pointer=fixed && guard<0 && !remap && index.definition<0 && (!masked || copied_byte) &&
        w.front().ip>start;
    // A taken byte comparison may enter directly at MOVZX, with the
    // signed-offset table base in a register set before the branch.
    const bool split_byte=relative32 && same_base && !remap && guard<0 && copied_byte &&
        base_write<0 && w.front().ip>start;
    // A taken edge can also land on the table read itself. Neither
    // the base nor the range need be established in that basic block.
    const bool split_load=relative32 && same_base && !remap && !load && guard<0 &&
        base_write<0 && index.definition<0 && v.ip>start;
    // A detached JA or a bit test followed by JAE can fall straight
    // through to the indexed load. With or without a scheduled instruction,
    // derive the range and base from actual predecessors at the load.
    // The branch alone proves neither the range nor a default.
    const bool split_guard=relative32 && guard==0 && w.front().ip>start && !remap && same_base &&
        upper_guard(w.front().m) && index.definition<0 && index.mask && load>=1 &&
        (base_write<0 || table_address(w[base_write]));
    // A state variable may live in a frame slot instead of a register.
    // The load's operand width alone cannot establish a smaller table.
    // Require the same fixed point over every case as for register copies.
    const auto *copy=load>0 ? &w[load-1] : nullptr;
    const bool reload=copy && frame_slot(copy->b,copy->address_width) &&
        ((copy->m==ZYDIS_MNEMONIC_MOV && copy->b.size==32) ||
         (copy->m==ZYDIS_MNEMONIC_MOVZX && (copy->b.size==8 || copy->b.size==16)));
    const bool state_loop=relative32 && guard<0 && !remap && same_base && copy && reg(copy->a,32) &&
        parent(copy->a.reg.value)==mem.mem.index &&
        (reload ? base_write<0 || table_address(w[base_write]) :
         base_write<0 && index.mask==UINT32_MAX && copy->m==ZYDIS_MNEMONIC_MOV && reg(copy->b,32));
    // A JBE in a predecessor may guard a field that is reloaded only
    // on the in-range edge. Require a converged bound at the table read,
    // including paths entering after the comparison or on a case retry.
    const bool split_field=relative32 && same_base && !remap && guard<0 && w.front().ip>start &&
        (base_write<0 || local_address(base_write)) && index.definition>=0 && !state_loop && [&] {
            const auto &read=w[index.definition];
            return (read.m==ZYDIS_MNEMONIC_MOV || read.m==ZYDIS_MNEMONIC_MOVZX) &&
                read.a.size>=32 && read.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                read.b.mem.index==ZYDIS_REGISTER_NONE && read.address_width==64 &&
                ZydisRegisterGetClass(read.b.mem.base)==ZYDIS_REGCLASS_GPR64;
        }();
    // Separate frame slots may hold the narrow selector and a zero
    // extended copy. Neither the slot addresses nor their widths alone
    // establish identity. Require the actual stores on all incoming paths.
    const bool paired=relative32 && same_base && !remap && guard>=0 && upper_guard(w[guard].m) &&
        index.definition>guard && [&] {
            const auto &read=w[index.definition];
            const auto cmp=compare_for(w,guard);
            return cmp>=0 && read.m==ZYDIS_MNEMONIC_MOV && reg(read.a) && read.a.size>=32 &&
                frame_slot(read.b,read.address_width) && frame_slot(w[cmp].a,w[cmp].address_width) &&
                w[cmp].a.size<read.b.size && w[cmp].a.size<=32;
        }();
    const bool field_proof=split_field || paired;
    bool labels_only=false;
    auto bounds=[&](std::span<const std::uint32_t> targets,bool probe=false,int checked=-1) {
        if (view==SwitchView::Local) return std::optional<SwitchBound>{};
        const unsigned subscript=ZydisRegisterGetId(selector_reg);
        const unsigned origin=fixed && !remap ? fixed_switch_base : ZydisRegisterGetId(selector_base);
        if (labels_only) return label_bound(image,start,end,bound_ip,w[jump].ip,subscript,origin,targets,known,checked);
        // A detached field needs a complete, dense bound. A full
        // byte can still supply all 256 entries when the walk is also
        // needed to recover a missing base. Keep that path available.
        unsigned field_limit=0;
        if (field_proof) {
            field_limit=targets.empty() ? 256u : 65536u;
            if (targets.empty() && split_field && index.mask==255 && local_address(base_write) &&
                producer(w,load,mem.mem.base).definition==base_write) field_limit=255;
        }
        for (const auto &q:queries) {
            if (q.load==bound_ip && q.jump==w[jump].ip && q.index==subscript && q.base==origin &&
                q.probe==probe && q.field_limit==field_limit && q.checked==checked &&
                std::equal(q.rows.begin(),q.rows.end(),targets.begin(),targets.end())) return q.result;
        }
        // The shared snapshot contains maxima and bases, not the taken
        // edge witnessing a bound on a detached copy or load.
        auto result=switch_bound(image,start,end,bound_ip,w[jump].ip,subscript,origin,targets,known,probe,checked,
                                 (closing || field_proof || (relative32 && same_base && !remap &&
                                  !copied_byte && !split_load)) ? facts : nullptr,field_limit);
        if (targets.size()<=256)
            queries.push_back({bound_ip,w[jump].ip,subscript,origin,probe,field_limit,checked,
                               {targets.begin(),targets.end()},result});
        return result;
    };
    // Two independent comparisons may check the original value before
    // converting it to a zero-based subscript. The last CMP by itself
    // cannot justify subtracting a positive bias without underflow.
    const bool normalized=relative32 && !remap && same_base && index.definition>guard &&
        (guard<0 || w[guard].m!=ZYDIS_MNEMONIC_JB) && [&] {
            const auto &op=w[index.definition];
            if (!reg(op.a,32) && !reg(op.a,64)) return false;
            if (op.m==ZYDIS_MNEMONIC_LEA)
                return op.address_width==64 && op.b.mem.index==ZYDIS_REGISTER_NONE && op.b.mem.disp.value<0;
            if ((op.m!=ZYDIS_MNEMONIC_SUB && op.m!=ZYDIS_MNEMONIC_ADD) ||
                op.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            const auto delta=op.m==ZYDIS_MNEMONIC_SUB ? 0-op.b.imm.value.u : op.b.imm.value.u;
            return (delta&(UINT64_C(1)<<(op.a.size-1)))!=0;
        }();
    // MOV r32,r32 at a detached block clears the upper half but does
    // not establish its own bound. A taken edge may carry a masked value
    // from an earlier case. Recheck all such loads together at closure.
    const bool repeated=!remap && (same_base || fixed) && view==SwitchView::Cases && known && !known->empty() && end-start>4096;
    bool needs_bound_proof=detached && base_write>0 && repeated;
    // In a detached block the first path can suggest an extent before
    // all predecessors have merged. Use it only to read candidate rows.
    // The full walk with those rows must reproduce the same bound and
    // base, otherwise retry with the full pre-dispatch fixed point.
    if (proposed && detached && repeated && !needs_bound_proof) {
        computed=bounds({},true);
        *proposed=computed.has_value();
    }
    if (!computed && (shifted || detached || state_loop || normalized || split_guard ||
                      split_pointer || split_byte || split_load))
        computed=bounds({},needs_bound_proof);
    if (split_load && !computed && !inputs && !closing &&
        (view==SwitchView::Destinations || (known && view==SwitchView::Cases))) {
        labels_only=true;
        computed=bounds({});
    }
    if (split_load && (!computed || computed->taken_entry!=v.ip || !computed->maximum ||
                       computed->maximum>=255 || !computed->dense || computed->partial)) return {};
    if (split_byte && computed && (!computed->maximum || computed->maximum>=255 ||
        computed->taken_entry!=w[load-1].ip)) computed.reset();
    if (!computed && (incoming || split_field)) {
        computed=bounds({});
        if (!computed || (computed->partial && !incoming) || !computed->dense || computed->maximum>=index.mask) {
            if (!masked) return {};
            computed.reset();
        }
    }
    // Keep a single known value and full-byte dispatch on their existing
    // transfer paths. A byte alone does not prove a narrower switch.
    // The taken edge must actually narrow the full register on entry
    // to this suffix. Dropping an unmodelled INC before the JMP would
    // otherwise add a spurious slot zero to an interval starting at one.
    if (split_pointer && (!computed || computed->taken_entry<w.front().ip ||
                          !computed->maximum || computed->maximum>=255)) {
        if (!copied_byte) return {};
        computed.reset();
    }
    if (split_guard && (!computed || computed->partial || computed->maximum>=index.mask)) return {};
    // A taken byte guard can narrow a following MOVZX. If no tighter
    // range was established, keep the existing local mask proof instead.
    if (detached && masked && (remap || !same_base) && computed && computed->maximum>=index.mask) computed.reset();
    if (state_loop && masked && computed && computed->maximum==UINT8_MAX) computed.reset();
    if (state_loop && !masked && (!computed || computed->maximum>255)) return {};
    // A taken guard can cross a laid-out default block. In threaded
    // interpreters a later dispatch can also inherit a table register.
    // Recover those registers at the address formation site, and check
    // them again when the handler back edges are all available.
    const bool split_domain=!remap && !fixed && (pointers || (relative32 && !same_base)) &&
        (address>=0 || image.is_elf() || base_write<0) && view!=SwitchView::Local;
    bool through_cfg=false;
    if (split_domain && !computed && !masked) {
        const auto cmp=guard<0 ? -1 : compare_for(w,guard);
        const bool narrow=cmp>=0 && reg(w[cmp].a) && w[cmp].a.size<64 &&
            (index.mask&~low(w[cmp].a.size))!=0;
        if ((guard<0 && !masked) || narrow || base_write<0) {
            const auto proof=bounds({});
            if (proof && proof->maximum && proof->maximum<65536 && !proof->sparse) {
                computed=proof;
                through_cfg=true;
                first=selector_ip=bound_ip;
            }
        }
    }
    bool same_selector=false,separate=false,narrow_copy=false,checked_rva=false;
    std::optional<std::uint32_t> first_target;
    int stack_reader=-1;
    std::uint32_t selector_copy=0;
    if (computed) {
        if (base_write>=0 && (detached || incoming || split_field || reload || normalized || split_guard))
            first=std::min(first,w[base_write].ip);
        if (remap && computed->base+w[selector_load].b.mem.disp.value!=*remap) return {};
        count=computed->maximum+1;
        selector=ZydisRegisterGetString(selector_reg);
    } else if (guard>=0) {
        const int compare=compare_for(w,guard,upper_guard(w[guard].m) && index.definition>guard);
        if (compare<0 || guard>=load) return {};
        const auto &cmp=w[compare], &branch=w[guard];
        if (cmp.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            branch.a.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !branch.a.imm.is_relative) return {};
        const bool biased=branch.m==ZYDIS_MNEMONIC_JB;
        const auto shift=biased ? 0u : bucket_shift(w,compare,index,first);
        if (biased) {
            // CMP x,-N / JB default selects the last N unsigned values.
            // The LEA may precede the compare, but must read the same x.
            // Match the actual wraparound width, including MOVZX after
            // a wider LEA. Otherwise high bits can escape the table.
            if (!reg(cmp.a) || high_byte(cmp.a.reg.value) || index.definition<0 ||
                index.mask!=low(cmp.a.size)) return {};
            const auto &lea=w[index.definition];
            const auto bias=(UINT64_C(0)-cmp.b.imm.value.u) & index.mask;
            if (!bias || bias>65536 || lea.m!=ZYDIS_MNEMONIC_LEA || !reg(lea.a) || lea.a.size<cmp.a.size ||
                lea.b.type!=ZYDIS_OPERAND_TYPE_MEMORY || lea.b.mem.base!=parent(cmp.a.reg.value) ||
                lea.b.mem.index!=ZYDIS_REGISTER_NONE || lea.b.mem.disp.value!=static_cast<std::int64_t>(bias) ||
                writer(w,index.definition,lea.b.mem.base)!=writer(w,compare,lea.b.mem.base)) return {};
            count=static_cast<unsigned>(bias);
            selector="u"+std::to_string(cmp.a.size)+"("+ZydisRegisterGetString(cmp.a.reg.value)+"+"+
                std::to_string(count)+")";
        } else {
            const auto exclusive=branch.m==ZYDIS_MNEMONIC_JNB;
            // CMP r8,0xcf compares to 207, while CMP r32,imm8 sign
            // extends that byte to 0xffffffcf. Use the operand width.
            const auto limit=cmp.b.imm.value.u & low(cmp.a.size);
            if (exclusive && !limit) return {};
            // Only complete buckets have a default edge expressible in
            // terms of the shifted selector alone. Bound the row count
            // after conversion, even when the source interval is large.
            const auto last=limit-exclusive;
            if ((last&low(shift))!=low(shift) || (last>>shift)>=65536) return {};
            count=static_cast<unsigned>(last>>shift)+1;
        }
        selector_ip=cmp.ip;
        first=std::min(first,cmp.ip);
        if (!biased && checked_spill(w,compare,guard,index,count,first)) {
            selector=ZydisRegisterGetString(cmp.a.reg.value);
        } else if (cmp.m==ZYDIS_MNEMONIC_SUB) return {};
        else if (shift) {
            selector="u"+std::to_string(cmp.a.size)+"("+ZydisRegisterGetString(cmp.a.reg.value)+")>>"+
                std::to_string(shift);
        } else if (!biased && reg(cmp.a)) {
            const int last_write=writer(w,load,mem.mem.index);
            same_selector=parent(cmp.a.reg.value)==mem.mem.index && last_write<compare;
            // The first lookup in a compressed table uses the original
            // selector. The RVA read may already use the remapped value.
            checked_rva=rva_table && reg(cmp.a,32) && upper_guard(branch.m) &&
                parent(cmp.a.reg.value)==selector_reg && writer(w,selector_load,selector_reg)<compare;
            if (checked_index(w,compare,index,count,first)) {
                // An alternate guard may supply the same subscript at
                // an extension or copy. Recheck the full width and the
                // base on every path at the actual load. Only the local
                // same-register MOVZX proof permits skipping that copy.
                if (last_write>guard) {
                    const auto &ext=w[last_write];
                    if ((ext.m==ZYDIS_MNEMONIC_MOVZX || ext.m==ZYDIS_MNEMONIC_MOVSXD ||
                         ext.m==ZYDIS_MNEMONIC_MOV) && reg(ext.b) && ext.b.reg.value==cmp.a.reg.value &&
                        reg(ext.a) && ext.a.size>=32) {
                        if (ext.m==ZYDIS_MNEMONIC_MOVZX && parent(cmp.a.reg.value)==mem.mem.index) same_selector=true;
                        else if (!remap && same_base && width==4) selector_copy=ext.ip;
                    }
                }
                // An explicit extension after CMP may already establish
                // the full index. Do not depend on an earlier producer if
                // dispatch is equally valid when entered at the comparison.
                if (!remap && first<cmp.ip) {
                    const auto suffix=w.subspan(compare);
                    auto begin=cmp.ip;
                    const auto local=value_before(suffix,load-compare,mem.mem.index,UINT64_MAX,begin);
                    if (checked_index(suffix,0,local,count,begin)) first=cmp.ip;
                }
            } else if (relative32 && same_base && !remap && upper_guard(branch.m) &&
                       cmp.a.size>=32 && index.definition>guard && w[index.definition].m==ZYDIS_MNEMONIC_MOV &&
                       reg(w[index.definition].a,32) && frame_slot(w[index.definition].b,w[index.definition].address_width)) {
                // An argument can be read twice through the same stack
                // slot. Check the surviving copy on every path to the load.
                stack_reader=ZydisRegisterGetId(cmp.a.reg.value);
                computed=bounds({},false,stack_reader);
                if (!computed || computed->partial || !computed->dense || computed->maximum+1!=count) return {};
                separate=true;
            } else {
                // The upper bits may have been cleared before a call, or
                // by different writes on the initial path and a back edge.
                // Require both matching low bits and a full-width bound.
                if ((!fixed && (width!=4 || !same_base)) || cmp.a.size>32 || high_byte(cmp.a.reg.value)) return {};
                // A two-level lookup must prove the first subscript and
                // a common base, before MOVZX overwrites the selector.
                if (remap) {
                    if (selector_base!=base || !rva_table || base_write!=writer(w,load,base)) return {};
                    if (!shared_origin) {
                        // A local LEA can follow a comparison whose
                        // high-bit proof is in an earlier block. Check
                        // its actual address again at the first lookup.
                        if (!local_address(base_write)) return {};
                        const auto origin=base_at(base,selector_load);
                        if (!origin || *origin<0 || *origin>=image.pe.image_size) return {};
                        shared_origin=static_cast<std::uint32_t>(*origin);
                    }
                }
                const auto check=value_before(w,compare,cmp.a.reg.value,low(cmp.a.size),first);
                const auto subscript=value_before(w,selector_load,selector_reg,low(cmp.a.size),first);
                separate=check!=subscript;
                const bool copied=separate && relative32 && same_base && !remap && cmp.a.size<=32;
                narrow_copy=copied && cmp.a.size<32;
                if (separate && ((!fixed && !copied) || check.definition>=0 || subscript.definition>=0)) return {};
                // In a large function with several tables the local CMP
                // already gives the exact extent. Probe one incoming path
                // here, then close all pending bounds together at the end.
                needs_bound_proof=!shifted && repeated && !separate && !scheduled_update;
                computed=bounds({},needs_bound_proof);
                // A path which bypasses the base definition must not hide
                // an independently checked copy on another path. Only the
                // case graph can recheck all entries and promote this probe.
                if (!computed && copied && !narrow_copy && count<=256) {
                    const auto checked=ZydisRegisterGetId(cmp.a.reg.value);
                    computed=bounds({},true,checked);
                    needs_bound_proof=true;
                    // A dword copy can be spilled before a call or a
                    // possible alias. Use one guarded path to locate
                    // labels only, never to install a switch. Slot zero
                    // must independently reproduce the guard destination.
                    if (!computed && count>=3 && upper_guard(branch.m) && !inputs && !closing &&
                        (view==SwitchView::Destinations || (known && view==SwitchView::Cases))) {
                        labels_only=true;
                        computed=bounds({},true,checked);
                    }
                }
                if (!computed || computed->maximum>=count || (separate && computed->maximum+1!=count)) return {};
                if (narrow_copy && !computed->dense && !computed->guarded_nonzero) return {};
                if (remap && computed->base!=*shared_origin) return {};
            }
            selector=ZydisRegisterGetString(cmp.a.reg.value);
        } else if (!biased) {
            selector=checked_memory_index(w,compare,index,count,first);
            if (selector.empty()) {
                // GCC can compare a spill while addressing with a
                // register bounded in an earlier block. Recheck that
                // register independently, even if the slot changed.
                const bool prior=!paired && relative32 && same_base && !remap && upper_guard(branch.m) &&
                    index.definition<0 && cmp.a.size<=32 && frame_slot(cmp.a,cmp.address_width);
                if ((!paired && !prior) || count>256) return {};
                computed=bounds({});
                if (!computed || computed->maximum+1!=count) return {};
                if (paired) {
                    if (computed->partial || !computed->dense) return {};
                } else if (cmp.a.size==32) {
                    // An unresolved sibling must leave the independent
                    // per-index walk available to the reverse index.
                    if (!computed->dense || (computed->partial && view==SwitchView::Destinations)) return {};
                } else if (!computed->guarded_nonzero) return {};
                separate=true;
            }
        }
        const auto dest=std::int64_t(branch.ip)+branch.length+branch.a.imm.value.s;
        if (dest<0 || dest>=image.pe.image_size || image.at(static_cast<std::uint32_t>(dest),true).empty()) return {};
        if (separate) {
            if (labels_only || (!paired && !reg(cmp.a)) || (cmp.a.size<32 && computed->guarded_nonzero)) {
                if (!upper_guard(branch.m) || !relative32 || !same_base || remap ||
                    (computed->guarded_nonzero && computed->taken_entry>cmp.ip)) return {};
                first_target=static_cast<std::uint32_t>(dest);
            }
            // The checked register and the selector may only be related
            // through a predecessor. A global bound proves the indices,
            // not that the local branch is the default for this table.
            selector_ip=v.ip;
            selector=ZydisRegisterGetString(selector_reg);
        } else otherwise=static_cast<std::uint32_t>(dest);
    } else {
        if (pointers) {
            if (!masked || remap ||
                (index.mask==255 && (fixed ? !known || known->size()<2 :
                    view!=SwitchView::Cases || !image.xref_dirs.relocations.present)) ||
                (index.definition>=0 && w[index.definition].m==ZYDIS_MNEMONIC_MOV &&
                 w[index.definition].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) return {};
            selector_ip=v.ip;
        }
        // XOR with a constant inside a contiguous low-bit mask merely
        // permutes the slots. The final selector is the register after XOR.
        if (index.definition>=0 && w[index.definition].m==ZYDIS_MNEMONIC_XOR) {
            const auto &op=w[index.definition];
            if (op.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || index.mask!=low(op.a.size)) return {};
            const int mask_at=writer(w,index.definition,index.source);
            if (mask_at<0 || (w[mask_at].m!=ZYDIS_MNEMONIC_AND && w[mask_at].m!=ZYDIS_MNEMONIC_SHR) ||
                w[mask_at].a.size!=op.a.size ||
                w[mask_at].b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
            const auto prior=value_before(w,index.definition,op.a.reg.value,index.mask,first);
            const auto slice=field(w,prior,first);
            if (!slice || (op.b.imm.value.u & index.mask & ~slice->output)) return {};
            index.mask=slice->output;
        }
        // Two packed fields may be masked separately and ORed. Both
        // inputs must be bounded, disjoint and cover consecutive low bits.
        if (index.definition>=0 && (w[index.definition].m==ZYDIS_MNEMONIC_OR || w[index.definition].double_shift ||
            (!masked && w[index.definition].m==ZYDIS_MNEMONIC_LEA))) {
            const auto combined=packed_mask(w,index,first);
            if (!combined) return {};
            index.mask=*combined;
        }
        // A zero-extended byte, or a contiguous low-bit mask, bounds the
        // complete address index without a conditional default edge.
        if (!index.mask || index.mask>255 || (index.mask & (index.mask+1))) return {};
        if (!image.function_range(w[jump].ip)) {
            // A PE leaf needs no .pdata. Limit this proof to the whole
            // readonly export interval and a local image-base table.
            if (!rva_table || !same_base || remap || !local_address(base_write) ||
                image.export_window(w[jump].ip)!=std::pair{start,end}) return {};
        }
        count=static_cast<unsigned>(index.mask)+1;
        selector=ZydisRegisterGetString(selector_reg);
    }
    // An independent update can follow a direct range guard even if the
    // proof of zero high bits is in a predecessor. The same register
    // must reach the indexed load unchanged, with the full checked range.
    const bool scheduled_bound=scheduled_update && computed.has_value();
    if (scheduled_update && !otherwise) return {};
    if (scheduled_bound && (!relative32 || !same_base || remap || !same_selector ||
        computed->maximum+1!=count)) return {};
    const auto selector_begin=first;
    first=std::min(first,remap_begin);
    std::optional<std::int64_t> table_base;
    if (fixed) {
        table_base=image.from_va(static_cast<std::uint64_t>(mem.mem.disp.value));
        mem.mem.disp.value=0;
    } else if (shared_origin) table_base=shared_origin;
    else if (computed && !remap) table_base=computed->base;
    else table_base=base_at(mem.mem.base,load);
    const SwitchTable *prior_slots=nullptr;
    if (!table_base && pointers && !fixed && guard<0 && !remap && view==SwitchView::Cases &&
        known && !known->empty() && known->size()<=32 && !image.is_elf() &&
        nonvolatile_gpr(mem.mem.base,image.sysv_abi())) {
        // A threaded dispatch often reloads the opcode and reuses the
        // original table register. A matching register name alone is
        // insufficient: reach this particular load with the same base.
        const unsigned reg=ZydisRegisterGetId(mem.mem.base);
        for (const auto &[ip,t]:*known) if (t.prefix && t.loop && t.loop->base==reg &&
                t.pointer_slots<count && t.pointer_slots==t.targets.size() &&
                std::int64_t(t.loop->address)+mem.mem.disp.value==t.pointer_base) {
            const auto at=switch_base(image,start,end,v.ip,reg,known);
            if (!at || *at!=t.loop->address) return {};
            table_base=*at;
            prior_slots=&t;
            break;
        }
    }
    // Clang may branch directly from a hoisted LEA to a masked loop
    // header. Check the entire pre-dispatch graph and then repeat the
    // proof with the case edges below. Never substitute a one-path base.
    const bool masked_loop=!table_base && !computed && relative32 && same_base && !remap && guard<0;
    if (masked_loop) {
        computed=bounds({});
        if (!computed || computed->partial || computed->maximum+1!=count) return {};
        table_base=computed->base;
    }
    // A compiler can duplicate the dispatch at each opcode handler.
    // The first read has a local LEA. A later masked load, including
    // JMP [base+index*8], can inherit its address through the cases.
    // The first path is only a candidate. It must name the same full
    // immutable table and all the reads must close together below.
    const bool masked_pointer=pointers && !fixed && !remap && guard<0 && count<256 &&
        selector_begin<=bound_ip && base_write<0 && view!=SwitchView::Local;
    bool inherited_table=false;
    if (!table_base && masked_pointer && known && !known->empty()) {
        const unsigned reg=ZydisRegisterGetId(selector_base);
        if (reg>=16) return {};
        const auto at=switch_base(image,start,end,bound_ip,reg,known,!image.go_code(v.ip));
        if (at) {
            const auto site=std::int64_t(*at)+mem.mem.disp.value;
            for (const auto &[ip,t]:*known) {
                if (t.pointer_base!=site || t.pointer_slots!=count || t.prefix || !t.other_local.empty()) continue;
                table_base=*at;
                inherited_table=true;
                break;
            }
        }
    }
    const bool needs_base_proof=!table_base && (relative32 || rva_table) && same_base && !remap && guard>=0;
    bool carried=false;
    if (needs_base_proof) {
        if (view==SwitchView::Local) return {};
        // A loop-invariant LEA may be in a different block, even behind
        // another switch. The local CMP/extension proof covers the index.
        // Keep the base provisional until all case back edges are known.
        table_base=switch_base(image,start,end,v.ip,ZydisRegisterGetId(base),known);
        if (!table_base && !nonvolatile_gpr(base,image.sysv_abi()) && !image.go_code(v.ip)) {
            table_base=switch_base(image,start,end,v.ip,ZydisRegisterGetId(base),known,true);
            carried=true;
        }
    }
    if (!table_base) return {};
    auto anchor=pointers ? std::optional<std::int64_t>{0} : same_base ? table_base : base_at(base,add);
    // The checked selector and table may be entirely local while a
    // separate rel32 origin survives from a predecessor dispatch. Use the
    // value at the ADD, not at the load. The loop proof below checks both
    // reads again after adding every newly discovered case edge.
    const bool inherited_origin=relative32 && !same_base && !fixed && !remap &&
        otherwise && view!=SwitchView::Local && !scheduled_update;
    if (!anchor && (through_cfg || inherited_origin) && writer(w,add,base)<0) {
        anchor=switch_base(image,start,end,w[add].ip,ZydisRegisterGetId(base),known);
        through_cfg=true;
    }
    if (!anchor || (scheduled_update && !same_base && *anchor!=*table_base)) return {};
    const auto origin=*anchor+displacement,table=*table_base+mem.mem.disp.value;
    const bool prefix=pointers && fixed && guard<0 && count==256;
    if (prefix) {
        if (!fixed || !known || table<0 || table>=image.pe.image_size) return {};
        count=pointer_prefix(image,static_cast<std::uint32_t>(table),*known);
        if (!count) return {};
    }
    const auto after=std::int64_t(w[jump].ip)+w[jump].length;
    if (origin<0 || origin>=image.pe.image_size) return {};
    const bool retry_default=otherwise && *otherwise>first && *otherwise<after;
    if (retry_default) {
        if (view==SwitchView::Local) return {};
        // The default may retry an outer loop between the hoisted LEA
        // and the selector check. It must enter on a real instruction,
        // before every selector dependency, and preserve the same base.
        if ((!relative32 && !rva_table) || !same_base || remap || computed || *otherwise>=selector_begin) return {};
        const auto lea=selector_begin-start<=switch_entry_window ?
            entry_base(image,start,selector_begin,base,*otherwise) : std::optional<Instruction>{};
        if (!lea || lea->ip!=first) {
            // The loop can begin well after the prologue. The local
            // LEA and an independent entry walk must agree at the load.
            // Keep the table provisional until closure includes every
            // case and every re-entry into the loop.
            if (!local_address(base_write) || w[base_write].ip!=first ||
                (!rva_table && !nonvolatile_gpr(base,image.sysv_abi())) ||
                !std::ranges::any_of(w,[&](const auto &op){return op.ip==*otherwise;})) return {};
            const auto checked=switch_base(image,start,end,v.ip,ZydisRegisterGetId(base),known);
            if (!checked || *checked!=*table_base) return {};
        }
    }
    auto readable=[&](std::int64_t at,unsigned size) {
        return at>=0 && at+size<=image.pe.image_size && (at>=after || at+size<=first) &&
            (!otherwise || *otherwise<at || *otherwise>=at+size) &&
            ((image.is_elf() && pointers && at==table) ?
             (image.at(static_cast<std::uint32_t>(at)).size()>=size &&
              (elf_relro(image,static_cast<std::uint32_t>(at),size) ||
               image.readonly_section(static_cast<std::uint32_t>(at),size))) :
             (image.readonly_section(static_cast<std::uint32_t>(at),size,!pointers) &&
              image.loader_unchanged(static_cast<std::uint32_t>(at),size)));
    };
    // Derive the extent of the second table from referenced slots only.
    // Keep holes unvisited and preserve the original order of aliased cases.
    std::span<const std::uint8_t> mapping;
    auto slot_for=[&](unsigned i) -> unsigned {
        if (!remap) return i;
        if (stride==1) return mapping[i];
        std::uint16_t slot;
        std::memcpy(&slot,mapping.data()+2*i,2);
        return slot;
    };
    if (view==SwitchView::Local && count>256) return {};
    unsigned slots=count;
    if (remap) {
        if (!readable(*remap,stride*count)) return {};
        mapping=image.at(static_cast<std::uint32_t>(*remap));
        slots=0;
        for (unsigned i=0;i<count;++i) slots=std::max(slots,1+slot_for(i));
        if (slots>count || (*remap<table+width*slots && *remap+stride*count>table)) return {};
    }
    if (!readable(table,width*slots)) return {};
    auto overlaps_data=[&](std::int64_t begin,std::int64_t limit) {
        return (begin<table+width*slots && table<limit) ||
               (remap && begin<*remap+stride*count && *remap<limit);
    };
    const auto bytes=image.at(static_cast<std::uint32_t>(table));
    // Require the direct guard destination in slot zero. If the interval
    // begins at one, slot zero must also duplicate the first live slot.
    if (first_target && (count<3 || table_delta(bytes.data(),4,true)!=std::int64_t(*first_target)-origin ||
                         (computed->guarded_nonzero && std::memcmp(bytes.data(),bytes.data()+4,4)))) return {};
    // An arm, like the default, can resume an outer loop after the
    // invariant LEA but before the selector is computed. Check every
    // such entry against one instruction stream. Then prove the same
    // base and the complete selector at the load with all back edges.
    bool retry_arms=false;
    if (first<selector_begin && selector_begin-start<=switch_entry_window && selector_begin<v.ip &&
        view!=SwitchView::Local && relative32 && width==4 && same_base && !remap && !computed &&
        guard>=0 && otherwise && nonvolatile_gpr(base,image.sysv_abi()) && !image.go_code(v.ip)) {
        std::bitset<switch_entry_window> entries;
        for (unsigned i=0;i<count;++i) {
            const auto dest=origin+table_delta(bytes.data()+4*i,4,true);
            if (dest>first && dest<selector_begin && !(retry_default && dest==*otherwise))
                entries.set(static_cast<unsigned>(dest-start));
        }
        if (entries.any()) {
            const auto lea=entry_base(image,start,selector_begin,base,0,&entries);
            if (!lea || lea->ip!=first || entries.any()) return {};
            retry_arms=true;
        }
    }
    SwitchTable out{selector_ip,otherwise,first,std::move(selector),{}};
    out.prefix=prefix;
    out.table_load=v.ip;
    out.remap_load=remap ? bound_ip : 0;
    out.subscript=ZydisRegisterGetId(selector_reg);
    out.partial_paths=out.prefix || needs_base_proof || needs_bound_proof || shared_origin.has_value() ||
        retry_default || retry_arms || inherited_table;
    if (inherited_table || (closing && pointers && guard<0 && !fixed && !remap && count<256))
        out.loop=SwitchTable::Loop{bound_ip,bound_ip,static_cast<std::uint32_t>(*table_base),
            static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),static_cast<unsigned>(ZydisRegisterGetId(selector_base))};
    // For a nonlocal selector, check both the base and the whole
    // index again after adding back edges from the newly found arms.
    if (shared_origin && view==SwitchView::Cases)
        out.loop=SwitchTable::Loop{computed ? bound_ip : selector_begin,bound_ip,*shared_origin,
            static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),static_cast<unsigned>(ZydisRegisterGetId(base))};
    // An alternate path can skip an image-base LEA while still
    // executing the entire selector proof. Recheck its value at the
    // first read and require the very same definition for both tables.
    if (view==SwitchView::Cases && remap && !shared_origin && !computed && rva_table && otherwise &&
        first<selector_begin && same_base && selector_base==base && writer(w,load,base)==base_write &&
        (base_write<0 || (local_address(base_write) && w[base_write].ip==first)) &&
        *table_base>=0 && *table_base<image.pe.image_size && *table_base+w[selector_load].b.mem.disp.value==*remap)
        out.loop=SwitchTable::Loop{selector_begin,bound_ip,static_cast<std::uint32_t>(*table_base),
            static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),static_cast<unsigned>(ZydisRegisterGetId(base))};
    const bool hoisted=needs_base_proof || (first<selector_begin && selector_begin<v.ip);
    // The RVA load may overwrite its own image register. In that case
    // a second LEA supplies the origin to ADD. Entries at the guard
    // must still reach the load with the original image address.
    if (view==SwitchView::Cases && hoisted && !same_base && !remap && !computed && rva_table &&
        otherwise && base!=mem.mem.base && *table_base==0 && *anchor==0 &&
        (base_write<0 || (local_address(base_write) && w[base_write].ip==first)) &&
        writer(w,add,base)>load && local_address(writer(w,add,base)))
        out.loop=SwitchTable::Loop{checked_rva ? v.ip : selector_begin,v.ip,0,
            static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),static_cast<unsigned>(ZydisRegisterGetId(mem.mem.base))};
    // A retry can enter at the comparison or the sign extension.
    // Recheck the whole index and the image base at the first read.
    if (view==SwitchView::Cases && !out.loop && remap && !computed && rva_table && otherwise &&
        same_base && selector_base==base && writer(w,load,base)==base_write &&
        local_address(base_write) && *table_base==0 && w[selector_load].b.mem.disp.value==*remap) {
        const auto ext=writer(w,selector_load,selector_reg);
        if (checked_rva)
            out.loop=SwitchTable::Loop{bound_ip,bound_ip,0,static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),
                static_cast<unsigned>(ZydisRegisterGetId(base))};
        else if (ext>guard && w[ext].m==ZYDIS_MNEMONIC_MOVSXD && reg(w[ext].b,32) &&
            parent(w[ext].b.reg.value)==selector_reg)
            out.loop=SwitchTable::Loop{w[ext].ip,bound_ip,0,static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),
                static_cast<unsigned>(ZydisRegisterGetId(base)),true};
    }
    // A hoisted PE image base can also survive a retry that enters
    // at the sign extension. Verify both the resulting full register
    // and the image address at the actual read on every path.
    if (view==SwitchView::Cases && selector_copy && !computed &&
        (!hoisted || (rva_table && otherwise && *anchor==0)))
        out.loop=SwitchTable::Loop{selector_copy,v.ip,static_cast<std::uint32_t>(*anchor),
            static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),static_cast<unsigned>(ZydisRegisterGetId(base)),true};
    else if ((view==SwitchView::Cases || retry_default || separate || carried || incoming || scheduled_bound) &&
        width==4 && !remap && same_base && (computed || same_selector || hoisted))
        out.loop=SwitchTable::Loop{hoisted && !computed && !same_selector ? selector_begin : v.ip,v.ip,
            static_cast<std::uint32_t>(*anchor),
            static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),static_cast<unsigned>(ZydisRegisterGetId(base))};
    if (retry_arms)
        out.loop=SwitchTable::Loop{v.ip,v.ip,static_cast<std::uint32_t>(*anchor),
            static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),static_cast<unsigned>(ZydisRegisterGetId(base))};
    if (view==SwitchView::Cases && fixed && !remap && (computed || same_selector))
        out.loop=SwitchTable::Loop{v.ip,v.ip,0,static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),fixed_switch_base};
    // Keep the physical slot order until the loop proof is complete.
    // Sorting the destinations first would lose the selector associated
    // with each arm, especially when several slots share one destination.
    if (through_cfg || (!out.loop && !remap && !fixed && otherwise &&
            (pointers || (relative32 && !same_base)))) {
        if (*table_base<0 || *table_base>=image.pe.image_size || *anchor<0 || *anchor>=image.pe.image_size)
            return {};
        out.loop=SwitchTable::Loop{bound_ip,bound_ip,static_cast<std::uint32_t>(*table_base),
            static_cast<unsigned>(ZydisRegisterGetId(selector_reg)),static_cast<unsigned>(ZydisRegisterGetId(selector_base))};
        if (!pointers) {
            out.loop->sum=w[add].ip;
            out.loop->origin=static_cast<std::uint32_t>(*anchor);
            out.loop->origin_reg=ZydisRegisterGetId(base);
        }
        if (through_cfg) out.partial_paths=true;
    }
    const bool verify_slots=computed && !needs_bound_proof && !through_cfg;
    // A copied selector can require a second table to close every path.
    // Preserve slot order even when the first bound was only a probe.
    const bool copied_loop=view==SwitchView::Destinations && separate && relative32 && !image.symbols &&
                           out.loop && count<=1024 && end-start<=65536;
    const bool ordered=view==SwitchView::Cases || verify_slots || retry_default || retry_arms ||
        carried || copied_loop || inherited_table;
    if (ordered) out.targets.reserve(count);
    std::vector<std::uint32_t> starts;
    starts.reserve(std::min(count,256u));
    std::array<std::uint32_t,64> recent;
    recent.fill(UINT32_MAX);
    unsigned groups=0;
    FunctionRegions regions{image,{start,end},true};
    // A state machine may first enter with a constant, then produce a
    // wider set of states on case back edges. Read only the proven prefix
    // at each round. Recheck every target against the enlarged data range.
    for (unsigned done=0,round=0;;++round) {
        for (unsigned i=done;i<count;++i) {
            auto delta=table_delta(bytes.data()+width*slot_for(i),width,signed_delta);
            if (pointers) {
                auto rva=image.from_va(static_cast<std::uint64_t>(delta));
                if (image.is_elf()) {
                    const auto slot=elf_loaded_pointer(image,static_cast<std::uint32_t>(table)+8*slot_for(i));
                    if (!slot || !slot->relro || !slot->target) return {};
                    rva=slot->target;
                }
                if (!rva || !*rva) {
                    // A mask bounds the opcode, not the length of a pointer
                    // array. Only retain a shorter run as conditional slots.
                    // A later local label could mean a hole in a larger table.
                    if (fixed || guard>=0 || remap || computed || width!=8 ||
                        selector_begin>=v.ip || *table_base<0 || *table_base>=image.pe.image_size) return {};
                    if (prior_slots && prior_slots->pointer_slots!=i) return {};
                    const auto checked=prior_slots && prior_slots->masked_extent>=count ?
                        count : xref::relocated_pointer_run(image,static_cast<std::uint32_t>(table),i,count);
                    if (!checked) return {};
                    for (unsigned j=i+1;j<count;++j) {
                        const auto later=image.from_va(xref::load_word<std::uint64_t>(bytes.data()+8*j));
                        if (later && *later>=start && *later<end) return {};
                    }
                    // The suffix is not a case list. Its immutable words
                    // can still exclude a return into this function. Keep
                    // the full checked extent for the final mask proof.
                    if (view==SwitchView::Cases && !image.sysv_abi() && !image.is_elf() &&
                        checked==count && !image.symbols)
                        out.masked_extent=count;
                    slots=count=i;
                    out.prefix=out.partial_paths=true;
                    out.loop=SwitchTable::Loop{selector_begin,v.ip,static_cast<std::uint32_t>(*table_base),
                        static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),
                        static_cast<unsigned>(ZydisRegisterGetId(mem.mem.base))};
                    break;
                }
                delta=*rva;
            }
            // Validate before addition, since a full-width offset can overflow.
            if (delta < -origin || delta>=image.pe.image_size-origin) return {};
            const auto dest=origin+delta;
            // Sparse cases often retry at the same loop header as the
            // out-of-range arm. That label already passed entry_base().
            // A repeated table may also enter its own local selector
            // from the first instruction, never past that instruction.
            if (overlaps_data(dest,dest+1) || (dest>=first && dest<after &&
                !(retry_default && dest==*otherwise) && !(retry_arms && dest>first && dest<selector_begin) &&
                !((prior_slots || inherited_table) && dest==first && first<v.ip))) return {};
            const auto ip=static_cast<std::uint32_t>(dest);
            if (view==SwitchView::Cases && !inputs) {
                if (!i || out.targets.back()!=ip) {
                    if (groups && !(groups%8)) out.case_pages.push_back(i);
                    ++groups;
                }
            }
            if (ordered) out.targets.push_back(ip);
            auto &cached=recent[(ip^(ip>>7))%recent.size()];
            if (cached!=ip) { cached=ip; starts.push_back(ip); }
        }
        if (!std::is_sorted(starts.begin(),starts.end())) std::sort(starts.begin(),starts.end());
        starts.erase(std::unique(starts.begin(),starts.end()),starts.end());
        out.distinct_targets=static_cast<unsigned>(starts.size());
        if (image.is_elf() && !round && !starts.empty() && (starts.front()<start || starts.back()>=end)) {
            if (const auto main=primary_elf_frame(image,start,end)) regions.pieces.push_back(*main);
        }
        // A local default can be a single JMP to the shared cold block.
        // Record only that explicit edge, never a range of nearby labels.
        auto cold=otherwise;
        if ((relative32 || pointers) && cold && *cold>=start && *cold<end && (starts.front()<start || starts.back()>=end)) {
            ZydisDecodedInstruction branch;
            if (intel_decoder().read(image.at(*cold,true),branch,nullptr) &&
                branch.mnemonic==ZYDIS_MNEMONIC_JMP && branch.raw.imm[0].is_relative && branch.length<=end-*cold) {
                const auto target=std::int64_t(*cold)+branch.length+branch.raw.imm[0].value.s;
                if (target>=0 && target<image.pe.image_size) cold=static_cast<std::uint32_t>(target);
            }
        }
        std::optional<FunctionRegions::Span> linked;
        bool local=false;
        std::uint64_t last_end=0;
        for (auto ip:starts) {
            if (ip<last_end) return {};
            auto span=regions.locate(ip,true);
            if (!span.second) {
                // GCC can split a default or a cold case into an independent
                // unwind range. Keep the exact outgoing edge. Do not merge the
                // foreign function into this one or decode any intervening gap.
                if ((!relative32 && !pointers) || !cold || image.function_range(v.ip)!=regions.initial) return {};
                const auto remote=image.runtime_piece(ip);
                if (ip!=*cold) {
                    if (!remote) return {};
                    const FunctionRegions::Span piece{remote->begin,remote->end};
                    const bool same_default=*cold>=piece.first && *cold<piece.second;
                    if (pointers && image.is_elf()) {
                        // Only the outgoing edge belongs to this walk.
                        // An unrelated array of callbacks is not a switch
                        // in a split body just because it contains code VAs.
                        if (!linked) {
                            if (!same_default && !connects(image,regions.initial,piece,otherwise) &&
                                !connects(image,piece,regions.initial,ip)) return {};
                            linked=piece;
                        } else if (*linked!=piece) return {};
                    } else if (remote->begin!=ip || remote->entry!=ip || !same_default) {
                        if (!relative32 || image.symbols) return {};
                        if (!linked) {
                            if (!cold_cases(image,regions.initial,*remote,v.ip,*cold,starts)) return {};
                            linked=piece;
                        } else if (*linked!=piece) return {};
                    }
                }
                span={ip,remote ? remote->end : image.pe.image_size};
            } else local=true;
            ZydisDecodedInstruction ins;
            const auto code=image.at(ip,true);
            if (!intel_decoder().read(code.first(std::min<std::size_t>(code.size(),span.second-ip)),ins,nullptr)) return {};
            last_end=std::uint64_t(ip)+ins.length;
            if (overlaps_data(ip,last_end) || (ip<first && last_end>first) ||
                (ip<start && last_end>start)) return {};
        }
        if (pointers && !local) return {};
        if (!verify_slots) break;
        if (view==SwitchView::Local) return {};
        const auto closed=bounds(out.targets,false,stack_reader);
        // All incoming paths before the first dispatch already agreed on
        // the table. A back edge may reload the saved selector across a
        // possible alias. Retain only the initial paths in the local view.
        // Full closure and reverse jump edges never use the spill trial.
        if (!closed && !computed->partial && separate && !paired && !first_target && stack_reader<0 && relative32 &&
            possible_spill_loop(image,start,end,w[jump].ip,out,known)) {
            out.partial_paths=true;
            break;
        }
        if (!closed || closed->base!=computed->base) return {};
        // A detached load can receive a few constants from different
        // arms. Their maximum is not a dense switch extent. Let the
        // incoming-path resolver retain the original index of each arm.
        if (detached && !remap && !closed->partial && closed->sparse) return {};
        if (first_target) {
            if (closed->maximum+1!=count) return {};
            if (computed->guarded_nonzero) {
                if (!closed->guarded_nonzero || closed->taken_entry!=computed->taken_entry) return {};
            } else if (!closed->dense || (closed->partial && view==SwitchView::Destinations)) return {};
        } else if (narrow_copy && !closed->dense) return {};
        if (stack_reader>=0 && (closed->partial || !closed->dense)) return {};
        if ((incoming || split_field) && (!closed->dense || (closed->partial && !incoming))) return {};
        if (closed->partial && (split_guard || split_load || masked_loop || (remap && !shared_origin) || (!same_base && !fixed))) return {};
        if (proposed && *proposed && closed->maximum!=computed->maximum) return {};
        if (closed->maximum<count) {
            out.partial_paths=closed->partial;
            break;
        }
        // Small state machines can expose just one new row per pass.
        // Beyond six passes cap the cumulative function spans and stop
        // at 32 walks even for a tiny body. No unverified row is emitted.
        if (!state_loop || round>=31 || (round>=5 && std::uint64_t(round+2)*(end-start)>32*1024) ||
            closed->maximum>255 ||
            (reload && closed->maximum>=index.mask)) return {};
        done=count;
        count=slots=closed->maximum+1;
        if (!readable(table,width*slots)) return {};
    }
    if (!remap) {
        out.backing=static_cast<std::uint32_t>(table);
        out.backing_bytes=width*slots;
    }
    if (pointers) {
        if (!fixed && guard<0 && count==256) return {};
        out.pointer_base=static_cast<std::uint32_t>(table);
        out.pointer_slots=slots;
    }
    // Sibling dispatches can provide the missing edges. Check all
    // their table reads together before publishing a count.
    if ((incoming || scheduled_bound || retry_arms) && out.partial_paths && !closing) {
        if (!out.loop || !closed_switch_loop(image,start,w[jump].ip,out,facts)) return {};
        out.partial_paths=false;
    }
    if (view==SwitchView::Destinations && through_cfg) out.roots_only=true;
    if (view==SwitchView::Destinations && !labels_only && !retry_arms &&
        (retry_default || carried || inherited_table || (copied_loop && out.possible()))) {
        // Check every case back edge before publishing a reverse edge.
        // The index keeps distinct targets, so do this before deduplication.
        if (closed_switch_loop(image,start,w[jump].ip,out,facts)) out.partial_paths=false;
        else {
            if (retry_default) return {};
            out.roots_only=true;
        }
    }
    // A relocated prefix or a copied selector on a subset of paths
    // establishes local labels but no unconditional reverse jump edge.
    if (view==SwitchView::Destinations && !fixed && (out.prefix || (separate && out.possible())))
        out.roots_only=true;
    // With multiple possible bases only the actual case instructions
    // are independent evidence. Keep the transfer unresolved.
    if (labels_only) {
        if (out.distinct_targets<2 || !out.other_local.empty()) return {};
        out.roots_only=out.partial_paths=out.prefix=true;
        out.masked_extent=0;
        out.loop.reset();
    }
    if (out.roots_only && (starts.empty() || starts.front()<start || starts.back()>=end)) return {};
    if (view!=SwitchView::Cases) out.targets=std::move(starts);
    else if (!inputs || out.distinct_targets<=256) group_aliases(out,starts,inputs);
    out.case_order=view==SwitchView::Cases && !inputs && !closing;
    return out;
}
} // namespace

// A conflicting decode *after* dispatch cannot invalidate the bytes of a
// disjoint immutable table or the instructions computing its selector. This
// permits listing the table only. The containing graph remains overlapping,
// so neither a call proof nor a dataflow pass may assume a unique stream.
bool keep_closed_dispatch(const Image &image,const std::map<std::uint32_t,SwitchTable> &tables,
                          std::span<const FlowInstruction> ops,std::span<const std::uint32_t> overlaps) {
    if (tables.empty() || ops.empty() || overlaps.empty()) return false;
    const auto find=[&](std::uint32_t pc) {return std::ranges::lower_bound(ops,pc,{},&FlowInstruction::ip);};
    const auto conflicting=[&](std::uint32_t pc) {return std::ranges::binary_search(overlaps,pc);};
    const auto skips=[&](std::uint32_t pc) {
        const auto t=tables.lower_bound(pc);
        return t!=tables.end() && pc>t->second.proof_start;
    };
    for (const auto &op:ops) {
        if (op.flow==Flow::IndirectJump && !tables.contains(op.ip)) return false;
        if ((op.flow==Flow::Conditional || op.flow==Flow::Jump || op.flow==Flow::Call) &&
            op.target!=UINT32_MAX && skips(op.target)) return false;
    }
    std::uint64_t last=0;
    for (const auto &[jump,table]:tables) {
        if (table.prefix || table.roots_only || table.possible() || !table.other_local.empty() ||
            !table.distinct_targets || !table.backing_bytes || !table.table_load ||
            table.proof_start<last || table.table_load<table.proof_start || table.table_load>jump ||
            !image.readonly_section(table.backing,table.backing_bytes)) return false;
        auto pc=std::uint64_t(table.proof_start);
        for (auto op=find(table.proof_start);; ++op) {
            if (op==ops.end() || op->ip!=pc || !op->length || op->ip>jump) return false;
            pc+=op->length;
            if (op->ip==jump) {
                if (op->flow!=Flow::IndirectJump) return false;
                break;
            }
            if (op->stops()) return false;
        }
        last=pc;
        const auto conflict=std::ranges::lower_bound(overlaps,table.proof_start);
        if (conflict!=overlaps.end() && *conflict<pc) return false;
        const auto known=[&](std::uint32_t target) {
            const auto start=find(target);
            return start!=ops.end() && start->ip==target && !conflicting(target) && !skips(target);
        };
        bool complete=!table.otherwise || known(*table.otherwise);
        table.each_transfer([&](std::uint32_t target,unsigned) {complete=complete && known(target);});
        if (!complete) return false;
    }
    return true;
}

unsigned relative_preview_slots(const Image &image,std::uint32_t after,std::uint32_t end,
                                std::uint32_t table,unsigned count) {
    const auto local=local_preview_slots(image,after,end,table,count);
    return partition_labels(image,after,end,table,separate_function_table(image,end,table,local));
}

void SwitchTable::append_pointer_targets(std::string &out) const {
    if (!pointer_slots || !distinct_targets) return;
    out+=possible() ? " -> possible " : " -> ";
    std::array<std::uint32_t,8> unique;
    if (distinct_targets>unique.size()) {
        out+=std::to_string(distinct_targets)+" targets";
        return;
    }
    unsigned n=0;
    each_transfer([&](auto dest,unsigned) {
        if (n<unique.size() && std::find(unique.begin(),unique.begin()+n,dest)==unique.begin()+n)
            unique[n++]=dest;
    });
    std::sort(unique.begin(),unique.begin()+n);
    for (unsigned i=0;i<n;++i) {
        if (i) out+=", ";
        out+="+0x"+hex_rva(unique[i]);
    }
}

std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> ips,
                                       std::uint32_t start, std::uint32_t end, SwitchView view,
                                       const std::map<std::uint32_t,SwitchTable> *known,SwitchFacts *facts) {
    std::array<Instruction,std::tuple_size_v<SwitchSequence>> decoded;
    if (ips.empty() || ips.size()>decoded.size()) return {};
    unsigned first=static_cast<unsigned>(ips.size());
    bool guard=false,extended=false,scheduled_update=false,pushed_constant=false;
    unsigned independent=0;
    std::optional<SwitchTable> provisional;
    std::vector<BoundQuery> queries;
    auto prove=[&](Window window) {
        bool proposed=false;
        auto result=resolve(image,window,start,end,view,known,queries,&proposed,scheduled_update,facts);
        if (!result && proposed) result=resolve(image,window,start,end,view,known,queries,nullptr,scheduled_update,facts);
        // A maximum for a locally constructed constant, even one
        // outside this suffix, does not make lower slots reachable.
        // Delegate the actual inputs and joins to transfer analysis.
        if (result && !result->remap_load && result->subscript<16 && result->targets.size()>1) {
            const auto load=std::find_if(window.begin(),window.end(),[&](const auto &v) {
                return v.ip==result->table_load;
            });
            if (load!=window.end()) {
                const auto &op=load->m==ZYDIS_MNEMONIC_JMP ? load->a : load->b;
                if (((load->m==ZYDIS_MNEMONIC_MOVSXD && indexed_load(*load)) ||
                     pointer_load(load->address_width,op)) &&
                    xref::TransferPaths::literal_index(image,ips.first(ips.size()-(window.end()-load)+1),
                                                       op.mem.index) &&
                    !bypasses_index(image,{start,end},*result,ips.front(),load->ip)) result.reset();
            }
        }
        return result;
    };
    while (first) {
        const auto i=first-1, ip=ips[i];
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (ip<start || ip>=end || !intel_decoder().read(image.at(ip,true),ins,ops) || ins.length>end-ip) break;
        // Make the implicit destination visible to writer(). A high-half
        // sign fill clobbers DX/EDX/RDX, but never copies the accumulator.
        if (const auto ext=accumulator_extension(ins.mnemonic); ext.source!=ZYDIS_REGISTER_NONE) {
            ops[0].type=ops[1].type=ZYDIS_OPERAND_TYPE_REGISTER;
            ops[0].actions=ZYDIS_OPERAND_ACTION_WRITE;
            ops[1].actions=ZYDIS_OPERAND_ACTION_READ;
            ops[0].reg.value=ext.destination;
            ops[0].size=ins.operand_width;
            ops[1].reg.value=ext.source;
            ops[1].size=ext.high ? ins.operand_width : static_cast<ZyanU16>(ins.operand_width/2);
            if (!ext.high) ins.mnemonic=ins.operand_width==64 ? ZYDIS_MNEMONIC_MOVSXD : ZYDIS_MNEMONIC_MOVSX;
        }
        const auto double_shift=ins.mnemonic==ZYDIS_MNEMONIC_SHRD && (reg(ops[0],32) || reg(ops[0],64)) &&
            ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ?
            static_cast<unsigned>(ops[2].imm.value.u)&(ops[0].size-1) : 0u;
        if (i+1==ips.size()) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                (!reg(ops[0],64) && !pointer_load(ins.address_width,ops[0]) &&
                 !(ops[0].size==64 && (frame_slot(ops[0],ins.address_width) ||
                    simple_memory(ins.address_width,ops[0]))))) return {};
        } else {
            // A loop-exit test before the range guard can separate a
            // hoisted LEA or a zero-extending write from the dispatch.
            // Only follow its fall-through and retain alternate-entry checks.
            const auto m=ins.mnemonic;
            // A size-optimized constant assignment can sit between the
            // completed address calculation and a register jump. Keep the
            // pair out of ordinary bound proofs and stack reasoning.
            if (m==ZYDIS_MNEMONIC_POP && i && i+2==ips.size() && ip+ins.length==ips[i+1] &&
                reg(ops[0],64) && ops[0].reg.value!=ZYDIS_REGISTER_RSP && reg(decoded[i+1].a,64) &&
                ops[0].reg.value!=decoded[i+1].a.reg.value && ips[i-1]>=start && ips[i-1]<ip &&
                view!=SwitchView::Inputs && view!=SwitchView::Local) {
                const auto bytes=image.at(ips[i-1],true);
                const auto length=ip-ips[i-1];
                if (bytes.size()>=length && ((length==2 && bytes[0]==0x6a) || (length==5 && bytes[0]==0x68))) {
                    decoded[i]={ip,m,ins.length,ins.address_width,ops[0],ops[1]};
                    decoded[i-1]={ips[i-1],ZYDIS_MNEMONIC_PUSH,length,64,{},{}};
                    first=i-1;
                    pushed_constant=true;
                    continue;
                }
            }
            if (pushed_constant && !modeled(m)) break;
            const bool signed_split=guard && m==ZYDIS_MNEMONIC_JNLE && upper_guard(decoded[i+1].m);
            // A 32-bit CMOVcc clears the high half on *both* outcomes.
        // Keep it as a new opaque definition before the guard. It
        // is not a copy of either source, nor a range proof by itself.
        const bool select32=ins.meta.category==ZYDIS_CATEGORY_CMOV && reg(ops[0],32) &&
            gpr_number(ops[0].reg.value)>=0 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY;
        const bool earlier=signed_split || (guard && (select32 || before_guard(m,ops) || range_branch(m)));
            // A separate equality test may split two consumers of an
            // already masked selector. Only follow the fall-through here.
            // The taken side needs a proof over its actual predecessors.
            const bool split=!guard && (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ);
            // Retain conditional selector writes in the proof window.
            // Truncating it at a CMOV makes the next LEA look detached
            // and a mere upper bound look like a dense set of cases.
            const bool counter=(m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) && reg(ops[0],32);
            // Keep a byte or word clear as a partial write to the
            // enclosing register. It never proves zero high bits.
            const bool update=!guard && reg(decoded[ips.size()-1].a,64) && (counter ||
                (m==ZYDIS_MNEMONIC_XOR && reg(ops[0]) &&
                 reg(ops[1]) && ops[0].reg.value==ops[1].reg.value));
            const bool scheduled=update || (!guard && (scheduled_write(ins,ops) || ins.meta.category==ZYDIS_CATEGORY_CMOV));
            const bool packed=!guard && reg(ops[0]) && ops[0].size>=32 &&
                (double_shift || (m==ZYDIS_MNEMONIC_OR && reg(ops[1])) ||
                 (m==ZYDIS_MNEMONIC_XOR && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE));
            const bool pushed=m==ZYDIS_MNEMONIC_PUSH && reg(ops[0],64) &&
                              decoded[ips.size()-1].a.type==ZYDIS_OPERAND_TYPE_MEMORY;
            if (ip+ins.length!=ips[i+1] || (!modeled(m) && !earlier && !packed && !scheduled && !split && !pushed)) break;
            if (update && !scheduled_update) {
                // An independent mask or incoming edge in the suffix
                // may already supply a table. Never replace it with a
                // smaller table from an unrelated preceding comparison.
                auto prior=prove(Window{decoded.data()+first,ips.size()-first});
                if (provisional && (!prior || prior->partial_paths)) return provisional;
                if (prior) {
                    if (!counter) return prior;
                    // A truncated suffix may see only a maximum for a
                    // constant built with INC / DEC. Let transfer analysis
                    // check the exact slot and any other incoming paths.
                    const Window tail{decoded.data()+first,ips.size()-first};
                    if (const auto form=dispatch(tail,static_cast<int>(tail.size())-1);
                        form && !form->pointers && tail[form->load].m==ZYDIS_MNEMONIC_MOVSXD &&
                        xref::TransferPaths::literal_index(image,ips.first(first+form->load+1),
                                                          tail[form->load].b.mem.index))
                        return {};
                    // A counter update preserves a preceding range check
                    // on a different register. Keep looking for its default.
                    provisional=std::move(prior);
                }
                scheduled_update=true;
            }
            // Prefer the shorter proof. Pulling unrelated producers past a
            // prior branch can otherwise create a spurious alternate entry.
            // A suffix starting at the second JA would appear to be a
            // detached proof and hide the first JA's real default edge.
            const bool repeated=signed_split || (earlier && upper_guard(m) && decoded[i+1].m==m);
            if ((earlier || packed) && !extended && !repeated) {
                const Window local{decoded.data()+first,ips.size()-first};
                // INC/DEC of the compared dword itself clears the high
                // half. Include the producer before resorting to a walk
                // over the whole function for the truncated suffix.
                if (counter && view==SwitchView::Destinations && !image.symbols && local.size()>=3 &&
                    local.front().m==ZYDIS_MNEMONIC_CMP && reg(local.front().a,32) &&
                    local.front().a.reg.value==ops[0].reg.value && upper_guard(local[1].m) && !image.go_code(ip)) {
                    decoded[i]={ip,m,ins.length,ins.address_width,ops[0],ops[1]};
                    auto complete=prove(Window{decoded.data()+i,ips.size()-i});
                    if (complete && complete->proof_start==ip && complete->compare==local.front().ip &&
                        !complete->possible() && !complete->roots_only && complete->otherwise)
                        return complete;
                }
                auto local_proof=prove(local);
                if (local_proof && (!provisional || !local_proof->partial_paths))
                    provisional=std::move(local_proof);
                // A preceding write can establish the full-width selector
                // locally, without depending on a tentative incoming path.
                if (provisional && !provisional->partial_paths) return provisional;
                extended=true;
            }
        }
        if (range_branch(ins.mnemonic) && !guard) {
            guard=true;
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JNBE) independent=i+1;
        }
        decoded[i]={ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1],double_shift};
        first=i;
    }
    const Window sequence{decoded.data(),ips.size()};
    const auto local=sequence.subspan(first);
    if (local.empty()) return {};
    const ConditionalSlots fallback{image,local,ips,{start,end},view,known};
    if (pushed_constant) return fallback.relative();
    if (frame_slot(local.back().a,local.back().address_width) &&
        address_definition(local,static_cast<int>(local.size())-1,local.back().a)<0) {
        if (view==SwitchView::Local || view==SwitchView::Inputs ||
            (!known && view!=SwitchView::Destinations) || !spilled_jump(local,decoded[ips.size()-1].a)) return {};
        return fallback.relative();
    }
    auto result=prove(local);
    if (provisional && (!result || result->partial_paths)) return provisional;
    // An unrelated earlier branch must not hide a selector bounded by
    // its own zero-extension or mask. Retry only the straight-line suffix,
    // without assigning the unrelated branch as the switch default.
    if (!result && independent && ips.size()-independent>=5)
        result=prove(sequence.subspan(independent));
    if (result || view==SwitchView::Local || view==SwitchView::Inputs) return result;
    return reg(local.back().a,64) ? fallback.relative() : fallback.pointers();
}
} // namespace dfa::native
