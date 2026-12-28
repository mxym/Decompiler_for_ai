#include "native_call_path.hpp"
#include "native_conditions.hpp"
#include <bit>

namespace dfa::native {
WinCallPath::WinCallPath(const WinPathInputs &inputs) {
    for (unsigned i=0;i<regs.size();++i) regs[i]={0,i+1};
    for (unsigned i=0;i<4;++i)
        if (inputs.mask&(1u<<i)) regs[EntryReads::win[i]]=Value::literal(inputs.values[i]);
}

WinCallPath::Value WinCallPath::get(Reg r) const {
    const auto i=gpr_number(r);
    return i>=0 ? regs[i] : Value{};
}

WinCallPath::Value WinCallPath::Value::add(Value b,bool subtract) const {
    if (base==missing || b.base==missing) return {};
    if (subtract) {
        if (base==b.base) return literal(value-b.value);
        if (!b.base) return {value-b.value,base};
    } else if (!base || !b.base) return {value+b.value,base+b.base};
    return {};
}

std::optional<int> WinCallPath::displacement(Value v) {
    if (v.base!=stack) return {};
    const auto delta=std::bit_cast<std::int64_t>(v.value);
    if (delta<-(1<<25) || delta>(1<<25)) return {};
    return static_cast<int>(delta);
}

WinCallPath::Value WinCallPath::address(const Ins &ins,const Operand &operand) const {
    const auto &m=operand.mem;
    if (ins.address_width!=64 || m.base==ZYDIS_REGISTER_RIP ||
        m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS) return {};
    auto v=Value::literal(static_cast<U64>(m.disp.value));
    if (m.base!=ZYDIS_REGISTER_NONE) v=v.add(get(m.base));
    if (m.index!=ZYDIS_REGISTER_NONE) {
        auto index=get(m.index);
        if (m.scale!=1) {
            if (!index.known()) return {};
            index.value*=m.scale;
        }
        v=v.add(index);
    }
    return v;
}

WinCallPath::Value WinCallPath::definition(const Ins &ins,const Operand *v) const {
    const auto count=ins.operand_count_visible;
    if (!count || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size<32 ||
        !(v[0].actions&ZYDIS_OPERAND_ACTION_WRITE) || gpr_number(v[0].reg.value)<0) return {};
    const auto m=ins.mnemonic;
    if (v[0].size==64) {
        if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY)
            return address(ins,v[1]);
        if (count==2 && m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
            return get(v[1].reg.value);
        const auto old=get(v[0].reg.value);
        if (count==1 && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC))
            return old.add(Value::literal(1),m==ZYDIS_MNEMONIC_DEC);
        if (count==2 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
            Value b;
            if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) b=Value::literal(v[1].imm.value.u);
            else if (v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) b=get(v[1].reg.value);
            return old.add(b,m==ZYDIS_MNEMONIC_SUB);
        }
    }
    const auto facts=fixed_width::gpr_definition(ins,v,[&](Reg r,unsigned * =nullptr) {
        const auto val=get(r);
        return val.known() ? fixed_width::Facts::exact(val.value) : fixed_width::Facts{};
    });
    return facts.full() ? Value::literal(facts.value) : Value{};
}

void WinCallPath::compare(const Ins &ins,const Operand *v) {
    using namespace xref::conditions;
    const auto *f=ins.cpu_flags;
    if (f) flags=forget(flags,f->modified|f->set_0|f->set_1|f->undefined);
    const bool test=ins.mnemonic==ZYDIS_MNEMONIC_TEST;
    if ((!test && ins.mnemonic!=ZYDIS_MNEMONIC_CMP) || ins.operand_count_visible!=2 ||
        v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size<8 || v[0].size>64) return;
    const auto bits=v[0].size;
    const auto low=fixed_width::low(bits);
    auto x=get(v[0].reg.value);
    Value y;
    if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) y=Value::literal(v[1].imm.value.u);
    else if (v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) y=get(v[1].reg.value);
    if (x.base==missing || x.base!=y.base) return;
    const auto left=fixed_width::byte_shift(v[0].reg.value);
    const auto right=v[1].type==ZYDIS_OPERAND_TYPE_REGISTER ? fixed_width::byte_shift(v[1].reg.value) : 0;
    if (!x.base) {
        flags=known_flags(bits,(x.value>>left)&low,(y.value>>right)&low,test);
    } else if (!test && !left && !right) {
        // For the same unknown pointer only equality survives
        // arbitrary wraparound. Ordering and signs do not.
        flags=((x.value^y.value)&low) ? ~zf : zf;
    }
}

void WinCallPath::step(const Ins &ins,const Operand *v,int sp) {
    regs[4]={static_cast<U64>(sp),stack};
    memory=-1;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        if (v[i].type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (memory!=-1) {memory=-1;break;}
        memory=static_cast<int>(i);
        location=address(ins,v[i]);
    }
    compare(ins,v);
    const auto next=definition(ins,v);
    for (unsigned i=0;i<ins.operand_count;++i) {
        if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto id=gpr_number(v[i].reg.value);
        if (id<0) continue;
        regs[id]=!i && !(v[i].actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ? next : Value{};
    }
    const auto m=ins.mnemonic;
    if (next.known() && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
        m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND ||
        m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)) {
        using namespace xref::conditions;
        flags&=matching(ZYDIS_CPUFLAG_ZF,next.value ? 0 : ZYDIS_CPUFLAG_ZF);
    }
}

std::optional<bool> WinCallPath::branch(const Ins &ins) const {
    using namespace xref::conditions;
    if (!flag_branch(ins) || !flags) return {};
    const auto take=condition_set(ins.opcode&15u);
    if ((flags&take) && (flags&~take)) return {};
    return (flags&take)!=0;
}
} // namespace dfa::native
