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
    unsigned abi:1=0;
    int off:28=0;
    static constexpr int unknown=-(1<<21);
    DispatchValue add(std::int64_t delta) const {
        if (kind!=Pointer && kind!=Object) return {};
        if (off==unknown || delta < -(1<<20)-std::int64_t(off) || delta>(1<<20)-std::int64_t(off))
            return {id,kind,abi,unknown};
        return {id,kind,abi,static_cast<int>(off+delta)};
    }
};
using DispatchPair=std::array<DispatchValue,2>;
using DispatchRegisters=std::array<DispatchValue,48>;
inline DispatchRegisters dispatch_inputs() {
    DispatchRegisters result{};
    for (auto i:win64_abi.gprs) result[i]={i,DispatchValue::Pointer};
    return result;
}

template<class Value=DispatchValue>
struct DispatchStep {
    using Pair=std::array<Value,2>;
    using Operand=ZydisDecodedOperand;
    const Image &image;
    std::uint32_t ip;
    const ZydisDecodedInstruction &ins;
    const Operand *v;
    std::array<Value,48> &regs;

    Value address(const Operand &op,Value absolute={}) const {
        if (ins.address_width!=64 || op.mem.index!=ZYDIS_REGISTER_NONE ||
            op.mem.segment==ZYDIS_REGISTER_FS || op.mem.segment==ZYDIS_REGISTER_GS) return {};
        const auto i=callback_register(op.mem.base);
        return i<16 ? regs[i].add(op.mem.disp.value) : absolute;
    }
    // A derived pointer can still invalidate a slot after its precise
    // offset is lost. An ambiguous pair cannot identify either owner.
    DispatchValue relative(const Operand &op,DispatchValue::Kind kind) const {
        const auto at=address(op);
        if (at.kind==kind) return at;
        std::uint32_t id=0;
        for (auto r:{op.mem.base,op.mem.index}) {
            const auto i=callback_register(r);
            if (i<16 && regs[i].kind==kind)
                id=(id && id!=regs[i].id) ? UINT32_MAX : regs[i].id;
        }
        return id ? DispatchValue{id,kind,0,DispatchValue::unknown} : DispatchValue{};
    }
    Pair read(const Operand &op,auto &load) const {
        if (op.size!=64 && op.size!=128 && op.size!=256) return {};
        if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) return load(op,static_address(image,ip,ins,op));
        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto i=callback_register(op.reg.value);
        if (i>=regs.size()) return {};
        return {regs[i],i>=16 && op.size>=128 ? regs[i+1] : Value{}};
    }
    Value adjusted() const {
        const auto m=ins.mnemonic;
        if ((m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB) || ins.operand_count_visible!=2 ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size!=64 ||
            v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        const auto i=callback_register(v[0].reg.value);
        const auto n=v[1].imm.value.s;
        if (i>=16 || n<INT32_MIN || n>INT32_MAX) return {};
        return regs[i].add(m==ZYDIS_MNEMONIC_ADD ? n : -n);
    }

    // Read both lanes before any clobber. A load may have a fresh
    // identity, so fetch each source operand only once.
    void apply(auto &load,auto store,Value first={}) {
        if (resets_callback_lanes(ins.mnemonic)) std::fill(regs.begin()+16,regs.end(),Value{});
        Pair value{first};
        if (ins.operand_count_visible==2 && (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_LEA))
            value[0]=read(v[1],load)[0];
        else if (ins.operand_count_visible && v[0].size<=256) {
            unsigned prior=UINT32_MAX;
            Pair pair;
            for (unsigned i=0;i<2;++i) if (const auto from=callback_lane(ins,i)) {
                if (from->operand!=prior) pair=read(lane_operand(v,*from),load);
                prior=from->operand;
                value[i]=pair[from->lane];
            }
        }
        // Effective addresses and both qwords refer to the pre-state,
        // including instructions with an implicit register destination.
        for (unsigned j=0;j<ins.operand_count;++j)
            if (v[j].type==ZYDIS_OPERAND_TYPE_MEMORY && (v[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                store(j,v[j],value);
        for (unsigned j=0;j<ins.operand_count;++j) {
            const auto &dst=v[j];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto i=callback_register(dst.reg.value);
            if (i>=regs.size()) continue;
            regs[i]=!j && dst.size>=64 ? value[0] : Value{};
            if (i>=16) regs[i+1]=!j && dst.size>=128 ? value[1] : Value{};
        }
    }
};

// Base zero addresses the image directly. An indexed or repeated
// store can invalidate a known base without establishing any qword.
// Keep the signed start until after checking overlap with the root.
struct DispatchStore {
    std::uint32_t base=0;
    std::int64_t start=0;
    unsigned bytes=0;
    DispatchPair lanes{};
    explicit operator bool() const {return base || start>0;}
    unsigned count() const {return std::min(2u,bytes/8);}
    bool overlaps(std::uint32_t object,std::int64_t slot) const {
        if (!*this || (object!=base && (!object || base!=UINT32_MAX))) return false;
        return !bytes || (start<slot+8 && slot<start+bytes);
    }
};
inline DispatchStore dispatch_store(const DispatchStep<> &op,DispatchValue::Kind kind,unsigned index,
                                    const ZydisDecodedOperand &dst,DispatchPair value) {
    const auto address=op.relative(dst,kind);
    const auto bytes=(op.ins.attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE))
        ? 0u : (dst.size+7u)/8;
    if (index || dst.actions!=ZYDIS_OPERAND_ACTION_WRITE) value={};
    if (address.kind==kind) {
        for (auto &v:value) v.abi|=address.abi;
        if (address.off==DispatchValue::unknown) return {address.id};
        return {address.id,address.off,bytes,value};
    }
    if (kind==DispatchValue::Object && op.ins.address_width==64)
        if (const auto at=static_address(op.image,op.ip,op.ins,dst)) return {0,*at,bytes,value};
    return {};
}
} // namespace dfa::native::xref
