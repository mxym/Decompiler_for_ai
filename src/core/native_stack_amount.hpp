#pragma once

#include "native_decode.hpp"
#include "native_value_bits.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <optional>
#include <span>

namespace dfa::native {

// A verified page walk establishes SP' = SP - size. If size
// and an index came from the same bounded value X, keep
//   size >= a*X + lo,  index <= b*X + hi
// to bound SP' + index*scale. A mask or narrowing that might
// wrap starts a fresh value. This small replay runs at probes only.
class ProbedAllocation {
    using Ins=ZydisDecodedInstruction;
    using Operand=ZydisDecodedOperand;
public:
    static constexpr unsigned stack_limit=1u<<20;
    struct Forward { unsigned from=0,to=0; };
private:
    struct Form {
        unsigned source=0,rate=0;
        int lo=0,hi=0;
        unsigned maximum=UINT32_MAX;
        bool known() const { return maximum<=stack_limit; }
        Form add(int delta,unsigned scale=1) const {
            if (!known() || !scale || scale>8 || rate>stack_limit/scale ||
                delta<0 || unsigned(delta)>stack_limit ||
                maximum>(stack_limit-unsigned(delta))/scale) return {};
            return {source,rate*scale,lo*int(scale)+delta,hi*int(scale)+delta,
                    maximum*scale+unsigned(delta)};
        }
        Form mask(std::uint64_t bits,unsigned fresh) const {
            if (!bits || !maximum) return {0,0,0,0,0};
            const auto lost=(bits&(0-bits))-1;
            if (known() && lost<=stack_limit &&
                !(fixed_width::low(std::bit_width(maximum))&~(bits|lost))) {
                auto value=*this;
                if (!(rate&lost)) {
                    value.lo&=~int(lost);
                    value.hi&=~int(lost);
                } else {
                    // All possible low bits are congruent to lo
                    // modulo gcd(rate,alignment).
                    const auto step=rate&(0u-rate);
                    const auto drop=unsigned(lost)+1-step+(unsigned(lo)&(step-1));
                    if (lo<int(drop)) return {fresh,1,0,0,maximum&~unsigned(lost)};
                    value.lo-=int(drop);
                }
                value.maximum&=~unsigned(lost);
                value.hi=std::min(value.hi,int(value.maximum));
                return value;
            }
            return bits<=stack_limit ? Form{fresh,1,0,0,unsigned(bits)} : Form{};
        }
    };
    struct Index { unsigned scale; int adjust; };
    std::array<Index,16> indices;
    unsigned live=0,bases=0,mirrors=0,minimum=0;
public:
    bool active() const { return bases || mirrors; }
    void changed_sp() { mirrors=0; }
    int begin_area() {
        bases=1u<<4;
        return int(minimum);
    }
    void reset() { live=bases=minimum=mirrors=0; }
    bool amount(int id) const { return id>=0 && (mirrors&(1u<<id)); }
    void capture(std::span<const std::uint8_t> bytes,std::span<const std::uint64_t> starts,
                 unsigned begin,unsigned end,Forward jump) {
        reset();
        mirrors=1;
        std::array<Form,16> values{};
        std::array<std::uint64_t,16> literals{};
        unsigned at=begin;
        // The entry is the current linear walk, never another
        // predecessor. Skip a long prefix using marked boundaries.
        if (end-begin>160) {
            at=end-160;
            while (at<end && !(starts[at/64]&(std::uint64_t{1}<<(at%64)))) ++at;
        }
        while (at<end) {
            if (at>=jump.from && at<jump.to) {
                at=jump.to;
                continue;
            }
            Ins ins;
            Operand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data_selected(bytes.subspan(at,end-at),ins,ops)) {
                reset();
                mirrors=1;
                return;
            }
            at+=ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                values={};
                literals={};
                mirrors=1;
                continue;
            }
            Form next;
            std::uint64_t literal=0;
            int copy=-1;
            const auto m=ins.mnemonic;
            if (ins.operand_count_visible==2 && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (ops[0].size==32 || ops[0].size==64) && (ops[0].actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                ins.address_width==64) {
                const auto dst=gpr_number(ops[0].reg.value);
                const auto &src=ops[1];
                const auto width=ops[0].size;
                if (dst>=0 && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto value=src.imm.value.u&fixed_width::low(width);
                    if (m==ZYDIS_MNEMONIC_MOV) literal=value;
                    if (m==ZYDIS_MNEMONIC_AND) next=values[dst].mask(value,at);
                    else if (m==ZYDIS_MNEMONIC_SHL && value<=3) next=values[dst].add(0,1u<<value);
                    else if (value<=stack_limit) {
                        if (m==ZYDIS_MNEMONIC_ADD) next=values[dst].add(int(value));
                        else if (m==ZYDIS_MNEMONIC_MOV) next={0,0,int(value),int(value),unsigned(value)};
                    }
                } else if (dst>=0 && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const int id=gpr_number(src.reg.value);
                    if (id>=0 && src.size==width && m==ZYDIS_MNEMONIC_MOV) {
                        next=values[id];
                        literal=literals[id]&fixed_width::low(width);
                        if (width==64) copy=id;
                    } else if (id>=0 && m==ZYDIS_MNEMONIC_AND && literals[id]) {
                        next=values[dst].mask(literals[id]&fixed_width::low(width),at);
                    }
                } else if (dst>=0 && m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    src.mem.disp.value>=0 && src.mem.disp.value<=stack_limit) {
                    const auto base=gpr_number(src.mem.base),index=gpr_number(src.mem.index);
                    const auto disp=int(src.mem.disp.value);
                    if (base>=0 && src.mem.index==ZYDIS_REGISTER_NONE) next=values[base].add(disp);
                    if (index>=0 && src.mem.base==ZYDIS_REGISTER_NONE) next=values[index].add(disp,src.mem.scale);
                }
            }
            for (unsigned i=0;i<ins.operand_count;++i) {
                if (ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    !(ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const int id=gpr_number(ops[i].reg.value);
                if (id<0) continue;
                values[id]=i ? Form{} : next;
                literals[id]=i ? 0 : literal;
                const bool same=!i && amount(copy);
                if (!id) {
                    if (!same) mirrors=1;
                    if (!i && copy>=0) mirrors|=1u<<copy;
                } else if (same) mirrors|=1u<<id;
                else mirrors&=~(1u<<id);
            }
        }
        const auto &size=values[0];
        if (!size.known()) return;
        minimum=(unsigned(size.lo)+15u)&~15u;
        if (!size.source) return;
        for (unsigned i=0;i<values.size();++i) {
            const auto &v=values[i];
            if (size.source!=v.source || !v.rate || size.rate<v.rate) continue;
            const auto scale=std::min(8u,size.rate/v.rate);
            indices[i]={scale,int(minimum)+int(scale)*v.hi-size.lo};
            live|=1u<<i;
        }
    }
    // SP and its copies are stored as bounds incorporating minimum.
    // Return another upper bound. It is never an exact stack address.
    std::optional<int> upper(int frame,const Operand &op) const {
        const auto base=gpr_number(op.mem.base),index=gpr_number(op.mem.index);
        if (base<0 || index<0 || frame< -int(stack_limit) || !(bases&(1u<<base)) || !(live&(1u<<index)) ||
            !op.mem.scale || op.mem.scale>indices[index].scale) return {};
        const auto at=frame+op.mem.disp.value+indices[index].adjust;
        if (at< -int(stack_limit) || at>0) return {};
        return int(at);
    }
    void write(int id,unsigned i,const Ins &ins,const Operand *ops,int copy_src) {
        const auto m=ins.mnemonic;
        const bool fixed=!i && ops[i].size==64 && ins.operand_count_visible==2 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND);
        const int copy=i || ops[i].size!=64 ? -1 :
            m==ZYDIS_MNEMONIC_LEA && ops[1].mem.index==ZYDIS_REGISTER_NONE ?
            gpr_number(ops[1].mem.base) : copy_src;
        // An unsigned, possibly truncated, index plus K is
        // at most its previous value plus K. A partial register
        // write has no such property.
        int index=i ? -1 : copy_src;
        unsigned delta=0;
        if (!i && ops[i].size>=32 && live) {
            if (m==ZYDIS_MNEMONIC_ADD && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                ops[1].imm.value.u<=stack_limit) {
                index=id;
                delta=unsigned(ops[1].imm.value.u);
            } else if (m==ZYDIS_MNEMONIC_LEA && ops[1].mem.index==ZYDIS_REGISTER_NONE &&
                ops[1].mem.disp.value>=0 && ops[1].mem.disp.value<=stack_limit) {
                index=gpr_number(ops[1].mem.base);
                delta=unsigned(ops[1].mem.disp.value);
            }
        }
        const auto bit=1u<<id;
        mirrors&=~bit;
        if (index>=0 && (live&(1u<<index))) {
            auto value=indices[index];
            value.adjust+=int(delta*value.scale);
            if (value.adjust>int(8*stack_limit)) live&=~bit;
            else {
                indices[id]=value;
                live|=bit;
            }
        } else live&=~bit;
        if (copy>=0 && (bases&(1u<<copy))) bases|=bit;
        else if (!fixed) bases&=~bit;
    }
};

} // namespace dfa::native
