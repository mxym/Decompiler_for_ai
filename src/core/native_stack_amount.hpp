#pragma once

#include "native_decode.hpp"
#include "native_value_bits.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <optional>

namespace dfa::native {

// A straight-line input transfer knows bits, sizes and copies of an
// amount checked by a page walk. Compute all three from the same old
// operands before changing the destination. No fact crosses a join.
struct InputValues {
    using Ins=ZydisDecodedInstruction;
    using Operand=ZydisDecodedOperand;
    using Bits=std::uint64_t;
    static constexpr unsigned stack_limit=1u<<20;

    // size >= rate*X + lo and index <= rate*X + hi. A mask that
    // could wrap starts a fresh X. A zero source denotes a constant.
    struct Form {
        unsigned source=0,rate=0;
        int lo=0,hi=0;
        unsigned maximum=UINT32_MAX,first=0;
        bool known() const {return maximum<=stack_limit;}
        Form add(int delta,unsigned scale=1) const {
            if (!known() || !scale || scale>8 || rate>stack_limit/scale ||
                delta<0 || unsigned(delta)>stack_limit ||
                maximum>(stack_limit-unsigned(delta))/scale) return {};
            return {source,rate*scale,lo*int(scale)+delta,hi*int(scale)+delta,
                    maximum*scale+unsigned(delta),first};
        }
        Form mask(Bits bits,unsigned at) const {
            const Form fresh{at,1,0,0,static_cast<unsigned>(bits),at};
            if (!bits || !maximum) return {0,0,0,0,0,maximum ? at : first};
            const auto lost=(bits&(0-bits))-1;
            if (!known() || lost>stack_limit || (fixed_width::low(std::bit_width(maximum))&~(bits|lost)))
                return bits<=stack_limit ? fresh : Form{};
            auto value=*this;
            if (!(rate&lost)) {
                value.lo&=~int(lost);
                value.hi&=~int(lost);
            } else {
                // All low bits agree modulo gcd(rate,alignment).
                const auto step=rate&(0u-rate);
                const auto drop=unsigned(lost)+1-step+(unsigned(lo)&(step-1));
                if (lo<int(drop)) return {at,1,0,0,maximum&~unsigned(lost),at};
                value.lo-=int(drop);
                value.hi=std::min(value.hi,int(value.maximum));
            }
            value.maximum&=~unsigned(lost);
            return value;
        }
    };
    struct Index {
        unsigned scale=0;
        int adjust=0;
        Index add(unsigned delta) const {
            if (!scale || delta>stack_limit) return {};
            const auto extra=adjust+int(delta*scale);
            return extra>int(8*stack_limit) ? Index{} : Index{scale,extra};
        }
    };
    struct Value {
        Bits zero=0,literal=0;
        unsigned written=0,identity=0;
        Form size;
        Index index;
        bool checked=false,base=false;
    };
    std::array<Value,16> registers{};
    unsigned minimum=0,reloaded=0;
    int repeat=-1;

    static unsigned offset(ZydisRegister r) {
        return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH ? 8 : 0;
    }
    Bits operand(const Operand &v) const {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return ~v.imm.value.u;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return 0;
        const auto id=gpr_number(v.reg.value);
        if (id<0) return 0;
        return (registers[id].zero>>offset(v.reg.value))&fixed_width::low(v.size);
    }
    Value result(const Ins &ins,const Operand *ops,int dst,int copy,bool clear,unsigned at) {
        Value out;
        if (clear) {
            out.zero=UINT64_MAX;
            return out;
        }
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return out;
        if (ins.operand_count_visible==1 && ins.meta.category==ZYDIS_CATEGORY_SETCC) out.zero=~Bits{1};
        if (ins.operand_count_visible!=2) return out;
        const auto &src=ops[1];
        const auto width=ops[0].size;
        const bool full=(width==32 || width==64) && ins.address_width==64;
        const bool immediate=src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        const auto bits=immediate ? src.imm.value.u&fixed_width::low(width) : 0u;
        const auto &old=registers[dst];
        if (full && copy>=0) {
            auto &from=registers[copy];
            out.index=from.index;
            if (width==64) {
                // Equal identity requires a chain of complete copies.
                // A post-probe copy also carries the checked amount.
                if (!from.identity) from.identity=16*at+unsigned(copy);
                out.identity=from.identity;
                out.checked=from.checked;
                out.base=from.base;
            }
        }
        if (immediate && width==64 && (ins.mnemonic==ZYDIS_MNEMONIC_ADD ||
            ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_AND)) out.base=old.base;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_LEA: {
            const auto &mem=src.mem;
            const auto base=gpr_number(mem.base),index=gpr_number(mem.index);
            if (full && base>=0 && mem.index==ZYDIS_REGISTER_NONE) {
                if (width==64) out.base=registers[base].base;
                if (mem.disp.value>=0 && mem.disp.value<=stack_limit) {
                    out.index=registers[base].index.add(unsigned(mem.disp.value));
                    out.size=registers[base].size.add(int(mem.disp.value));
                }
            }
            if (full && index>=0 && mem.base==ZYDIS_REGISTER_NONE &&
                mem.disp.value>=0 && mem.disp.value<=stack_limit)
                out.size=registers[index].size.add(int(mem.disp.value),mem.scale);
            if (ins.address_width!=64 || mem.disp.value<0 || mem.disp.value>INT32_MAX) break;
            const auto maximum=[&](ZydisRegister r,int id)->Bits {
                if (r==ZYDIS_REGISTER_NONE) return 0;
                return id>=0 ? ~registers[id].zero : UINT64_MAX;
            };
            const auto a=maximum(mem.base,base),b=maximum(mem.index,index);
            if (a<=UINT32_MAX && b<=UINT32_MAX) {
                const auto last=a+b*mem.scale+mem.disp.value;
                out.zero=last ? ~fixed_width::low(std::bit_width(last)) : UINT64_MAX;
            }
            break;
        }
        case ZYDIS_MNEMONIC_MOV:
            out.zero=operand(src);
            if (full && immediate) {
                out.literal=bits;
                out.written=at;
                if (bits<=stack_limit) out.size={0,0,int(bits),int(bits),unsigned(bits),at};
            } else if (full && copy>=0 && src.size==width) {
                out.size=registers[copy].size;
                out.literal=registers[copy].literal&fixed_width::low(width);
                out.written=registers[copy].written;
            }
            break;
        case ZYDIS_MNEMONIC_MOVZX: out.zero=operand(src)|~fixed_width::low(src.size); break;
        case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
            out.zero=operand(src)&fixed_width::low(src.size);
            break;
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: {
            if (!full || !immediate) break;
            const auto shift=unsigned(bits)&(width-1u);
            if (ins.mnemonic==ZYDIS_MNEMONIC_SHL && bits<=3) out.size=old.size.add(0,1u<<bits);
            if (shift) out.zero=ins.mnemonic==ZYDIS_MNEMONIC_SHL ?
                (operand(ops[0])<<shift)|fixed_width::low(shift) :
                (operand(ops[0])>>shift)|~fixed_width::low(width-shift);
            break;
        }
        case ZYDIS_MNEMONIC_ADD:
            if (full && immediate && bits<=stack_limit) {
                out.index=old.index.add(unsigned(bits));
                out.size=old.size.add(int(bits));
            }
            break;
        case ZYDIS_MNEMONIC_AND:
            out.zero=operand(ops[0])|operand(src);
            if (full && immediate) out.size=old.size.mask(bits,at);
            else if (full && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto id=gpr_number(src.reg.value);
                if (id>=0 && registers[id].literal) {
                    out.size=old.size.mask(registers[id].literal&fixed_width::low(width),at);
                    out.size.first=std::min(out.size.first,registers[id].written);
                }
            }
            break;
        case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: out.zero=operand(ops[0])&operand(src); break;
        default: break;
        }
        return out;
    }
    void write(const Operand &op,int id,Value result) {
        if (op.size>=32) result.zero|=~fixed_width::low(op.size);
        else {
            const auto shift=offset(op.reg.value);
            const auto lane=fixed_width::low(op.size)<<shift;
            result.zero=(registers[id].zero&~lane)|((result.zero<<shift)&lane);
        }
        registers[id]=result;
    }
    // A verified page walk checks RAX. Freeze only facts whose complete
    // derivation lies within the former 160-byte allocation window.
    void check(unsigned end) {
        const auto first=end>160 ? end-160+1 : 1u;
        const auto size=registers[0].size;
        const auto identity=registers[0].identity;
        minimum=size.known() && size.first>=first ? (unsigned(size.lo)+15u)&~15u : 0u;
        for (unsigned i=0;i<registers.size();++i) {
            auto &r=registers[i];
            const auto value=r.size;
            const auto exact=!i || (identity/16>=first && identity==r.identity);
            r={.zero=r.zero,.checked=exact};
            if (size.first<first || value.first<first || !size.source ||
                size.source!=value.source || !value.rate || size.rate<value.rate) continue;
            const auto scale=std::min(8u,size.rate/value.rate);
            r.index={scale,int(minimum)+int(scale)*value.hi-size.lo};
        }
    }
    bool amount(int id) const { return id>=0 && registers[id].checked; }
    int begin_area() {
        for (auto &r:registers) r.base=false;
        registers[4].base=true;
        return int(minimum);
    }
    void changed_sp() {
        for (auto &r:registers) r.checked=false;
    }
    std::optional<int> upper(int frame,const Operand &op) const {
        const auto base=gpr_number(op.mem.base),index=gpr_number(op.mem.index);
        if (base<0 || index<0 || frame< -int(stack_limit) || !registers[base].base || !op.mem.scale ||
            op.mem.scale>registers[index].index.scale) return {};
        const auto at=frame+op.mem.disp.value+registers[index].index.adjust;
        if (at< -int(stack_limit) || at>0) return {};
        return int(at);
    }
};

} // namespace dfa::native
