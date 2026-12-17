#include "native_field_index.hpp"
#include "native_value_bits.hpp"

namespace dfa::native {
namespace {
using Iter=decltype(FunctionCode::ops)::const_iterator;
using U64=std::uint64_t;
using Value=fixed_width::Facts;
using Reg=ZydisRegister;
using Ins=ZydisDecodedInstruction;

bool literal_barrier(const Ins &ins,unsigned subsystem) {
    return ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || ins.meta.category==ZYDIS_CATEGORY_CALL ||
           ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSTEM ||
           ins.meta.category==ZYDIS_CATEGORY_SYSCALL || ins.meta.category==ZYDIS_CATEGORY_UINTR ||
           ins.meta.category==ZYDIS_CATEGORY_VTX || ins.meta.category==ZYDIS_CATEGORY_SGX ||
           ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN || terminal_instruction(ins,subsystem);
}

std::optional<U64> direct_literal(const FunctionOp &op) {
    const auto &ins=op.ins;
    const auto *v=op.ops;
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
        ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (v[0].size!=32 && v[0].size!=64)) return {};
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return v[1].imm.value.u&fixed_width::low(v[0].size);
    if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
        v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==v[0].reg.value) return 0;
    return {};
}

unsigned byte_shift(Reg r) {
    return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH ? 8 : 0;
}

// A bound is attached to one CFG edge. Retain its original width. A
// comparison of EDX constrains RDX only after a known upper-half write.
// Adjacent comparisons on the same unchanged lane can intersect even
// when their signed ranges straddle zero or the upper half is unknown.
struct Bound {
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

    Value apply(Value x) const {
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

// Demand-driven variant of the width-limited integer folding used by
// Ghidra's OpBehavior. Work back from an actual address, within one
// bounded slice. Every operand and branch shares the same work budget.
// No expression tree, memory reads, provisional loop values or new pass.
struct Constants {
    const Image &image;
    Iter begin;
    bool straight_line,direct_call;
    bool allow_direct_sign=false,sign_demand=false,sign_tail_checked=false;
    unsigned remaining=16,probes=32;
    Constants(const Image &img,Iter start,bool local=false,bool call=false)
        : image(img),begin(start),straight_line(local),direct_call(call) {}
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];

    static bool same_register_test(const FunctionOp &op) {
        return op.ins.mnemonic==ZYDIS_MNEMONIC_TEST && op.ins.operand_count_visible==2 &&
               op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
               op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
               op.ops[0].reg.value==op.ops[1].reg.value;
    }
    static bool ordinary_jcc(const Ins &ins) {
        return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
               ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
               ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
                (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
    }

    // Only cross straight-line flag-preserving instructions. A second
    // entry between CMP and Jcc may bring entirely different flags.
    Iter comparison(Iter stop,Reg r,unsigned *cached=nullptr) {
        auto it=stop;
        for (unsigned n=0;n<5 && it!=begin && probes && (!cached || *cached);++n) {
            const auto &[next,use]=*it;
            if (use.incoming || use.non_branch_entry || use.remote_label) break;
            --probes;
            if (cached) --*cached;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            if ((cached && (!visible_data(ins) || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT))) ||
                pc+ins.length!=next ||
                ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (ins.operand_count_visible!=2) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST) return it;
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
                ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX &&
                ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) break;
            const auto &dst=op.ops[0];
            if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)==gpr_number(r)) break;
        }
        return stop;
    }

    Value edge(Iter it,Reg r,bool taken,const Bound *pending) {
        const auto &branch=it->second;
        const auto &ins=branch.ins;
        if (!remaining || !branch.direct || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
        --remaining;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && taken && ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR)
            return before(it,r,pending);
        // Only ordinary Jcc. LOOP also modifies the count register.
        if (!ordinary_jcc(ins)) return {};
        unsigned cc=(ins.opcode&15)^!taken;
        if (cc<2 || cc==10 || cc==11) return before(it,r,pending);
        const auto at=comparison(it,r);
        if (at==it) return before(it,r,pending);
        const auto &cmp=at->second;
        // TEST r,r and CMP r,0 agree on SF, ZF and OF. A mask TEST
        // does not establish the same signed range of the register.
        const bool signed_self=sign_demand && cc>=12 && same_register_test(cmp);
        const bool bit_test=!signed_self && cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST;
        if (bit_test ? (cc!=4 && cc!=5 && cc!=8 && cc!=9) : (cc==8 || cc==9)) return before(it,r,pending);
        const auto matches=[&](const auto &arg) {
            return arg.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(arg.reg.value)==gpr_number(r);
        };
        const bool reversed=!matches(cmp.ops[0]);
        if (reversed && !matches(cmp.ops[1])) return before(it,r,pending);
        const auto &arg=cmp.ops[reversed],&other=cmp.ops[!reversed];
        const unsigned width=arg.size,shift=byte_shift(arg.reg.value);
        const auto mask=fixed_width::low(width);
        U64 rhs;
        std::optional<Value> prior;
        if (other.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) rhs=other.imm.value.u&mask;
        else if (other.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (other.reg.value==arg.reg.value) {
                if (!bit_test && !signed_self) return before(it,r,pending);
                rhs=signed_self ? 0 : mask;
            } else {
                // Find our definition first. Tracing an unrelated register
                // can exhaust the budget before a nearby literal is seen.
                prior=before(at,r,pending);
                if (prior->full()) return *prior;
                const auto v=before(at,other.reg.value).slice(width,byte_shift(other.reg.value));
                if (!v.full()) return *prior;
                rhs=v.value;
            }
        } else return before(it,r,pending);
        if (reversed && !bit_test) {
            if (cc>=12) cc^=3;
            else if (cc!=4 && cc!=5) cc^=5;
        }
        if (bit_test && (cc==8 || cc==9)) {
            rhs&=U64{1}<<(width-1);
            cc=cc==8 ? 5 : 4;
        }
        if (cc==4 && width==64 && (!bit_test || rhs==mask))
            return Value::exact(bit_test ? 0 : rhs);
        const Bound bound(cc,width,shift,rhs,pending,bit_test);
        const auto v=prior ? *prior : before(at,r,&bound);
        if (cc!=5) return bound.apply(v);
        const auto part=v.slice(width,shift);
        if (bit_test) {
            const auto possible=rhs&(part.value|~part.known);
            if (std::has_single_bit(possible))
                return v.constrain(possible<<shift,possible<<shift);
            if (!shift && rhs==mask) return v.restrict_low(width,1,mask);
            return v;
        }
        if (part.lo>=part.hi || (rhs!=part.lo && rhs!=part.hi)) return v;
        // Excluding an endpoint can turn a two-value range into a literal.
        return Bound(rhs==part.lo ? 7 : 2,width,shift,rhs,pending).apply(v);
    }

    // Match *all* explicit predecessors against the linker's edge count.
    // Missing, backward and table edges cannot be silently left out. No
    // predecessor vector or walk of the whole function just to prove a use.
    Value join(Iter it,Reg r,const Bound *pending) {
        const auto &use=it->second;
        auto need=use.incoming;
        if (need>remaining || !probes) return {};
        auto prev=std::prev(it);
        if (prev->first+prev->second.ins.length!=it->first) return {};
        std::optional<Value> common;
        const auto &last=prev->second.ins;
        if (last.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && last.mnemonic!=ZYDIS_MNEMONIC_RET) {
            common=before(it,r,pending,true);
            if (common->empty()) return {};
        }
        for (auto p=it;need && p!=begin && probes && remaining;) {
            --probes;
            if ((--p)->second.destination!=&use) continue;
            const auto v=edge(p,r,true,pending);
            common=common ? common->join(v) : v;
            if (common->empty()) return {};
            --need;
        }
        return need || !common ? Value{} : *common;
    }

    // Continue only after the original definition budget actually ran
    // out, and only on the same sign-demanded lane. Spend leftover probe
    // fuel on already cached operations; introduce no spare decode or
    // edge traversal and do not draw from successful legacy proofs.
    Value late_sign(Iter it,Reg reg) {
        sign_tail_checked=true;
        const auto boundary=it->first;
        const auto id=gpr_number(reg);
        for (unsigned cached=12; cached && probes && it!=begin;) {
            --cached;
            --probes;
            const auto &[next,use]=*it;
            if (use.incoming || use.non_branch_entry || use.remote_label) break;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            if (pc+ins.length!=next || !visible_data(ins) ||
                ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
            if (ordinary_jcc(ins)) {
                // A separate entry would have stopped the walk above.
                // For the proof use this physical fallthrough only.
                if (!op.direct || !op.destination || *op.direct<=boundary) break;
                const auto cc=(ins.opcode&15)^1u;
                if (cc==12 || cc==13 || cc==15) {
                    const auto at=comparison(it,reg,&cached);
                    if (at==it || !same_register_test(at->second)) continue;
                    const auto &arg=at->second.ops[0];
                    if (gpr_number(arg.reg.value)!=id) continue;
                    return Bound(cc,arg.size,byte_shift(arg.reg.value),0,nullptr).apply(Value{});
                }
                continue;
            }
            if (literal_barrier(ins,image.pe.subsystem)) break;
            const auto ops=std::span(op.ops,ins.operand_count_visible);
            if (std::ranges::any_of(ops,[&](const auto &v) {
                return v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && gpr_number(v.reg.value)==id;
            })) break;
        }
        return {};
    }

    Value before(Iter it,Reg r,const Bound *pending=nullptr,bool fallthrough=false,
                 EntryCopyReceipt *copy=nullptr) {
        const auto id=gpr_number(r);
        if (id<0 || id==gpr_number(ZYDIS_REGISTER_RSP)) return {};
        while (remaining && it!=begin) {
            const auto &use=it->second;
            if (use.non_branch_entry || use.remote_label) return {};
            if (use.incoming && !fallthrough) return straight_line ? Value{} : join(it,r,pending);
            fallthrough=false;
            const auto next=it->first;
            const auto &[ip,op]=*--it;
            const auto &ins=op.ins;
            if (ip+ins.length!=next) return {};
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) return straight_line ? Value{} : edge(it,r,false,pending);
            --remaining;
            if (literal_barrier(ins,image.pe.subsystem)) return {};
            const auto args=data_operands(image,ip,op,scratch);
            if (!args.data()) return {};
            for (const auto &v:args) {
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                    gpr_number(v.reg.value)!=id) continue;
                // SETcc writes either 0 or 1 to just one byte. Only the
                // reaching definition can establish the remaining bits.
                if (&v==args.data() && ins.operand_count_visible==1 && v.size==8 &&
                    ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.opcode_map==ZYDIS_OPCODE_MAP_0F &&
                    (ins.opcode&0xf0)==0x90 && ins.meta.category==ZYDIS_CATEGORY_SETCC &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                    const auto shift=byte_shift(v.reg.value);
                    const auto mask=U64(0xff)<<shift;
                    const auto old=before(it,r);
                    return Value::bits((old.known&~mask)|(U64(0xfe)<<shift),old.value&~mask);
                }
                if (direct_call && &v==args.data() && (v.size==8 || v.size==16) &&
                    !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto shift=byte_shift(v.reg.value);
                    const auto bits=fixed_width::low(v.size);
                    const auto mask=bits<<shift;
                    const auto imm=(op.ops[1].imm.value.u&bits)<<shift;
                    // The same original work budget pays for both versions.
                    // Without a prior definition, untouched bits stay unknown.
                    const auto old=before(it,r);
                    return Value::bits((old.known&~mask)|mask,(old.value&~mask)|imm);
                }
                if (&v!=args.data() || !ins.operand_count_visible || v.size<32) return {};
                if (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) {
                    // A 32-bit CMOV clears the upper half on both paths.
                    // Project the old value before joining its range.
                    if (straight_line || ins.meta.category!=ZYDIS_CATEGORY_CMOV || ins.operand_count_visible!=2 ||
                        op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
                    const auto left=before(it,r);
                    const auto right=before(it,op.ops[1].reg.value);
                    return left.slice(op.ops[0].size).join(right.slice(op.ops[0].size));
                }
                return definition(it,copy);
            }
        }
        // Inspecting this already-decoded boundary is free. If the last
        // charge arrived exactly at entry, no further step is needed.
        if (copy && it==begin && !it->second.incoming && !it->second.non_branch_entry &&
            !it->second.remote_label)
            copy->source=r;
        if (!remaining && sign_demand && !sign_tail_checked && !pending && !fallthrough && probes)
            return late_sign(it,r);
        return {};
    }

    Value definition(Iter it,EntryCopyReceipt *copy=nullptr) {
        const auto &op=it->second;
        const auto &ins=op.ins;
        const auto *v=op.ops;
        const auto m=ins.mnemonic;
        const auto count=ins.operand_count_visible;
        if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (v[0].size!=32 && v[0].size!=64) ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK))
            return {};
        const unsigned width=v[0].size;
        const auto mask=fixed_width::low(width);
        if (const auto n=direct_literal(op)) return Value::exact(*n);
        // Resolve the physical argument snapshot only. An unknown byte
        // remains unknown, and a dword result clears the upper half.
        if (direct_call && count==1 && m==ZYDIS_MNEMONIC_BSWAP &&
            ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf8)==0xc8 &&
            v[0].actions==ZYDIS_OPERAND_ACTION_READWRITE) {
            const auto prior=before(it,v[0].reg.value).slice(width);
            if (!prior.full()) return {};
            U64 swapped=0;
            for (unsigned i=0;i<width/8;++i)
                swapped=(swapped<<8)|((prior.value>>(i*8))&255);
            return Value::exact(swapped);
        }
        if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (ins.address_width==64 || (direct_call && ins.address_width==32 &&
                                      !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)))) {
            const auto &mem=v[1].mem;
            if (mem.base==ZYDIS_REGISTER_RIP || mem.base==ZYDIS_REGISTER_EIP) return {};
            if (ins.address_width==32) {
                const auto valid=[](Reg r) {
                    return r==ZYDIS_REGISTER_NONE || ZydisRegisterGetClass(r)==ZYDIS_REGCLASS_GPR32;
                };
                if (!valid(mem.base) || !valid(mem.index)) return {};
            }
            // Address-size truncation precedes destination widening. A
            // 64-bit LEA destination does not turn addr32 into addr64.
            const auto address_bits=std::min<unsigned>(width,ins.address_width);
            const auto base=mem.base==ZYDIS_REGISTER_NONE ? Value::exact(0) : before(it,mem.base);
            auto add=Value::exact(U64(mem.disp.value));
            if (mem.index!=ZYDIS_REGISTER_NONE) {
                const auto index=mem.index==mem.base ? base : before(it,mem.index);
                const auto scaled=Value::arithmetic(ZYDIS_MNEMONIC_IMUL,address_bits,index,Value::exact(mem.scale));
                add=Value::arithmetic(ZYDIS_MNEMONIC_ADD,address_bits,scaled,add);
            }
            return Value::arithmetic(ZYDIS_MNEMONIC_ADD,address_bits,base,add);
        }
        if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
            m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
            const auto &arg=v[1];
            if (!arg.size || arg.size>64) return {};
            const bool reg=arg.type==ZYDIS_OPERAND_TYPE_REGISTER;
            if (copy && reg && m==ZYDIS_MNEMONIC_MOV && width==64 && arg.size==64 &&
                gpr_number(arg.reg.value)>=0 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                if (!copy->nearest_copy) copy->nearest_copy=it->first;
            } else copy=nullptr;
            const auto src=reg ? before(it,arg.reg.value,nullptr,false,copy) : Value{};
            const bool sign=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
            return src.extend(arg.size,sign,reg ? byte_shift(arg.reg.value) : 0).slice(width);
        }
        if (count==1 && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
                         m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT)) {
            auto a=before(it,v[0].reg.value);
            if (m==ZYDIS_MNEMONIC_INC) return Value::arithmetic(ZYDIS_MNEMONIC_ADD,width,a,Value::exact(1));
            if (m==ZYDIS_MNEMONIC_DEC) return Value::arithmetic(ZYDIS_MNEMONIC_SUB,width,a,Value::exact(1));
            if (m==ZYDIS_MNEMONIC_NEG) return Value::arithmetic(ZYDIS_MNEMONIC_SUB,width,Value::exact(0),a);
            return Value::arithmetic(ZYDIS_MNEMONIC_XOR,width,a,Value::exact(mask));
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
        const auto previous_demand=sign_demand;
        if (allow_direct_sign && m==ZYDIS_MNEMONIC_SAR &&
            y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            (y.imm.value.u&(width==64 ? 63 : 31))==width-1)
            sign_demand=true;
        const auto l=before(it,x.reg.value);
        sign_demand=previous_demand;
        const auto right=y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Value::exact(y.imm.value.u) :
                         y.reg.value==x.reg.value ? l : before(it,y.reg.value);
        return Value::arithmetic(m,width,l,right);
    }
};
} // namespace

std::optional<std::uint64_t> register_literal(const Image &image,const FunctionCode &code,std::uint32_t ip,
                                               const ZydisDecodedOperand &src,bool straight_line,bool direct_call,
                                               EntryCopyReceipt *copy) {
    if (code.overlap || code.fragment || code.windowed || code.resume_rva || (!straight_line && !code.partial.empty()) ||
        src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)<0) return {};
    const auto it=code.ops.find(ip);
    if (it==code.ops.end()) return {};
    Constants constants{image,code.ops.begin(),straight_line,
                        direct_call && image.sysv_abi() && !image.project && !code.automatic_types};
    constants.allow_direct_sign=constants.direct_call && !straight_line && image.is_elf() &&
        code.bound && !code.inferred && code.partial.empty() && code.jumps.empty() && code.switches.empty();
    if (copy) *copy={};
    const auto value=constants.before(it,src.reg.value,nullptr,false,copy && src.size==64 ? copy : nullptr)
        .slice(src.size,byte_shift(src.reg.value));
    if (value.full()) return value.value;
    return {};
}

FunctionCode::KnownCall::Literals nearby_call_literals(const Image &image,const FunctionCode &code,std::uint32_t ip,
    std::span<const ZydisRegister> slots,unsigned requested,unsigned &work) {
    FunctionCode::KnownCall::Literals result;
    if (code.overlap || code.fragment || code.windowed || code.resume_rva || !code.partial.empty()) return result;
    const auto begin=code.ops.begin();
    auto at=code.ops.find(ip);
    if (at==code.ops.end()) return result;
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
    for (unsigned left=12; left && work && requested && at!=begin; --left) {
        --work;
        const auto &[next,use]=*at;
        if (use.incoming || use.non_branch_entry || use.remote_label) break;
        const auto &[pc,op]=*--at;
        if (pc+op.ins.length!=next || literal_barrier(op.ins,image.pe.subsystem)) break;
        const auto operands=data_operands(image,pc,op,scratch);
        if (!operands.data()) break;
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto key=gpr_number(v.reg.value);
            const auto dest=std::ranges::find_if(slots,[&](auto reg){return gpr_number(reg)==key;});
            if (dest==slots.end()) continue;
            const auto index=static_cast<unsigned>(dest-slots.begin());
            const auto bit=1u<<index;
            if (!(requested&bit)) continue;
            requested&=~bit;
            if (&v!=operands.data() || (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) continue;
            if (const auto n=direct_literal(op)) {
                result.mask|=bit;
                result.values[index]=*n;
            }
        }
    }
    return result;
}

namespace {
// Enumerate the facts in the scaled index's address width. Range and
// known bits must both agree. A fifth value invalidates the entire set.
FieldOffsets offsets(Value value,unsigned scale,U64 displacement) {
    FieldOffsets result;
    auto first=value.lo;
    while (true) {
        if (first>value.hi || (first&value.known)!=value.value || result.count==result.offsets.size()) return {};
        const auto delta=std::bit_cast<std::int64_t>(first*scale+displacement);
        if (delta<INT32_MIN || delta>INT32_MAX) return {};
        result.offsets[result.count++]=static_cast<std::int32_t>(delta);
        if (first==value.hi) break;
        first=Value::next(first+1,value.known,value.value);
    }
    return result.count>=2 ? result : FieldOffsets{};
}

void index_fact(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                FieldOffsets *choices=nullptr,std::int64_t base_offset=0) {
    auto &op=it->second;
    op.index_checked=true;
    const auto &ins=op.ins;
    if (ins.address_width!=64 || code.overlap || code.fragment || code.windowed || code.resume_rva ||
        !code.partial.empty() || ins.operand_count_visible!=2 || bit_string_index(ins,op.ops)) return;
    const auto &v=op.ops[op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM &&
        v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN) || v.mem.index==ZYDIS_REGISTER_NONE ||
        v.mem.base==v.mem.index || gpr_number(v.mem.base)<0 || gpr_number(v.mem.index)<0 ||
        (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return;
    Constants constants{image,code.ops.begin()};
    const auto value=constants.before(it,v.mem.index);
    if (!v.mem.scale || !std::has_single_bit(v.mem.scale)) return;
    // High unknown bits can be harmless when the scale shifts them out.
    const auto shift=std::countr_zero(v.mem.scale);
    if (~value.known & (UINT64_MAX >> shift)) {
        if (choices && !value.empty())
            *choices=offsets(value.slice(64-shift),v.mem.scale,U64(base_offset)+U64(v.mem.disp.value));
        return;
    }
    // x64 address arithmetic wraps before displacement qualification.
    const auto delta=std::bit_cast<std::int64_t>(value.value*v.mem.scale+U64(v.mem.disp.value));
    if (delta<INT32_MIN || delta>INT32_MAX) return;
    op.index_displacement=static_cast<std::int32_t>(delta);
    op.fixed_index=true;
}
} // namespace

void resolve_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it) {
    index_fact(image,code,it);
}

FieldOffsets resolve_field_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                                 std::int64_t base_offset) {
    FieldOffsets out;
    index_fact(image,code,it,&out,base_offset);
    return out;
}

std::optional<FieldOffsets> scalar_base_offsets(const Image &image,const FunctionCode &code,Iter it,
        const ZydisDecodedOperand &memory,std::int64_t displacement,bool known_pointer) {
    const auto &mem=memory.mem;
    if (mem.scale!=1 || mem.base==ZYDIS_REGISTER_RSP || mem.base==ZYDIS_REGISTER_RBP ||
        it->second.fixed_index) return {};
    // A zero-extended dword alone is weak evidence. Require an independent
    // pointer use of the other addend unless the scalar fits in 16 bits.
    const auto scalar=Constants{image,code.ops.begin()}.before(it,mem.base);
    if (scalar.full() || scalar.hi>(known_pointer ? UINT32_MAX : UINT16_MAX)) return {};
    // Two constrained scalars cannot establish an object by position.
    if (!Constants{image,code.ops.begin()}.before(it,mem.index).empty()) return {};
    return offsets(scalar,1,U64(displacement));
}

} // namespace dfa::native
