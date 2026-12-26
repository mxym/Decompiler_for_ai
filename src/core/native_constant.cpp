#include "native_field_index.hpp"
#include "native_local.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <bit>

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
    bool straight_line;
    unsigned remaining=16,probes=32;
    Constants(const Image &img,Iter start,bool local=false) : image(img),begin(start),straight_line(local) {}
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];

    // Only cross straight-line flag-preserving instructions. A second
    // entry between CMP and Jcc may bring entirely different flags.
    Iter comparison(Iter stop,Reg r) {
        auto it=stop;
        for (unsigned n=0;n<5 && it!=begin && probes;++n) {
            const auto &[next,use]=*it;
            if (use.incoming || use.non_branch_entry || use.remote_label) break;
            --probes;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            if (pc+ins.length!=next || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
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
        if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR ||
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return {};
        unsigned cc=(ins.opcode&15)^!taken;
        if (cc<2 || cc==10 || cc==11) return before(it,r,pending);
        const auto at=comparison(it,r);
        if (at==it) return before(it,r,pending);
        const auto &cmp=at->second;
        const bool bit_test=cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST;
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
                if (!bit_test) return before(it,r,pending);
                rhs=mask;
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

    Value before(Iter it,Reg r,const Bound *pending=nullptr,bool fallthrough=false,
                 bool *unchanged_entry=nullptr,unsigned *stack_offset=nullptr) {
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
            // Only a single straight-line chain of full copies can
            // transport a frame address. A changed RSP invalidates the
            // coordinate, even if the address register survives.
            if (stack_offset && (op.names || !visible_data(ins))) stack_offset=nullptr;
            for (const auto &v:args) {
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto dest=gpr_number(v.reg.value);
                if (dest==4) stack_offset=nullptr;
                if (dest!=id) continue;
                if (exhausted_counter(ins,v.reg.value)) return Value::exact(0);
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
                return definition(it,stack_offset);
            }
        }
        if (unchanged_entry && remaining && it==begin && !it->second.incoming)
            *unchanged_entry=true;
        return {};
    }

    Value definition(Iter it,unsigned *stack_offset) {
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
        if (const auto n=direct_gpr_literal(op.ins,op.ops)) return Value::exact(*n);
        if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            ins.address_width==64) {
            const auto &mem=v[1].mem;
            if (mem.base==ZYDIS_REGISTER_RIP) return {};
            if (stack_offset && width==64 && mem.base==ZYDIS_REGISTER_RSP &&
                mem.index==ZYDIS_REGISTER_NONE && mem.disp.value>=32 && mem.disp.value<=INT32_MAX) {
                *stack_offset=static_cast<unsigned>(mem.disp.value);
                return {};
            }
            const auto base=mem.base==ZYDIS_REGISTER_NONE ? Value::exact(0) : before(it,mem.base);
            auto add=Value::exact(U64(mem.disp.value));
            if (mem.index!=ZYDIS_REGISTER_NONE) {
                const auto index=mem.index==mem.base ? base : before(it,mem.index);
                const auto scaled=Value::arithmetic(ZYDIS_MNEMONIC_IMUL,width,index,Value::exact(mem.scale));
                add=Value::arithmetic(ZYDIS_MNEMONIC_ADD,width,scaled,add);
            }
            return Value::arithmetic(ZYDIS_MNEMONIC_ADD,width,base,add);
        }
        if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
            m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
            const auto &arg=v[1];
            if (!arg.size || arg.size>64) return {};
            const bool reg=arg.type==ZYDIS_OPERAND_TYPE_REGISTER;
            const auto src=reg ? before(it,arg.reg.value,nullptr,false,nullptr,
                m==ZYDIS_MNEMONIC_MOV && width==64 && arg.size==64 ? stack_offset : nullptr) : Value{};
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
        const auto l=before(it,x.reg.value);
        const auto right=y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Value::exact(y.imm.value.u) :
                         y.reg.value==x.reg.value ? l : before(it,y.reg.value);
        return Value::arithmetic(m,width,l,right);
    }
};
} // namespace

std::optional<std::uint64_t> register_literal(const Image &image,const FunctionCode &code,std::uint32_t ip,
                                               const ZydisDecodedOperand &src,bool straight_line,bool *unchanged_entry,
                                               unsigned *stack_offset) {
    if (unchanged_entry) *unchanged_entry=false;
    if (stack_offset) *stack_offset=0;
    if (code.overlap || code.fragment || code.windowed || code.resume_rva || (!straight_line && !code.partial.empty()) ||
        src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)<0) return {};
    const auto it=code.ops.find(ip);
    if (it==code.ops.end()) return {};
    Constants constants{image,code.ops.begin(),straight_line};
    const auto value=constants.before(it,src.reg.value,nullptr,false,unchanged_entry,
                                      src.size==64 ? stack_offset : nullptr)
        .slice(src.size,byte_shift(src.reg.value));
    if (value.full()) return value.value;
    return {};
}

// A copy changes the source of the earlier part of the walk. In
// particular, overwriting that source *after* the copy is harmless.
bool StoredLiteral::trace(const Image &image,std::uint32_t ip,const Ins &ins,
                          std::span<const ZydisDecodedOperand> operands) {
    const auto vector=xmm_id(reg);
    const auto root=gpr_number(reg);
    for (const auto &dst:operands) {
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (vector>=0 ? xmm_id(dst.reg.value)!=vector : gpr_number(dst.reg.value)!=root) continue;
        if (exhausted_counter(ins,dst.reg.value)) { value=0; return false; }
        if (&dst!=operands.data() || ins.operand_count_visible<2 ||
            (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return false;
        const auto &src=operands[1];
        if (vector>=0) {
            const auto scalar=xmm_scalar_result_bits(ins);
            if (bits==128 && scalar) bits=scalar;
            const auto need=bits==32 ? 1u : bits==64 ? 3u : 15u;
            const auto effect=xmm_write(ins,operands.data(),need);
            if (!effect.known || effect.masked || effect.affected!=need) return false;
            if (effect.zero==need) value=0;
            else if (xmm_load_copy(ins,operands.data()) && src.size==bits && scalar==bits) {
                if (const auto addr=xref::static_address(image,ip,ins,src)) value=image.fixed_word(*addr,bits);
            } else {
                const auto m=ins.mnemonic;
                const auto last=ins.operand_count_visible-1;
                const auto &from=operands[last];
                if ((xmm_full_copy(ins) || (scalar==bits &&
                    (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                     m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
                     m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ))) &&
                    from.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(from.reg.value)>=0 &&
                    effect.inputs[last]==need) {
                    reg=from.reg.value;
                    return true;
                }
            }
        } else {
            if (dst.size<32 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                ins.operand_count_visible==2 && !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                const auto offset=byte_shift(reg),start=byte_shift(dst.reg.value);
                if (offset<start || offset+bits>start+dst.size) return false;
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    value=(src.imm.value.u>>(offset-start))&fixed_width::low(bits);
                else if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                         src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) value=0;
                return false;
            }
            value=direct_gpr_literal(ins,operands.data());
            if (!value && ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.size==dst.size) {
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0 &&
                    (dst.size==32 || dst.size==64) && !byte_shift(reg)) {
                    // A dword destination cleared its high half. Retain
                    // that truncation through subsequent qword copies.
                    bits=std::min<unsigned>(bits,dst.size);
                    reg=src.reg.value;
                    return true;
                }
                if (const auto addr=xref::static_address(image,ip,ins,src)) value=image.fixed_word(*addr,src.size);
            }
            if (value) *value=(*value>>byte_shift(reg))&fixed_width::low(bits);
        }
        return false;
    }
    return true;
}

static StoredLiteral nearby_source(const Image &image,const FunctionCode &code,Iter at,StoredLiteral source) {
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
    for (unsigned n=0;n<16 && at!=code.ops.begin();++n) {
        const auto &[next,use]=*at;
        if (use.incoming || use.non_branch_entry || use.remote_label) break;
        const auto &[ip,op]=*--at;
        if (std::uint64_t(ip)+op.ins.length!=next || op.names || literal_barrier(op.ins,image.pe.subsystem) ||
            op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(op.ins.mnemonic)) break;
        const auto operands=data_operands(image,ip,op,scratch);
        if (!operands.data() || !source.trace(image,ip,op.ins,operands)) break;
    }
    return source;
}

StoredLiteral nearby_xmm_literal(const Image &image,const FunctionCode &code,Iter assignment) {
    const auto &[ip,op]=*assignment;
    if (op.ins.operand_count_visible<2 || op.names || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        xmm_id(op.ops[0].reg.value)<0) return {ZYDIS_REGISTER_NONE,0};
    StoredLiteral source{op.ops[0].reg.value,128};
    if (!source.trace(image,ip,op.ins,{op.ops,op.ins.operand_count_visible})) return source;
    return nearby_source(image,code,assignment,source);
}

std::optional<U64> stored_register(const Image &image,const FunctionCode &code,Iter store,bool verified_local) {
    const auto &copy=store->second;
    const auto *v=copy.ops;
    if (code.overlap || code.fragment || code.resume_rva ||
        (!verified_local && ((code.windowed && !code.window_incoming) || !code.partial.empty())) || copy.names || copy.ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        v[0].actions!=ZYDIS_OPERAND_ACTION_WRITE ||
        (v[0].size!=8 && v[0].size!=16 && v[0].size!=32 && v[0].size!=64) ||
        v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (copy.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(copy.ins,v))) return {};
    const auto reg=v[1].reg.value;
    if (gpr_number(reg)<0 && xmm_id(reg)<0) return {};
    return nearby_source(image,code,store,{reg,v[0].size}).value;
}

namespace {
// A local array or structure can occupy the same offsets as the outgoing
// arguments. Only show optional stores in the contiguous setup beginning
// after the shadow space, below any address-taken or reused local.
struct StackSetup {
    unsigned initialized=0;
    bool active=false;
    unsigned permitted=~0u;
    bool changed_base=false;
    unsigned narrow=0;

    void exclude_from(std::int64_t start) {
        if (start>=32 && start<32+8*std::int64_t(WinStackWidths{}.size()))
            permitted&=(1u<<((start-32)/8))-1;
    }

    void finish(CallWrites &writes) const {
        const auto slots=writes.stack[0] ? initialized : initialized&~narrow;
        for (unsigned i=std::countr_one(slots&permitted);i<writes.stack.size();++i) writes.stack[i]=0;
    }
};

// A read on the continuation can disqualify optional evidence. Never
// propagate a value across the call or infer anything on another path.
void exclude_live_slots(StackSetup &setup,const FunctionCode &code,Iter call,unsigned subsystem,unsigned base) {
    auto taken=code.ops.end();
    const auto inspect=[&](Iter it,std::uint64_t expected,bool branch) {
        for (unsigned n=0;n<10 && setup.permitted && it!=code.ops.end();++it,++n) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (ip!=expected || op.remote_label || op.non_branch_entry) break;
            expected+=ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                // The taken arm can reuse a local which the fallthrough
                // overwrites. Check one such continuation without chaining.
                if (branch && taken==code.ops.end() && op.destination && op.direct && *op.direct>expected)
                    taken=code.ops.find(*op.direct);
                continue;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (literal_barrier(ins,subsystem) || !visible_data(ins)) break;
            for (unsigned j=0;j<ins.operand_count_visible;++j) {
                const auto &v=op.ops[j];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    (gpr_number(v.reg.value)==4 || (base && gpr_number(v.reg.value)==5))) return;
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return;
                if (v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE)
                    setup.exclude_from(v.mem.disp.value);
                if (base && v.mem.base==ZYDIS_REGISTER_RBP && v.mem.index==ZYDIS_REGISTER_NONE)
                    setup.exclude_from(v.mem.disp.value+base);
            }
        }
    };
    inspect(std::next(call),std::uint64_t(call->first)+call->second.ins.length,true);
    if (taken!=code.ops.end() && setup.permitted) inspect(taken,taken->first,false);
}

// Each destination carries its own outstanding source. A MOV can
// make several arguments depend on the same earlier definition.
// Collect them in the existing bounded walk over the local setup.
struct FrameSources {
    std::array<Reg,4> source{};
    unsigned pending=0;

    void step(CallWrites &out,const FunctionOp &op,std::uint32_t pc,std::span<const ZydisDecodedOperand> operands) {
        const auto &ins=op.ins;
        // data_operands provides all implicit writes whenever the
        // visible list is insufficient (e.g. DIV, PUSH, REP STOS).
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(v.reg.value);
            if (id<0) continue;
            if (id==4) {
                pending=0;
                return;
            }
            for (unsigned active=pending;active;active&=active-1) {
                const unsigned i=std::countr_zero(active);
                if (id!=gpr_number(source[i])) continue;
                pending&=~(1u<<i);
                if (op.names || &v!=operands.data() || ins.operand_count_visible!=2 || v.size!=64 ||
                    v.actions!=ZYDIS_OPERAND_ACTION_WRITE || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) continue;
                if (!out.assigned[i]) out.assigned[i]=pc;
                const auto &src=op.ops[1];
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    src.size==64 && gpr_number(src.reg.value)>=0 && src.reg.value!=ZYDIS_REGISTER_RSP) {
                    source[i]=src.reg.value;
                    pending|=1u<<i;
                } else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                           src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RSP &&
                           src.mem.index==ZYDIS_REGISTER_NONE && src.mem.disp.value>=32 &&
                           src.mem.disp.value<=INT32_MAX) {
                    out.frame[i]=static_cast<unsigned>(src.mem.disp.value);
                }
            }
        }
    }
};

void prior_writes(CallWrites &writes,StackSetup &setup,const FunctionOp &op,std::uint32_t pc,
                  std::span<const ZydisDecodedOperand> operands) {
    const auto &ins=op.ins;
    if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) writes.vectors=0;
    bool duplicate=false;
    for (const auto &v:operands) {
        const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (write && gpr_number(v.reg.value)==4) {
                writes.slots=0;
                setup.active=false;
            }
            if (write && gpr_number(v.reg.value)==5) setup.changed_base=true;
            if (!writes.vectors) continue;
            const auto id=xmm_id(v.reg.value);
            if (id<0 || id>=4 || !(writes.vectors&(1u<<id))) continue;
            // A full copy between two selected positions leaves the
            // same value in both. Any other use can be a temporary.
            if (write && &v==operands.data() && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                writes.xmm[id]=pc;
                duplicate=ins.operand_count_visible==2 && xmm_full_copy(ins);
            } else if (!write && duplicate && &v==operands.data()+1) continue;
            writes.vectors&=~(1u<<id);
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (writes.vectors) {
            const auto id=xmm_id(v.mem.index);
            if (id>=0 && id<4) writes.vectors&=~(1u<<id);
        }
        if (!setup.active) continue;
        const bool rbp=v.mem.base==ZYDIS_REGISTER_RBP;
        if (rbp && !setup.changed_base) writes.uses_base=true;
        // The call's frame coordinate applies only up to the closest
        // RBP definition. A partial write or POP invalidates it too.
        const bool relative=rbp && writes.base && !setup.changed_base;
        const bool local=v.mem.base==ZYDIS_REGISTER_RSP || relative;
        const auto start=v.mem.disp.value+(relative ? writes.base : 0);
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && local) {
            setup.exclude_from(start);
            continue;
        }
        const bool exact=local && frame_slot(v,ins.address_width);
        if (!exact || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !v.size ||
            (write && ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.ops))) {
            if (write || (local && !exact)) writes.slots=0;
            continue;
        }
        if (write && start>=32 && start<32+8*std::int64_t(writes.stack.size()) && start%8==0 &&
            v.size>=32 && v.size<=64 && v.actions==ZYDIS_OPERAND_ACTION_WRITE)
            setup.initialized|=1u<<((start-32)/8);
        for (auto mask=writes.slots|setup.narrow;mask;mask&=mask-1) {
            const auto i=std::countr_zero(mask);
            const auto at=32+8*i;
            if (start>=at+8 || start<=at-int((v.size+7)/8)) continue;
            // An earlier access to the same eight-byte region can make
            // a short store part of a local object or an existing save.
            if (setup.narrow&(1u<<i)) {
                setup.exclude_from(at);
                continue;
            }
            if (start==at && &v==operands.data() && ins.operand_count_visible==2 &&
                v.actions==ZYDIS_OPERAND_ACTION_WRITE) {
                // Only a full first slot can anchor the group. Retain
                // the actual byte or word width for subsequent stores.
                if (i && (v.size==8 || v.size==16)) {
                    setup.narrow|=1u<<i;
                    setup.initialized|=1u<<i;
                    writes.stack[i]=pc;
                } else if (v.size==32 || v.size==64) writes.stack[i]=pc;
            }
            writes.slots&=~(1u<<i);
        }
    }
}
}

FunctionCode::KnownCall::Literals nearby_call_literals(const Image &image,const FunctionCode &code,
    decltype(FunctionCode::ops)::const_iterator at,std::span<const ZydisRegister> slots,unsigned requested,
    CallWrites *writes) {
    FunctionCode::KnownCall::Literals result;
    const auto landing=writes ? writes->landing : 0u;
    if (code.overlap || (code.fragment && !landing) || code.resume_rva ||
        (((code.windowed && !code.window_incoming) || !code.partial.empty()) &&
         (!writes || !writes->verified_local))) return result;
    const auto begin=code.ops.begin();
    if (at==code.ops.end()) return result;
    const auto call=at;
    StackSetup setup{0,writes && writes->slots};
    FrameSources frame;
    if (writes && writes->addresses && slots.size()==frame.source.size()) {
        frame.pending=writes->addresses&15u;
        std::ranges::copy(slots,frame.source.begin());
    }
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
    // The preceding call is a barrier. Across a window each instruction
    // can therefore be inspected by at most one of these local scans.
    for (unsigned n=0;n<32 && at!=begin;++n) {
        if (n==16) {
            // Long preparations can write the first slot last in this
            // backwards walk. Only complete holes below an observed slot,
            // never extend the group or search earlier for other inputs.
            if (!setup.active || !writes->slots) break;
            unsigned group=0;
            for (unsigned i=0;i<writes->stack.size();++i)
                if (writes->stack[i]) group|=1u<<i;
            group&=setup.permitted;
            if (!(group&(group+1))) break;
            writes->slots&=(std::bit_ceil(group+1)-1)&~group;
            writes->vectors=0;
            frame.pending=0;
        }
        if (n>=16 && (!setup.active || !writes->slots)) break;
        if (n==12) requested=0;
        if (!requested && !setup.active && !frame.pending && (!writes || !writes->vectors)) break;
        const auto &[next,use]=*at;
        if (next<=landing || use.incoming || use.non_branch_entry || use.remote_label) break;
        const auto &[pc,op]=*--at;
        if (std::uint64_t(pc)+op.ins.length!=next || literal_barrier(op.ins,image.pe.subsystem)) break;
        const auto operands=data_operands(image,pc,op,scratch);
        if (!operands.data()) break;
        if (frame.pending) frame.step(*writes,op,pc,operands);
        if (writes && (writes->vectors || setup.active)) prior_writes(*writes,setup,op,pc,operands);
        if (!requested) continue;
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto key=gpr_number(v.reg.value);
            const auto dest=std::ranges::find_if(slots,[&](auto reg){return gpr_number(reg)==key;});
            if (dest==slots.end()) continue;
            const auto index=static_cast<unsigned>(dest-slots.begin());
            const auto bit=1u<<index;
            if (!(requested&bit)) continue;
            requested&=~bit;
            std::optional<U64> n;
            if (exhausted_counter(op.ins,v.reg.value)) n=0;
            else if (&v==operands.data() && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))
                n=direct_gpr_literal(op.ins,op.ops);
            if (n) {
                result.mask|=bit;
                result.values[index]=*n;
                if (writes && index<writes->gpr.size()) writes->gpr[index]=pc;
            }
        }
        // Without a callee-side read, a register consumed by a more
        // recent instruction may be just a temporary for that operation.
        if (writes) {
            const auto used=[&](Reg reg) {
                const auto key=gpr_number(reg);
                if (key<0) return;
                for (unsigned i=0;i<slots.size();++i)
                    if (gpr_number(slots[i])==key) requested&=~(1u<<i);
            };
            for (const auto &v:operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    used(v.mem.base);
                    used(v.mem.index);
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                           (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) used(v.reg.value);
            }
        }
    }
    if (writes) {
        if ((setup.initialized&setup.permitted)&1u) exclude_live_slots(setup,code,call,image.pe.subsystem,writes->base);
        setup.finish(*writes);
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
