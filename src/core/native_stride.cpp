#include "native_stride.hpp"
#include "native_function.hpp"
#include "native_register_ssa.hpp"
#include "native_abi.hpp"
#include <array>

namespace dfa::native {
namespace {
using Reg=ZydisRegister;
using It=decltype(FunctionCode::ops)::const_iterator;
constexpr auto none=ZYDIS_REGISTER_NONE;
Reg root(Reg r) { return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r); }
bool gpr(Reg r) { return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 && r!=ZYDIS_REGISTER_RSP; }
Reg reg(const ZydisDecodedOperand &op) { return op.type==ZYDIS_OPERAND_TYPE_REGISTER ? op.reg.value : none; }
bool writes(const ZydisDecodedOperand &op) { return (op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0; }
bool adjacent(It a,It b) { return std::uint64_t(a->first)+a->second.ins.length==b->first; }
bool plain_branch(ZydisMnemonic m) {
    // LOOP also changes RCX. XBEGIN's abort path writes EAX.
    return m!=ZYDIS_MNEMONIC_LOOP && m!=ZYDIS_MNEMONIC_LOOPE && m!=ZYDIS_MNEMONIC_LOOPNE &&
           m!=ZYDIS_MNEMONIC_XBEGIN;
}

// FunctionCode has visible operands only. Restrict the walk to instructions
// whose hidden effects cannot change the pointer or the termination register.
bool ordinary(const ZydisDecodedInstruction &ins) {
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_NOP: case ZYDIS_MNEMONIC_ENDBR64:
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_ADD:
    case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SHL:
    case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: return true;
    case ZYDIS_MNEMONIC_IMUL: return ins.operand_count_visible>1;
    default: return ins.meta.category==ZYDIS_CATEGORY_CMOV || ins.meta.category==ZYDIS_CATEGORY_SETCC;
    }
}

// A loop may call a private helper while keeping even volatile registers
// live. Check the actual direct calls, including balanced pushes and pops.
// No other stores, external calls, branches or unknown transfers qualify.
struct Helpers {
    const Image &image;
    std::array<Reg,2> live;
    unsigned left=96;

    bool preserves(std::uint32_t start,unsigned depth=0) {
        if (depth==3 || !left) return false;
        auto bytes=image.at(start,true);
        auto size=std::min<std::size_t>(bytes.size(),256);
        if (const auto fn=image.function_range(start)) {
            if (fn->first!=start) return false;
            size=std::min<std::size_t>(size,fn->second-start);
        } else size=image.inferred_length(start,size);
        if (!size || !image.contiguous_code(start,size)) return false;
        std::int64_t sp=0;
        std::array<std::int64_t,2> saved{};
        for (unsigned off=0;off<size && left;) {
            --left;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(bytes.subspan(off,size-off),ins,args)) return false;
            off+=ins.length;
            const auto m=ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_RET)
                return !sp && !ins.operand_count_visible && ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
            if (m==ZYDIS_MNEMONIC_CALL) {
                const auto &rel=ins.raw.imm[0];
                if (!rel.is_relative || !rel.value.s || ins.operand_width!=64 || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
                const auto dest=std::int64_t(start)+off+rel.value.s;
                if (dest<0 || dest>=image.pe.image_size || !preserves(static_cast<std::uint32_t>(dest),depth+1)) return false;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
                if (ins.operand_count_visible!=1 || !gpr(reg(args[0])) || ins.operand_width!=64) return false;
                const bool push=m==ZYDIS_MNEMONIC_PUSH;
                if (push) sp-=8;
                for (unsigned i=0;i<live.size();++i) if (reg(args[0])==live[i]) {
                    if (push ? saved[i]!=0 : saved[i]!=sp) return false;
                    saved[i]=push ? sp : 0;
                }
                if (!push) sp+=8;
            } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                       reg(args[0])==ZYDIS_REGISTER_RSP && args[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                sp+=(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*args[1].imm.value.s;
            } else {
                if (!ordinary(ins)) return false;
                for (unsigned i=0;i<ins.operand_count_visible;++i) if (writes(args[i])) {
                    const auto r=root(reg(args[i]));
                    if (args[i].type==ZYDIS_OPERAND_TYPE_MEMORY || r==ZYDIS_REGISTER_RSP ||
                        (r==live[0] && !saved[0]) || (r==live[1] && !saved[1])) return false;
                }
            }
            if (sp>0 || sp>saved[0] || sp>saved[1]) return false;
        }
        return false;
    }
};

// Track a pointer, a zero-based index, and a bound of the form
// [base +] count * stride. Separate loads are independent sources.
struct Input {
    unsigned source=0,base=0,scale=1;
    bool pointer=false;
    unsigned argument=0;
    bool zero=false;
    unsigned owner=0,first=0,end=0;
    bool operator==(const Input &) const=default;
    bool separate_member(const Input &other) const {
        return owner && owner==other.owner && (end<=other.first || other.end<=first);
    }
    Input times(std::uint64_t k) const {
        if (!k || k>UINT32_MAX/scale || base || !source) return {};
        auto value=*this;
        value.scale*=static_cast<unsigned>(k);
        value.pointer=pointer && k==1;
        value.argument=0;
        return value;
    }
};
Input sum(Input a,Input b) {
    if (!a.source || !b.source || a.base || b.base) return {};
    if (a.source==b.source) {
        if (a.scale>UINT32_MAX-b.scale) return {};
        b.scale+=a.scale;
    } else {
        if (!a.pointer) std::swap(a,b);
        if (!a.pointer) return {};
        b.base=a.source;
    }
    b.pointer=false;
    b.argument=0;
    return b;
}

// Resolve only the induction variables and the actual memory bases.
// Inputs share load identities only at the same physical definition.
// A disagreement between two arms discards that value alone.
struct LoopOperands {
    const Image &image;
    const FunctionCode &code;
    const FunctionCFG &cfg;
    const AbiDescriptor &abi;
    const unsigned gate,first,last;

    Input argument(Reg r) const {
        const auto id=unsigned(r-ZYDIS_REGISTER_RAX);
        const auto pos=std::ranges::find(abi.gprs,id);
        if (pos==abi.gprs.end()) return {};
        const auto n=static_cast<unsigned>(pos-abi.gprs.begin())+1;
        return {n,0,1,true,n};
    }

    Input writer(unsigned pos,Reg r,unsigned &work,unsigned depth) const {
        const auto &op=code.ops.find(cfg.instructions[pos].ip)->second;
        if (op.ins.operand_count_visible<2 || !writes(op.ops[0]) ||
            root(reg(op.ops[0]))!=r || op.ops[0].size<32) return {};
        const auto input=[&](Reg x){return value(root(x),pos,work,depth+1);};
        const auto &src=op.ops[1];
        const auto m=op.ins.mnemonic;
        if (((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && reg(src)==reg(op.ops[0])) ||
            (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !src.imm.value.u)) {
            Input next;
            next.zero=true;
            return next;
        }
        const bool copy=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSXD ||
                        m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVZX;
        if (copy && reg(src)!=none) {
            auto next=input(reg(src));
            if (src.size!=64) {
                if (next.base || next.scale!=1) return {};
                next.pointer=false;
                next.argument=0;
            }
            return next;
        }
        if (copy && src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            Input next{pos+1+static_cast<unsigned>(abi.gprs.size()),0,1,src.size==64};
            if (op.ins.address_width==64 && src.mem.index==none &&
                (src.mem.segment==ZYDIS_REGISTER_DS || src.mem.segment==ZYDIS_REGISTER_SS) &&
                src.mem.disp.value>=0 && src.mem.disp.value<=INT32_MAX) {
                const auto parent=input(src.mem.base);
                if (parent.pointer) {
                    next.owner=parent.source;
                    next.first=static_cast<unsigned>(src.mem.disp.value);
                    next.end=next.first+src.size/8;
                }
            }
            return next;
        }
        if (op.ops[0].size!=64) return {};
        if (m==ZYDIS_MNEMONIC_SHL && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u<32)
            return input(r).times(1u<<src.imm.value.u);
        if (m==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible==3 &&
            op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            return input(reg(src)).times(op.ops[2].imm.value.u);
        if (m==ZYDIS_MNEMONIC_ADD) {
            const auto left=input(r);
            return sum(left,input(reg(src)));
        }
        if (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width==64 &&
            src.type==ZYDIS_OPERAND_TYPE_MEMORY && !src.mem.disp.value) {
            const auto base=input(src.mem.base),index=input(src.mem.index).times(src.mem.scale);
            auto next=src.mem.index==none ? base : src.mem.base==none ? index : sum(base,index);
            next.argument=0;
            return next;
        }
        return {};
    }

    Input value(Reg r,unsigned before,unsigned &work,unsigned depth) const {
        if (!gpr(r) || !work || depth>96) return {};
        --work;
        if (!before && !depth) return argument(r);
        using Step=BraunSSA::Step;
        const auto slot=static_cast<unsigned>(r-ZYDIS_REGISTER_RAX);
        const auto transfer=[&](unsigned pos) {
            const auto &item=cfg.instructions[pos];
            if ((pos>=first && pos<=last) || item.no_return || item.flow==Flow::Call) return Step::Barrier;
            const auto &op=code.ops.find(item.ip)->second;
            if (op.remote_label || op.non_branch_entry || !plain_branch(op.ins.mnemonic)) return Step::Barrier;
            const auto u=micro_op(image,code,item.ip,op);
            if (!u || micro::opaque(*u.ins)) return Step::Barrier;
            const auto a=u.gpr(slot);
            if (!a.written) return Step::Pass;
            return a.replaced==UINT64_MAX ? Step::Write : Step::Barrier;
        };
        BraunSSA ssa(cfg,code.ops.begin()->first,before,work,transfer,
                     depth ? BraunSSA::Point::Before : BraunSSA::Point::Fallthrough);
        if (ssa.bounded()) return {};
        const auto defs=ssa.sources();
        if (defs.unresolved) return {};
        auto result=defs.from_entry ? std::optional{argument(r)} : std::nullopt;
        for (auto pos:defs.writers) {
            const auto current=writer(pos,r,work,depth);
            if (!work || (result && *result!=current)) return {};
            result=current;
        }
        return result.value_or(Input{});
    }

    Input get(Reg r) const {
        unsigned work=2048;
        return value(root(r),gate,work,0);
    }
};

std::int64_t increment(const FunctionOp &op) {
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_INC) return 1;
    if (op.ins.operand_count_visible!=2) return 0;
    const auto &src=op.ops[1];
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width==64 && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        src.mem.base==reg(op.ops[0]) && src.mem.index==none) return src.mem.disp.value;
    if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    if (m==ZYDIS_MNEMONIC_ADD) return src.imm.value.s;
    if (m==ZYDIS_MNEMONIC_SUB) return -src.imm.value.s;
    return 0;
}

std::optional<ArrayWalk> inspect(const Image &image,const FunctionCode &code,It latch) {
    const auto test=std::prev(latch);
    auto step=std::prev(test);
    const auto &branch=latch->second;
    if (!branch.direct || !adjacent(step,test) || !adjacent(test,latch) || test->second.incoming || branch.incoming) return {};
    // Scheduling can put one independent accumulation between the pointer
    // step and its end check. A branch target here could bypass the step.
    std::array<bool,16> changed{};
    if (test->second.ins.mnemonic==ZYDIS_MNEMONIC_CMP && !increment(step->second)) {
        const auto &op=step->second;
        if (step==code.ops.begin() || op.incoming || op.no_return || !ordinary(op.ins) ||
            !adjacent(std::prev(step),step)) return {};
        for (unsigned n=0;n<op.ins.operand_count_visible;++n) {
            const auto &v=op.ops[n];
            if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) continue;
            const auto r=root(reg(v));
            if (!gpr(r) || r==reg(test->second.ops[0]) || r==reg(test->second.ops[1])) return {};
            if (writes(v)) changed[r-ZYDIS_REGISTER_RAX]=true;
        }
        --step;
    }
    const auto stride=increment(step->second);
    if (stride<=0 || stride>UINT32_MAX) return {};
    const auto cursor=reg(step->second.ops[0]);
    if (!gpr(cursor)) return {};

    const auto &condition=test->second;
    const auto m=condition.ins.mnemonic;
    const auto jump=branch.ins.mnemonic;
    const bool rotated=*branch.direct>latch->first;
    const bool count=m!=ZYDIS_MNEMONIC_CMP;
    const auto ordinary_jump=rotated ? ZYDIS_MNEMONIC_JZ : ZYDIS_MNEMONIC_JNZ;
    Reg bound;
    if (count) {
        if (jump!=ordinary_jump || (m!=ZYDIS_MNEMONIC_DEC &&
            ((m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB) || increment(condition)!=-1)) ||
            condition.ops[0].size<32) return {};
        bound=root(reg(condition.ops[0]));
    } else {
        const bool reversed=reg(condition.ops[1])==cursor;
        if (reg(condition.ops[reversed ? 1 : 0])!=cursor) return {};
        bound=reg(condition.ops[reversed ? 0 : 1]);
        const auto less=reversed ? ZYDIS_MNEMONIC_JNBE : ZYDIS_MNEMONIC_JB;
        const auto done=reversed ? ZYDIS_MNEMONIC_JBE : ZYDIS_MNEMONIC_JNB;
        if (jump!=ordinary_jump && jump!=(rotated ? done : less)) return {};
    }
    if (!gpr(bound) || bound==cursor) return {};

    // Some compilers put the increment block before the first field use.
    // An initial jump skips this block; only subsequent iterations run it.
    auto head=rotated ? std::next(latch) : code.ops.find(*branch.direct);
    if (head==code.ops.end() || head->second.incoming!=1) return {};
    auto finish=step;
    if (rotated) {
        if (step==code.ops.begin() || !adjacent(latch,head)) return {};
        unsigned budget=128;
        // A search loop can return on a match and advance on the other arm.
        for (auto i=head;i!=code.ops.end() && i->first<*branch.direct && budget;++i,--budget) {
            const auto &op=i->second;
            if (op.direct==step->first && (op.ins.mnemonic==ZYDIS_MNEMONIC_JMP ||
                op.ins.meta.category==ZYDIS_CATEGORY_COND_BR)) finish=std::next(i);
        }
        if (finish==step) return {};
    } else if (head->first>=step->first) return {};

    const auto first=rotated ? step : head;
    const auto last=rotated ? std::prev(finish) : latch;
    const auto gate=rotated ? std::prev(first) : first;
    if (code.intersects_dispatch(gate->first,std::uint64_t(last->first)+last->second.ins.length)) return {};
    if (gate->second.remote_label || gate->second.non_branch_entry) return {};
    if (rotated) {
        const auto &op=gate->second;
        if (op.incoming || op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !op.direct ||
            (op.direct!=head->first && (*op.direct<=last->first || gate==code.ops.begin() ||
             std::prev(gate)->second.direct!=head->first))) return {};
    }
    const auto &cfg=function_cfg(image,code);
    const auto &abi=abi_at(image,code.ops.begin()->first);
    const auto argument_count=abi.gprs.size();
    const LoopOperands inputs{image,code,cfg,abi,cfg.index_at(gate->first),cfg.index_at(first->first),
                              cfg.index_at(last->first)};
    const auto from=inputs.get(cursor),limit=inputs.get(bound);
    if (!limit.source || from.source==limit.source) return {};
    if (from.zero) {
        if (limit.base || limit.scale!=(count ? 1 : stride)) return {};
    } else {
        // Accept {items, count} and {begin, end} from distinct fields. A
        // length read from an object cannot make the object an element array.
        if (!from.pointer || stride==1 ||
            (limit.source>argument_count && !from.separate_member(limit))) return {};
        if (count ? (limit.base || limit.scale!=1) :
            !limit.pointer && (limit.base!=from.source || limit.scale!=stride)) return {};
    }

    // All continuing paths must reach the same update. Count incoming
    // edges independently to rule out re-entry from an apparent exit.
    Helpers helpers{image,{cursor,bound}};
    ArrayWalk result{head->first,latch->first,cursor,static_cast<std::uint32_t>(stride),{}};
    bool field=false;
    unsigned incoming=step->second.incoming,edges=1,left=128;
    for (auto i=head;i!=finish;++i) {
        const auto &[ip,op]=*i;
        if (!left-- || op.no_return) return {};
        incoming+=op.incoming;
        const auto kind=op.ins.meta.category;
        if (kind!=ZYDIS_CATEGORY_UNCOND_BR && (std::next(i)==code.ops.end() || !adjacent(i,std::next(i)))) return {};
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!plain_branch(op.ins.mnemonic) || !op.direct || !op.destination) return {};
            if (*op.direct>last->first) continue;
            if (op.direct!=step->first && *op.direct<=ip) return {};
            ++edges;
            continue;
        }
        if (kind==ZYDIS_CATEGORY_CALL) {
            if (from.zero || !op.direct || *op.direct==ip+op.ins.length || op.ins.operand_width!=64 ||
                op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !helpers.preserves(*op.direct)) return {};
            continue;
        }
        if (!ordinary(op.ins)) return {};
        for (unsigned n=0;n<op.ins.operand_count_visible;++n) {
            const auto &v=op.ops[n];
            if (writes(v)) {
                const auto r=root(reg(v));
                if (r==cursor || r==bound) return {};
                if (gpr(r)) changed[r-ZYDIS_REGISTER_RAX]=true;
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || op.ins.address_width!=64 || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA ||
                op.ins.mnemonic==ZYDIS_MNEMONIC_NOP || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS ||
                !v.size || v.size%8) continue;
            if (from.zero) {
                // The base stays fixed. Keep the original displacement:
                // it can include a header before the repeated elements.
                const auto base=v.mem.base;
                if (v.mem.index!=cursor || !gpr(base) || base==cursor || base==bound || !v.mem.scale) continue;
                const auto input=inputs.get(base);
                if (!input.pointer || input.source==limit.source) continue;
                const auto bytes=stride*v.mem.scale;
                if (bytes>UINT32_MAX || v.size/8>bytes) continue;
                if (result.index!=none && (result.base!=base || result.stride!=bytes)) return {};
                result.base=base;
                result.index=cursor;
                result.stride=static_cast<std::uint32_t>(bytes);
            } else if (v.mem.base!=cursor || v.mem.index!=none || v.mem.disp.value<0 ||
                       v.mem.disp.value+v.size/8>stride) continue;
            field|=v.size/8<result.stride;
            result.accesses.push_back(ip);
        }
    }
    if (incoming!=edges || !field || changed[result.base-ZYDIS_REGISTER_RAX]) return {};
    const auto entry=code.ops.begin()->first;
    const auto argument=inputs.get(result.base).argument;
    if (argument && !(image.is_elf() && image.has_entry() && image.pe.entry_rva==entry) &&
        (image.sysv_abi() || !image.vectorcall_entry(entry))) result.argument=argument;
    return result;
}
} // namespace

// An exact import stub can establish an ABI boundary without owning an
// unwind range. Reject interior calls and unrecognized transfers.
unsigned preserved_call_registers(const Image &image,std::uint32_t ip,const FunctionOp &op,unsigned live,unsigned &probes) {
    if (!live || image.go_code(ip) || (op.direct && image.go_code(*op.direct))) return 0;
    const bool sysv=image.sysv_abi();
    if (!op.direct || op.destination || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_width!=64 ||
        (image.has_entry() && *op.direct==image.pe.entry_rva) ||
        (!sysv && (image.vectorcall_entry(*op.direct) || !windows_user_subsystem(image.pe.subsystem)))) return 0;
    const auto owner=image.function_home(*op.direct);
    if (owner) {
        if (owner->first!=*op.direct) return 0;
    } else if (!sysv || import_thunk_name(image,*op.direct).empty()) return 0;
    for (unsigned n=0;n<16;++n) if (live&(1u<<n)) {
        const auto r=static_cast<Reg>(ZYDIS_REGISTER_RAX+n);
        if (nonvolatile_gpr(r,sysv)) {
            if (!probes) return 0;
            --probes;
            if (direct_call_preserves(image,ip,op.ins,r,true)) continue;
        }
        live&=~(1u<<n);
    }
    return live;
}

unsigned invariant_registers(const Image &image,const FunctionCode &code,std::uint32_t head,
                             unsigned back_edges,unsigned candidates) {
    if (!candidates || !back_edges || !code.back_edge || code.fragment || code.overlap || !code.partial.empty() ||
        !code.local_dispatch_closed() || !code.jumps.empty()) return 0;
    auto first=code.ops.find(head);
    if (first==code.ops.end() || first->second.incoming!=back_edges) return 0;
    // Bound both passes per candidate. Locating the last back edge lets us
    // distinguish a loop exit from a forward edge within the loop.
    auto last=first;
    unsigned budget=128;
    for (;last!=code.ops.end() && budget;++last,--budget)
        if (last->second.direct==head && --back_edges==0) break;
    if (back_edges || code.intersects_dispatch(head,std::uint64_t(last->first)+last->second.ins.length)) return 0;
    unsigned live=candidates & ~(1u<<(ZYDIS_REGISTER_RSP-ZYDIS_REGISTER_RAX));
    unsigned probes=16;
    const auto forget=[&](Reg alias) {
        const auto r=root(alias);
        if (gpr(r)) live&=~(1u<<(r-ZYDIS_REGISTER_RAX));
    };
    unsigned incoming=0,edges=0;
    const auto finish=std::next(last);
    for (auto i=first;i!=finish;++i) {
        const auto &[ip,op]=*i;
        if (op.no_return || (i!=last && !adjacent(i,std::next(i)))) return 0;
        incoming+=op.incoming;
        const auto kind=op.ins.meta.category;
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!plain_branch(op.ins.mnemonic) || !op.direct || !op.destination ||
                (*op.direct<=ip && *op.direct!=head)) return 0;
            if (*op.direct<=last->first) ++edges;
        } else if (kind==ZYDIS_CATEGORY_CALL) {
            live=preserved_call_registers(image,ip,op,live,probes);
            if (!live) return 0;
        } else {
            // For register transfers and vector math there may be no
            // hidden operands at all. In that case all GPR writes are visible.
            const bool visible=op.ins.operand_count==op.ins.operand_count_visible &&
                (kind==ZYDIS_CATEGORY_DATAXFER || kind==ZYDIS_CATEGORY_SSE || kind==ZYDIS_CATEGORY_MMX ||
                 kind==ZYDIS_CATEGORY_AVX || kind==ZYDIS_CATEGORY_AVX2 || kind==ZYDIS_CATEGORY_LOGICAL_FP);
            if (!visible && !ordinary(op.ins)) {
                const auto extension=accumulator_extension(op.ins.mnemonic);
                if (extension.source!=none) forget(extension.destination);
                else if (implicit_integer_math(op.ins)) {
                    forget(ZYDIS_REGISTER_RAX);
                    forget(ZYDIS_REGISTER_RDX);
                } else return 0;
            }
            for (unsigned n=0;n<op.ins.operand_count_visible;++n) {
                const auto &v=op.ops[n];
                if (writes(v)) forget(reg(v));
            }
        }
    }
    // Any extra entry could supply a different value for an untouched GPR.
    return incoming==edges ? live : 0;
}

std::vector<ArrayWalk> array_walks(const Image &image,const FunctionCode &code) {
    std::vector<ArrayWalk> result;
    if (!code.back_edge || code.overlap || code.fragment || !code.partial.empty() || code.ops.size()<4 ||
        !code.local_dispatch_closed() || !code.jumps.empty()) return result;
    for (auto i=std::next(code.ops.begin(),2);i!=code.ops.end();++i) {
        if (i->second.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) continue;
        if (auto walk=inspect(image,code,i)) result.push_back(std::move(*walk));
    }
    return result;
}
} // namespace dfa::native
