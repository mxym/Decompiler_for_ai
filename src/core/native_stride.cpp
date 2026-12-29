#include "native_stride.hpp"
#include "native_function.hpp"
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

struct Inputs {
    std::array<Input,16> values{};
    unsigned sources=0;
    Input get(Reg r) const { return gpr(root(r)) ? values[root(r)-ZYDIS_REGISTER_RAX] : Input{}; }
    explicit Inputs(bool sysv) {
        constexpr Reg win[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        constexpr Reg unix_regs[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                   ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        for (Reg r:sysv ? std::span<const Reg>(unix_regs) : std::span<const Reg>(win)) {
            ++sources;
            values[r-ZYDIS_REGISTER_RAX]={sources,0,1,true,sources};
        }
    }
    bool advance(const FunctionOp &op) {
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_PUSH) return true;
        if (!ordinary(op.ins)) return false;
        if (!op.ins.operand_count_visible || !writes(op.ops[0])) return true;
        const auto dst=root(reg(op.ops[0]));
        if (!gpr(dst)) return true;
        auto &result=values[dst-ZYDIS_REGISTER_RAX];
        Input next;
        if (op.ins.operand_count_visible>=2 && op.ops[0].size>=32) {
            const auto &src=op.ops[1];
            const bool copy=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSXD ||
                            m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVZX;
            if (((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && reg(src)==reg(op.ops[0])) ||
                (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !src.imm.value.u)) {
                next.zero=true;
            } else if (copy && reg(src)!=none) {
                next=get(reg(src));
                if (src.size!=64) {
                    if (next.base || next.scale!=1) next={};
                    next.pointer=false;
                    next.argument=0;
                }
            } else if (copy && src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                next={++sources,0,1,src.size==64};
                const auto parent=get(src.mem.base);
                if (parent.pointer && op.ins.address_width==64 && src.mem.index==none &&
                    (src.mem.segment==ZYDIS_REGISTER_DS || src.mem.segment==ZYDIS_REGISTER_SS) &&
                    src.mem.disp.value>=0 && src.mem.disp.value<=INT32_MAX) {
                    next.owner=parent.source;
                    next.first=static_cast<unsigned>(src.mem.disp.value);
                    next.end=next.first+src.size/8;
                }
            } else if (op.ops[0].size==64) {
                if (m==ZYDIS_MNEMONIC_SHL && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u<32)
                    next=result.times(1u<<src.imm.value.u);
                if (m==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible==3 &&
                    op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    next=get(reg(src)).times(op.ops[2].imm.value.u);
                if (m==ZYDIS_MNEMONIC_ADD) next=sum(result,get(reg(src)));
                if (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width==64 &&
                    src.type==ZYDIS_OPERAND_TYPE_MEMORY && !src.mem.disp.value) {
                    const auto base=get(src.mem.base),index=get(src.mem.index).times(src.mem.scale);
                    next=src.mem.index==none ? base : src.mem.base==none ? index : sum(base,index);
                    next.argument=0;
                }
            }
        }
        result=next;
        return true;
    }
};

// A cold table may straddle a loop in address order. Follow only actual
// predecessors of the preheader, joining registers individually. Incoming
// counts include every table slot, but a repeated source instruction has a
// single value. Distinct loads receive different identities across arms.
struct PrefixGraph {
    struct Source { It from; unsigned count; };
    std::map<std::uint32_t,std::vector<Source>> edges;

    void link(const FunctionCode &code) {
        for (auto it=code.ops.begin();it!=code.ops.end();++it) {
            const auto &op=it->second;
            const auto category=op.ins.meta.category;
            if (category!=ZYDIS_CATEGORY_COND_BR && category!=ZYDIS_CATEGORY_UNCOND_BR) continue;
            if (op.direct && op.destination) edges[*op.direct].push_back({it,1});
            else if (const auto table=code.switches.find(it->first);table!=code.switches.end())
                table->second.each_transfer([&](auto ip,unsigned count) { edges[ip].push_back({it,count}); });
        }
    }

    bool before(const Image &image,const FunctionCode &code,It first,It last,It gate,Inputs &inputs) const {
        if (gate==code.ops.begin()) return true;
        unsigned next=inputs.sources,work=96;
        std::map<std::uint32_t,std::optional<Inputs>> after;
        const auto falls=[&](It a,It b) {
            return adjacent(a,b) && !a->second.as_flow(a->first,image.pe.subsystem).stops();
        };
        const auto visit=[&](const auto &self,It it) -> const Inputs * {
            const auto &[ip,op]=*it;
            if (!work || op.no_return || op.non_branch_entry || op.remote_label ||
                (ip>=first->first && ip<=last->first)) return nullptr;
            --work;
            const auto [saved,fresh]=after.try_emplace(ip);
            if (!fresh) return saved->second ? &*saved->second : nullptr; // reject cycles
            Inputs state=inputs;
            bool joined=false;
            const auto merge=[&](It parent) {
                const auto *incoming=self(self,parent);
                if (!incoming) return false;
                if (!joined) state=*incoming;
                else for (unsigned i=0;i<state.values.size();++i)
                    if (state.values[i]!=incoming->values[i]) state.values[i]={};
                joined=true;
                return true;
            };
            if (it!=code.ops.begin() && falls(std::prev(it),it) && !merge(std::prev(it))) return nullptr;
            unsigned seen=0;
            if (const auto at=edges.find(ip);at!=edges.end()) for (const auto &edge:at->second) {
                if (!merge(edge.from)) return nullptr;
                seen+=edge.count;
            }
            if (seen!=op.incoming || joined!=(it!=code.ops.begin())) return nullptr;
            state.sources=next;
            const auto cat=op.ins.meta.category;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!plain_branch(op.ins.mnemonic) || (!op.direct && !code.switches.contains(ip))) return nullptr;
            } else if (!state.advance(op)) return nullptr;
            next=state.sources;
            saved->second=state;
            return &*saved->second;
        };
        const auto prev=std::prev(gate);
        if (!falls(prev,gate)) return false;
        const auto *state=visit(visit,prev);
        if (!state) return false;
        inputs=*state;
        return true;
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

std::optional<ArrayWalk> inspect(const Image &image,const FunctionCode &code,It latch,const PrefixGraph &graph) {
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

    Inputs inputs(image.sysv_abi());
    const auto argument_count=inputs.sources;
    const auto first=rotated ? step : head;
    const auto last=rotated ? std::prev(finish) : latch;
    const auto gate=rotated ? std::prev(first) : first;
    if (code.intersects_dispatch(gate->first,std::uint64_t(last->first)+last->second.ins.length)) return {};
    unsigned prefix=96;
    if (!code.switches.empty()) {
        if (rotated) {
            const auto &op=gate->second;
            if (op.incoming || op.non_branch_entry || op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !op.direct ||
                (op.direct!=head->first && (*op.direct<=last->first || gate==code.ops.begin() ||
                 std::prev(gate)->second.direct!=head->first))) return {};
        }
        if (!graph.before(image,code,first,last,gate,inputs)) return {};
    } else for (auto i=code.ops.begin();i!=first;++i) {
        const auto &op=i->second;
        if (!prefix-- || op.incoming || op.no_return) return {};
        if (i==gate) {
            // Either JMP head, or Jcc head immediately followed by JMP exit.
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !op.direct) return {};
            if (op.direct!=head->first && (*op.direct<=last->first || i==code.ops.begin() ||
                std::prev(i)->second.direct!=head->first)) return {};
        } else {
            if (!adjacent(i,std::next(i))) return {};
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                const bool enters=rotated && std::next(i)==gate && op.direct==head->first;
                if (!plain_branch(op.ins.mnemonic) || !op.direct || (!enters && *op.direct<=last->first)) return {};
            } else if (!inputs.advance(op)) return {};
        }
    }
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
    PrefixGraph graph;
    if (!code.switches.empty()) graph.link(code);
    for (auto i=std::next(code.ops.begin(),2);i!=code.ops.end();++i) {
        if (i->second.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) continue;
        if (auto walk=inspect(image,code,i,graph)) result.push_back(std::move(*walk));
    }
    return result;
}
} // namespace dfa::native
