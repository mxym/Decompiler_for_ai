#include "native_sysv.hpp"
#include "native_known_query.hpp"
#include "native_memory_ssa.hpp"
#include "native_abi_inputs.hpp"
#include "native_micro_ir.hpp"
#include "native_abi_frame.hpp"
#include "native_entry_reads.hpp"
#include "native_function.hpp"
#include "native_runtime_contract.hpp"
#include "native_sysv_variadic.hpp"
#include "native_xmm.hpp"
#include <bit>
#include <climits>
#include <deque>
#include <utility>

namespace dfa::native {
void SysVCall::append_inputs(std::string &text,unsigned position) const {
    for (unsigned i=0;i<vectors.size() && vectors[i];++i) {
        if (before[i]!=position) continue;
        if (!text.empty()) text+=",";
        text+=xmm_part({i,vectors[i]==32 ? 1u : 3u});
    }
    if (position) return;
    for (const auto &slot:stack) {
        if (!text.empty()) text+=",";
        text+="mem"+std::to_string(slot.read_bits)+"[rsp";
        if (slot.offset) text+="+"+std::to_string(slot.offset);
        text+="]";
    }
}

namespace {
using U32=std::uint32_t;
using U8=std::uint8_t;
using Operand=ZydisDecodedOperand;
using Instruction=ZydisDecodedInstruction;
constexpr auto gprs=sysv64_abi.gprs;
constexpr bool scalar(unsigned bits) {return bits==8 || bits==16 || bits==32 || bits==64;}

// The masks are byte-granular for GPRs and dword-granular for SIMD.
// RAX, R10 and R11 are checked for non-standard live-ins (including AL).
struct Mask {
    std::array<U8,24> bits{};
    U8 &operator[](unsigned i) {return bits[i];}
    U8 operator[](unsigned i) const {return bits[i];}
    static Mask full() {
        Mask m;
        for (auto v=sysv64_abi.volatile_gpr;v;v&=v-1) m[std::countr_zero(v)]=255;
        std::fill_n(m.bits.begin()+16,sysv64_abi.vectors,U8(15));
        return m;
    }
    U32 positions() const {
        U32 result=0;
        for (unsigned i=0;i<bits.size();++i) if (bits[i]) result|=1u<<i;
        return result;
    }
    bool covers(const Mask &used) const {
        for (unsigned i=0;i<bits.size();++i) if (used[i]&~bits[i]) return false;
        return true;
    }
    bool operator==(const Mask &) const=default;
};
const Mask all=Mask::full();
constexpr U32 arguments=sysv64_abi.arguments();

// Only union at a join. In particular, a recursive edge never certifies
// its own return. Pass bits need a path to an actual RET. This computes
// a least fixed point across both ordinary and tail edges.
struct Effects {
    Mask uses,changes,passes;
    bool returns=false,store=false,stack=false;
    // A register-to-register MOVAPS may be carrying a scalar result.
    // Retain unresolved return lanes separately from arithmetic, memory
    // and control consumers, which always demand the exact bytes.
    std::array<U8,8> returned{};
    bool operator==(const Effects &) const=default;
    static Effects identity() {return {{},{},all,true};}
    void merge(const Effects &other) {
        for (unsigned i=0;i<uses.bits.size();++i) {
            uses[i]|=other.uses[i];
            changes[i]|=other.changes[i];
            passes[i]|=other.passes[i];
            if (i>=16) returned[i-16]|=other.returned[i-16];
        }
        returns|=other.returns;
        store|=other.store;
        stack|=other.stack;
    }
    Effects then(const Effects &next) const {
        if (!returns) return *this;
        auto result=*this;
        for (unsigned i=0;i<uses.bits.size();++i) {
            result.uses[i]|=passes[i]&next.uses[i];
            result.changes[i]|=next.changes[i];
            result.passes[i]&=next.passes[i];
            if (i>=16) result.returned[i-16]|=passes[i]&next.returned[i-16];
        }
        result.returns=next.returns;
        result.store|=next.store;
        result.stack|=next.stack;
        return result;
    }
};

bool effects(const Image &image,const FlowInstruction &op,const Instruction &ins,const Operand *v,Effects &out) {
    EntryReads reads(sysv64_abi);
    EntryReads::Live live;
    std::copy(all.bits.begin(),all.bits.end(),live.lanes.begin());
    EntryReads::Registers regs;
    if (!reads.inspect(image,op,live,ins,v,&regs)) return false;
    out.returns=true;
    for (unsigned i=0;i<regs.count;++i) out.uses[regs.uses[i].id]|=U8(regs.uses[i].live);
    for (unsigned i=0;i<all.bits.size();++i) {
        out.passes[i]=live[i];
        out.changes[i]=all[i]&~live[i];
    }
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto &a=v[i];
        if (!(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (i<ins.operand_count_visible && !frame_slot(a,ins.address_width)) out.store=true;
        } else if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && !(a.actions&ZYDIS_OPERAND_ACTION_WRITE)) {
            const auto id=gpr_number(a.reg.value);
            if (id>=0) out.passes[id]=all[id];
            else if (xmm_id(a.reg.value)>=0) return false;
        }
    }
    return true;
}

using Frame=AbiFrame;

struct Proof {
    Effects effects;
    std::map<U32,U8> stack;
    std::string import;
    U8 integer_slots=0;
    std::array<U8,8> before{};
    std::optional<U8> variadic_al;
};

// A name or a jump through memory alone is insufficient. The ELF
// loader must have verified provider, symbol version and relocation.
std::optional<Proof> import_proof(const Image &image,U32 ip,bool thunk) {
    auto verified=sysv_runtime_import(image,ip,thunk);
    if (!verified) return {};
    Proof p;
    p.import=std::move(verified->label);
    auto &e=p.effects;
    e.returns=true;
    e.changes=all;
    // The two register banks advance independently. Save the source
    // order only for an actual verified declaration. An inferred call
    // continues to expose the two physical banks separately.
    unsigned integer=0,vector=0;
    for (const char arg:verified->inputs) {
        if (arg=='s' || arg=='d') {
            if (vector==8) return {};
            p.before[vector]=U8(integer+1);
            e.uses[16+vector++]=arg=='s' ? 1 : 3;
        } else {
            if (integer==gprs.size()) return {};
            const auto mask=arg=='b' ? 1 : arg=='w' ? 3 : arg=='i' ? 15 :
                              (arg=='q' || arg=='p') ? 255 : 0;
            if (!mask) return {};
            if (arg!='p') p.integer_slots|=U8(1u<<integer);
            e.uses[gprs[integer++]]=U8(mask);
        }
    }
    for (unsigned i=0;i<vector;++i) if (p.before[i]>integer) p.before[i]=0;
    return p;
}

using Budget=AbiBudget;

// Follow only independently bounded, non-overlapping functions. The
// graph is private to one target proof, including every SCC member.
class SysVBody {
    struct Node : AbiEquation<Node> {
        U32 ip=0,owner=0,end=0;
        Frame frame;
        Effects local,summary;
        Node *next=nullptr,*branch=nullptr,*callee=nullptr;
        int copy_from=-1,vector_dst=-1;
        bool scalar_result=false;
        unsigned length=0;
    };
    const Image &image;
    Budget &work;
    std::map<U32,Node> nodes;
    std::deque<Node *> pending;
    Proof result;
    bool nested_call=false;

    Node *add(U32 ip,U32 owner,U32 end,Frame frame,Node *user) {
        if (ip<owner || ip>=end || !work.spend()) return nullptr;
        auto [it,inserted]=nodes.try_emplace(ip);
        auto &n=it->second;
        if (!inserted) {
            if (n.owner!=owner || n.end!=end || n.frame!=frame) return nullptr;
        } else {
            if (it!=nodes.begin()) {
                const auto &prev=std::prev(it)->second;
                if (ip-prev.ip<prev.length) return nullptr;
            }
            n.ip=ip;n.owner=owner;n.end=end;n.frame=frame;
            pending.push_back(&n);
        }
        if (user) user->depends(n);
        return &n;
    }
    Node *function(U32 entry,Node *user) {
        if (!work.spend(4) || abi_at(image,entry).id!=AbiId::SysV64 || (image.has_entry() && entry==image.pe.entry_rva)) return nullptr;
        const auto range=image.function_range(entry);
        if (!range || range->first!=entry) return nullptr;
        return add(entry,entry,range->second,{},user);
    }
    bool frame_operands(Frame frame,const Instruction &ins,const Operand *v,Effects &access) {
        if (address_hint(ins)) return true;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (!(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
                const auto id=gpr_number(a.reg.value);
                if (id!=4 && (id!=5 || frame.bp==Frame::none)) continue;
                // Reject aliases of the incoming argument area.
                if ((ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                     (v[0].reg.value==ZYDIS_REGISTER_RBP || v[0].reg.value==ZYDIS_REGISTER_RSP)) ||
                    (id==4 && !i && (ins.mnemonic==ZYDIS_MNEMONIC_ADD || ins.mnemonic==ZYDIS_MNEMONIC_SUB)))
                    continue;
                return false;
            }
            if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            for (auto r:{a.mem.index,a.mem.base}) {
                if (gpr_number(r)!=4 && gpr_number(r)!=5) continue;
                if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (v[0].reg.value==ZYDIS_REGISTER_RSP || v[0].reg.value==ZYDIS_REGISTER_RBP)) continue;
                if (!frame_slot(a,ins.address_width) || bit_string_index(ins,v)) return false;
                const auto addr=frame.address(a);
                if (addr==Frame::none || !a.size || a.size%8) return false;
                if (addr+int(a.size/8)<=0) continue;
                if (addr<int(sysv64_abi.entry_stack()) || addr%8 || a.actions!=ZYDIS_OPERAND_ACTION_READ || !scalar(a.size)) return false;
                access.stack=true;
                auto &bits=result.stack[U32(addr)-AbiDescriptor::word];
                bits=std::max(bits,U8(a.size));
            }
        }
        return true;
    }
    bool decode(Node &n) {
        Instruction ins;
        Operand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!work.spend() || !intel_decoder().read_data(image.at(n.ip,true),ins,v) || ins.length>n.end-n.ip ||
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
        const auto following=nodes.upper_bound(n.ip);
        if (following!=nodes.end() && following->first-n.ip<ins.length) return false;
        n.length=ins.length;
        const auto after=n.ip+ins.length;
        const auto m=ins.mnemonic;
        auto frame=n.frame;
        if (m==ZYDIS_MNEMONIC_RET) {
            if (frame.sp || ins.operand_count_visible || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            n.local=Effects::identity();
            return true;
        }
        const bool conditional=ins.meta.category==ZYDIS_CATEGORY_COND_BR;
        const bool call=m==ZYDIS_MNEMONIC_CALL, jump=m==ZYDIS_MNEMONIC_JMP;
        if (call || jump || conditional) {
            if (ins.operand_count_visible!=1) return false;
            if (v[0].type==ZYDIS_OPERAND_TYPE_MEMORY && !conditional) {
                if (call ? !sysv64_abi.call_frame(frame.sp) : frame.sp!=0) return false;
                auto imported=import_proof(image,n.ip,jump);
                if (!imported) return false;
                n.local=imported->effects;
            } else {
                if (v[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                    !v[0].imm.is_relative || !ins.raw.imm[0].is_relative) return false;
                const auto address=std::int64_t(after)+v[0].imm.value.s;
                if (address<0 || address>UINT32_MAX) return false;
                const U32 target=U32(address);
                if (conditional && !effects(image,{n.ip,target,ins.length,Flow::Conditional},ins,v,n.local)) return false;
                if (!conditional) n.local=Effects::identity();
                if (!call && target>=n.owner && target<n.end) {
                    n.branch=add(target,n.owner,n.end,frame,&n);
                    if (!n.branch) return false;
                } else {
                    if (conditional || (call ? !sysv64_abi.call_frame(frame.sp) : frame.sp!=0)) return false;
                    if (auto imported=import_proof(image,target,true)) n.local=imported->effects;
                    else {
                        nested_call|=call;
                        n.callee=function(target,&n);
                        if (!n.callee) return false;
                    }
                }
            }
            if (jump) return true;
        } else {
            if (terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_RET ||
                !frame_operands(frame,ins,v,n.local) || !frame.step(ins,v) ||
                !effects(image,{n.ip,UINT32_MAX,ins.length},ins,v,n.local)) return false;
            if (ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (v[0].actions&ZYDIS_OPERAND_ACTION_WRITE)) {
                const auto dst=xmm_id(v[0].reg.value);
                if (dst>=0 && dst<8) {
                    n.vector_dst=dst;
                    n.scalar_result=xmm_scalar_result_bits(ins)!=0 && (n.local.changes[16+dst]&1);
                    if (xmm_full_copy(ins) && v[0].size==128 && ins.operand_count_visible==2 &&
                        v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        const auto src=xmm_id(v[1].reg.value);
                        if (src>=0 && src<8 && dst!=src) {
                            n.copy_from=src;
                            n.local.uses[16+src]=0;
                        }
                    }
                }
            }
        }
        n.next=add(after,n.owner,n.end,frame,&n);
        return n.next!=nullptr;
    }
    static bool update(Node &n) {
        auto next=n.next ? n.next->summary : Effects::identity();
        if (n.branch) {
            if (n.next) next.merge(n.branch->summary);
            else next=n.branch->summary;
        }
        if (n.callee) next=n.callee->summary.then(next);
        auto updated=n.local.then(next);
        if (n.scalar_result) updated.returned[n.vector_dst]=0;
        if (n.copy_from>=0) {
            const auto dst=n.vector_dst,src=n.copy_from;
            updated.uses[16+src]|=next.uses[16+dst];
            updated.returned[src]|=next.returned[dst];
            if ((sysv64_abi.result_xmm&(1u<<dst)) && (next.passes[16+dst]&1)) updated.returned[src]|=next.passes[16+dst];
        }
        if (updated==n.summary) return false;
        n.summary=updated;
        return true;
    }
public:
    SysVBody(const Image &image,Budget &work):image(image),work(work) {}
    std::optional<Proof> inspect(U32 entry) {
        const auto root=function(entry,nullptr);
        if (!root) return {};
        while (!pending.empty()) {
            auto &n=*pending.front();
            pending.pop_front();
            if (!decode(n)) return {};
        }
        if (!solve_abi(*root,work,update) || !root->summary.returns) return {};
        // A restored tail uses the same argument area. A nested CALL
        // uses its own. Do not project any reads from the latter into
        // the outer frame, even through a cycle or sibling tail.
        if (nested_call && !result.stack.empty()) {
            for (const auto &[ip,n]:nodes) if (n.callee && n.next) {
                if (!work.spend() || !n.callee->summary.returns || n.callee->summary.stack) return {};
            }
        }
        result.effects=root->summary;
        for (unsigned i=0;i<result.effects.returned.size();++i)
            result.effects.uses[16+i]|=result.effects.returned[i];
        if (result.effects.uses[0] || result.effects.uses[10] || result.effects.uses[11]) return {};
        return std::move(result);
    }
};

class Targets {
    const Image &image;
    Budget budget;
    AbiSummaryCache<std::shared_ptr<const Proof>,5> cache;
public:
    Targets(const Image &image,std::size_t count)
        :image(image),budget{4096u+unsigned(std::min<std::size_t>(count,8192))*48u} {}
    std::shared_ptr<const Proof> variadic(U32 entry,U8 al,
            const std::array<std::optional<std::uint64_t>,16> &constants) {
        if (al>8 || !budget.remaining) return {};
        const auto allowance=std::min(budget.remaining,4096u);
        auto work=allowance;
        auto result=sysv_detail::VariadicFrame(image,constants,work,al).inspect(entry);
        budget.spend(allowance-work);
        if (!result) return {};
        auto proof=std::make_shared<Proof>();
        proof->variadic_al=al;
        proof->stack=std::move(result->stack);
        proof->effects.uses.bits=result->reads;
        proof->effects.returns=true;
        proof->effects.changes=all;
        return proof;
    }
    // An open callee may consume a value prepared before another call.
    // Observe only mandatory reads. A known AL can prove conditional
    // vector spills, never a variadic argument count or type.
    Mask prefix(U32 entry,std::optional<U8> al,bool &test_al) {
        Mask seen;
        if (!budget.spend(4) || image.go_code(entry)) return seen;
        const auto range=image.function_range(entry);
        if (!range || range->first!=entry) return seen;
        EntryReads reads(sysv64_abi);
        auto live=reads.initial();
        bool tested=false;
        auto work=std::min<unsigned>(budget.remaining,64);
        for (auto ip=entry;ip<range->second && work && budget.spend();--work) {
            Instruction ins;
            Operand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length>range->second-ip ||
                terminal_instruction(ins,image.pe.subsystem)) break;
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) {
                if (!tested || !al || (*al ? ins.mnemonic!=ZYDIS_MNEMONIC_JZ : ins.mnemonic!=ZYDIS_MNEMONIC_JNZ))
                    break;
                tested=false;
            } else {
                EntryReads::Registers regs;
                if (!reads.inspect(image,{ip,UINT32_MAX,ins.length},live,ins,v,&regs)) break;
                for (unsigned i=0;i<regs.count;++i) seen[regs.uses[i].id]|=U8(regs.uses[i].live);
                tested=ins.mnemonic==ZYDIS_MNEMONIC_TEST && ins.operand_count_visible==2 &&
                    v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    v[0].reg.value==ZYDIS_REGISTER_AL && v[1].reg.value==ZYDIS_REGISTER_AL;
                if (tested && al) test_al=true;
                for (unsigned i=0;i<ins.operand_count;++i)
                    if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v[i].reg.value)==0 &&
                        (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) al.reset();
            }
            ip+=ins.length;
        }
        return seen;
    }
    std::shared_ptr<const Proof> get(U32 ip,const FunctionOp &op) {
        if (!budget.spend() || op.no_return) return {};
        if (!op.direct) {
            auto proof=import_proof(image,ip,op.ins.mnemonic==ZYDIS_MNEMONIC_JMP);
            return proof ? std::make_shared<Proof>(std::move(*proof)) : nullptr;
        }
        const auto entry=*op.direct;
        const AbiTarget key{entry,AbiId::SysV64};
        const auto allowance=std::min(budget.remaining,4096u);
        if (const auto hit=cache.find(key,allowance,budget.remaining)) return *hit;
        Budget work{allowance};
        if (!work.spend()) return {};
        auto proof=import_proof(image,entry,true);
        if (!proof) proof=SysVBody(image,work).inspect(entry);
        auto result=proof ? std::make_shared<Proof>(std::move(*proof)) : nullptr;
        const auto cost=allowance-work.remaining;
        cache.store(key,allowance,cost,result);
        budget.spend(cost);
        return result;
    }
};

struct Step {
    U32 ip;
    const FunctionOp &op;
    Effects access;
    std::shared_ptr<const Proof> target;
    U32 after=0,upper_after=0;
    bool transfer=false,tail=false,valid=false,prefix=false;
    bool external() const {return transfer || tail;}
};

bool registers(const Proof &p,SysVCall &physical,FunctionCode::KnownCall &site,U32 &holes,unsigned &vectors) {
    physical.import=p.import;
    physical.integer_slots=p.integer_slots;
    physical.before=p.before;
    physical.variadic_al=p.variadic_al;
    const auto &reads=p.effects.uses;
    for (unsigned i=0;i<gprs.size();++i) {
        const auto bytes=reads[gprs[i]];
        if (!bytes) continue;
        // A missing middle position can be optimized away. Keep
        // the later physical inputs explicit, never fill the hole.
        while (site.count<i) {
            holes|=1u<<gprs[site.count++];
            site.incomplete=true;
        }
        if (bytes==255) site.wide|=1u<<i;
        else if (bytes==3) site.words|=1u<<i;
        else if (bytes==1) site.bytes|=1u<<i;
        else if (bytes!=15) return false;
        site.inputs|=U8(1u<<i);
        site.count=U8(i+1);
    }
    for (unsigned i=0;i<physical.vectors.size();++i) {
        const auto lanes=reads[16+i];
        if (!lanes) continue;
        if (i!=vectors || (lanes!=1 && lanes!=3)) return false;
        physical.vectors[vectors++]=lanes==1 ? 32 : 64;
    }
    return true;
}

// Constant facts for fixed and variadic calls. A value is useful only together
// with all the instructions that established it. Lose the fact on a
// conditional/partial overwrite, a non-unanimous join, or a long proof.
// This is a lattice bound, independent of any query or cache history.
struct Constants {
    using Value=SysVCall::Constant;
    std::array<Value,12> values{};
    U32 known=0;

    static bool add(Value &v,U32 ip) {
        for (unsigned j=0;j<v.size;++j) if (v.sources[j]==ip) return true;
        if (v.size==v.sources.size()) return false;
        v.sources[v.size++]=ip;
        return true;
    }

    // Prebinding a variadic callee and publishing a value at its call
    // must observe the same writes and joins. AL survives an AH write
    // even if that write kills a known RAX.
    std::optional<U8> al;
    void forget() {known=0; al.reset();}
    unsigned weight() const {return 0;}
    std::array<std::optional<std::uint64_t>,16> snapshot() const {
        std::array<std::optional<std::uint64_t>,16> out{};
        for (auto mask=known;mask;mask&=mask-1) {
            const auto i=std::countr_zero(mask);
            out[i]=values[i].value;
        }
        return out;
    }
    bool advance(const Image &image,const FunctionCode &code,const Step &s) {
        if (!s.valid || s.external()) {forget();return true;}
        const auto physical=micro_op(image,code,s.ip,s.op);
        if (!physical) {forget();return true;}
        advance(image,s,s.op.ins,physical.operands);
        return true;
    }

    bool merge(const Constants &other) {
        const auto old=known;
        known&=other.known;
        bool changed=old!=known;
        if (al && al!=other.al) {al.reset();changed=true;}
        for (auto mask=known;mask;mask&=mask-1) {
            const auto i=std::countr_zero(mask);
            auto &to=values[i];
            const auto &from=other.values[i];
            if (to.value!=from.value) {
                known&=~(1u<<i);
                changed=true;
                continue;
            }
            const auto n=to.size;
            for (unsigned j=0;j<from.size;++j) if (!add(to,from.sources[j])) {
                known&=~(1u<<i);
                changed=true;
                break;
            }
            changed|=n!=to.size;
        }
        return changed;
    }

    void advance(const Image &image,const Step &s,const Instruction &ins,std::span<const Operand> operands) {
        const auto *v=operands.data();
        const int dst=ins.operand_count_visible>=1 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
            gpr_number(v[0].reg.value) : -1;
        Value next{};
        if (dst>=0 && dst<int(values.size()) && (all[dst]&1) && ins.operand_count_visible==2 &&
            (v[0].actions&ZYDIS_OPERAND_ACTION_WRITE) && !s.op.names) {
            if (auto lit=direct_gpr_literal(ins,v)) {
                if (image.loader_unchanged(s.ip,ins.length)) {
                    next.value=*lit;
                    add(next,s.ip);
                }
            } else if (known && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && (v[0].size==32 || v[0].size==64) &&
                v[0].size==v[1].size && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY) {
                const auto from=gpr_number(v[1].reg.value);
                if (from>=0 && (known&(1u<<from))) {
                    next=values[from];
                    if (v[0].size==32) next.value=U32(next.value);
                    if (!add(next,s.ip)) next.size=0;
                }
            }
        }
        if (known) for (const auto &a:operands) {
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto n=gpr_number(a.reg.value);
            if (n>=0) known&=~(1u<<n);
        }
        if (s.access.changes[0]&1) al.reset();
        if (next.size) {
            known|=1u<<dst;
            values[dst]=next;
            if (!dst) al=U8(next.value);
        } else if (!dst && ins.operand_count_visible==2 && v[0].reg.value==ZYDIS_REGISTER_AL &&
                   ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                   !s.op.names && image.loader_unchanged(s.ip,ins.length)) al=U8(v[1].imm.value.u);
    }

    void save(SysVCall &call,U32 row,U32 pc,U32 inputs) const {
        if (!known) return;
        for (unsigned i=0;i<gprs.size();++i) {
            if (!(inputs&(1u<<i)) || !(known&(1u<<gprs[i]))) continue;
            auto v=values[gprs[i]];
            // A visible setup carries its own assignment and location.
            const auto here=[&](U32 at){return at>=row && at<pc;};
            if (std::any_of(v.sources.begin(),v.sources.begin()+v.size,here)) continue;
            v.slot=U8(i);
            call.constants.push_back(v);
        }
    }
};

struct SubmittedFrame {
    Frame frame;
    bool prologue=true;
    std::map<int,U8> stores;
    void forget() {frame.sp=Frame::none;stores.clear();}

    // A stack slot has to be available at the same physical address on
    // *every* edge. The arguments themselves need not have equal values.
    // A competing setter on just one edge is enough to block closure.
    bool merge(const SubmittedFrame &other) {
        if (frame.sp==Frame::none) return false;
        if (frame.sp!=other.frame.sp) {
            frame.sp=Frame::none;
            stores.clear();
            return true;
        }
        bool changed=false;
        const auto update=[&](auto &dst,auto value) {
            if (dst==value) return;
            dst=value;
            changed=true;
        };
        if (frame.bp!=other.frame.bp) update(frame.bp,Frame::none);
        update(prologue,prologue||other.prologue);
        auto p=other.stores.begin();
        for (auto it=stores.begin();it!=stores.end();) {
            while (p!=other.stores.end() && p->first<it->first) ++p;
            if (p==other.stores.end() || p->first!=it->first) {
                it=stores.erase(it);
                changed=true;
            } else {
                update(it->second,std::min(it->second,p->second));
                ++it;
            }
        }
        return changed;
    }

    void store(int address,unsigned bits,bool exact) {
        if (address==Frame::none || !bits || bits%8) {stores.clear();return;}
        const auto end=address+int(bits/8);
        auto it=stores.lower_bound(address);
        if (it!=stores.begin()) {
            auto prev=std::prev(it);
            if (prev->first+int(prev->second/8)>address) stores.erase(prev);
        }
        while (it!=stores.end() && it->first<end) it=stores.erase(it);
        if (exact && (scalar(bits) || bits==128) && !(address%8) && end<=0 && address>=frame.sp)
            stores.emplace(address,U8(bits));
    }
    bool advance(const Instruction &ins,std::span<const Operand> v,const Effects &access,const Mask &available) {
        const auto m=ins.mnemonic;
        const auto sp=frame.sp;
        const auto before=frame;
        if (!frame.step(ins,v.data(),true)) return false;
        if (frame.sp>sp) stores.erase(stores.begin(),stores.lower_bound(frame.sp));
        if (m==ZYDIS_MNEMONIC_PUSH) {
            const bool value=v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (!prologue && available.covers(access.uses));
            store(frame.sp,64,value);
        } else if (m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_LEAVE) {
            for (unsigned i=0;i<v.size();++i) if (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto &a=v[i];
                if (frame_slot(a,ins.address_width) && !bit_string_index(ins,v.data())) {
                    store(before.address(a),a.size,!i && a.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        (m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,v.data())) && available.covers(access.uses));
                } else if (a.mem.base!=ZYDIS_REGISTER_RIP) stores.clear();
            }
        }
        if (m!=ZYDIS_MNEMONIC_PUSH && m!=ZYDIS_MNEMONIC_ENDBR64 &&
            !address_hint(ins) && !(m==ZYDIS_MNEMONIC_MOV && v.size()>=2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP))
            prologue=false;
        return true;
    }
    bool submitted(const Proof &p,SysVCall &physical) const {
        for (const auto &[offset,bits]:p.stack) {
            if (offset!=physical.stack.size()*8 || offset>unsigned(-std::int64_t(frame.sp))) return false;
            const auto address=frame.sp+int(offset);
            auto store=stores.upper_bound(address);
            if (store==stores.begin()) return false;
            --store;
            if (store->first+int(store->second/8)<address+int(bits/8)) return false;
            physical.stack.push_back({offset,bits,store->second});
        }
        return true;
    }
};

// A preparation belongs to this CALL only when it supplies bytes that
// the callee actually reads. Optimizers may pre-load values for later
// calls. Each extra assignment needs a later use and a no-write proof.
struct SysVInputs {
    SubmittedFrame stack;
    Mask available=all;
    Constants constants;
    U32 pending=0,zeroed=0;
    SysVInputs() {available[0]=available[10]=available[11]=0;}

    unsigned weight() const {return unsigned(stack.stores.size());}
    void forget() {stack.forget();}

    bool merge(const SysVInputs &other) {
        bool changed=stack.merge(other.stack);
        if (stack.frame.sp==Frame::none) return changed;
        changed|=constants.merge(other.constants);
        const auto update=[&](auto &dst,auto value) {
            if (dst==value) return;
            dst=value;
            changed=true;
        };
        for (unsigned i=0;i<all.bits.size();++i)
            update(available[i],U8(available[i]&other.available[i]));
        update(pending,pending|other.pending);
        update(zeroed,zeroed&other.zeroed);
        return changed;
    }
    bool advance(const Image &image,const FunctionCode &code,const Step &step) {
        if (stack.frame.sp==Frame::none) return false;
        if (step.transfer) {
            constants.forget();
            stack.stores.clear();
            stack.prologue=false;
            if (!step.target) {pending=zeroed=0;available={};return true;}
            pending&=~(step.access.uses.positions()|step.access.changes.positions());
            zeroed&=pending;
            for (unsigned i=0;i<all.bits.size();++i) available[i]&=~step.access.changes[i];
            return true;
        }
        if (!step.valid) return false;
        const auto &op=step.op;
        const auto physical=micro_op(image,code,step.ip,op);
        if (!physical) return false;
        const auto v=physical.operands;
        auto ins=op.ins;
        ins.operand_count=U8(v.size());
        const auto m=ins.mnemonic;
        if (!stack.advance(ins,v,step.access,available)) return false;
        constants.advance(image,step,ins,v);
        pending&=~(step.access.uses.positions()|step.access.changes.positions());
        zeroed&=pending;
        // Implicit cursor updates (for example REP MOVSB) are not
        // evidence of additional argument preparation.
        for (unsigned i=0;i<ins.operand_count_visible && m!=ZYDIS_MNEMONIC_POP;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            int id=gpr_number(v[i].reg.value);
            if (id<0) {
                const auto x=xmm_id(v[i].reg.value);
                if (x<0 || x>=8) continue;
                id=16+x;
                if (!i && xmm_write(ins,v.data(),15).zero==15) zeroed|=1u<<id;
            }
            if (step.access.changes[id]) pending|=arguments&(1u<<id);
        }
        for (unsigned i=0;i<all.bits.size();++i) available[i]|=all[i]&~step.access.passes[i];
        return true;
    }
    bool bind(const Step &step,FunctionCode::KnownCall &site,U32 row) const {
        const auto &frame=stack.frame;
        if (!step.target || frame.sp==Frame::none || (step.tail ? frame.sp!=0 : (frame.sp+8)%16)) return false;
        const auto &p=*step.target;
        const auto &e=p.effects;
        const auto extra=pending&~e.uses.positions();
        if (!available.covers(e.uses)) return false;
        auto physical=std::make_shared<SysVCall>();
        U32 holes=0;
        unsigned vectors=0;
        if (!registers(p,*physical,site,holes,vectors)) return false;
        // A setup in an unread middle position is still part of the
        // caller's instruction stream. Display the sparse physical
        // reads separately without absorbing that setup as an input.
        if ((extra&~holes)&(~(step.after|(zeroed&step.upper_after))|e.changes.positions())) return false;
        if (p.variadic_al && vectors>*p.variadic_al) return false;
        if (p.variadic_al && vectors<*p.variadic_al) site.incomplete=true;
        if (!p.stack.empty()) {
            // A memory-class aggregate wider than two eightbytes may
            // arrive on the stack with unused positions in either bank.
            if (step.tail || (site.count<gprs.size() && vectors<physical->vectors.size() && p.stack.size()<3))
                return false;
            if (!stack.submitted(p,*physical)) return false;
        } else if (!vectors && p.import.empty() && !p.variadic_al) {
            // Existing declaration and partial-width checks own the
            // scalar dword case. A bare RET proves no argument count.
            if (site.count && site.wide!=unsigned(site.inputs)) return false;
            if (!site.count && !e.store && (e.passes[0] || (!step.tail && !(step.after&1)))) return false;
        }
        if (!site.incomplete) constants.save(*physical,row,step.ip,site.inputs);
        site.sysv=std::move(physical);
        site.name=p.import;
        site.observed=true;
        return true;
    }
};

// A conditional tail has another way out. It cannot justify sharing
// a later use on the fall-through. Unresolved indirect dispatch must
// never turn a visible subset of successors into a closed proof.
bool sysv_closed(const FunctionCFG &cfg,const FunctionCode &code,std::span<const Step> steps,
                 unsigned id,Budget &budget) {
    const auto &block=cfg.blocks[id];
    const auto &flow=cfg.instructions[block.last];
    const auto &s=steps[block.last];
    const auto &op=s.op;
    if (!flow.stops() && block.fall==FunctionCFG::absent) return false;
    if (flow.flow==Flow::Jump || flow.flow==Flow::Conditional) {
        if (!op.direct || !op.ins.raw.imm[0].is_relative || op.remote_label) return false;
        if (block.taken==FunctionCFG::absent) return !op.linked() && !code.ops.contains(*op.direct);
        return !s.tail;
    }
    if (flow.flow!=Flow::IndirectJump || s.tail) return true;
    const auto local=[&](U32 ip) {
        if (!budget.spend()) return false;
        const auto dst=cfg.block_at(ip);
        return dst!=FunctionCFG::absent && steps[cfg.blocks[dst].first].ip==ip;
    };
    if (const auto t=code.switches.find(s.ip);t!=code.switches.end()) {
        if (block.exit!=FunctionCFG::Exit::None) return false;
        bool valid=true;
        t->second.each_transfer([&](U32 ip,unsigned) {valid=valid && local(ip);});
        return valid;
    }
    const auto j=code.jumps.find(s.ip);
    return j!=code.jumps.end() && !j->second.empty() && std::ranges::all_of(j->second,local);
}

// A value assigned before an unrelated call can be left for a later
// one only if every continuation consumes it before replacement. The
// least fixed point leaves cycles without such a use empty.
bool later_uses(const FunctionCFG &cfg,std::span<Step> steps,Budget &budget) {
    struct Demand {U32 live=0,upper=0;};
    const auto update=[&](unsigned id,Demand &in,const auto &next,Budget &)->std::optional<bool> {
        const auto &b=cfg.blocks[id];
        if (!budget.spend(b.last-b.first+1)) return {};
        U32 later=0,upper=0;
        const bool exits=cfg.instructions[b.last].flow==Flow::Conditional && b.taken==FunctionCFG::absent;
        if (!exits && !next.empty()) {
            later=upper=UINT32_MAX;
            for (const auto *succ:next) {
                later&=succ->value.live;
                upper&=succ->value.upper;
            }
        }
        for (unsigned i=b.last+1;i>b.first;) {
            auto &s=steps[--i];
            if (!s.valid) later=upper=0;
            s.after=later;
            s.upper_after=upper;
            const auto changed=s.access.changes.positions();
            upper&=~changed;
            // Legacy scalar conversions preserve upper lanes.
            if (!s.external() && s.op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                xmm_scalar_result_bits(s.op.ins)) {
                for (unsigned v=16;v<24;++v)
                    if ((s.access.changes[v]&1) && (s.access.passes[v]&8)) upper|=1u<<v;
            }
            later=s.op.ins.mnemonic==ZYDIS_MNEMONIC_RET ? 1 : (later&~changed)|s.access.uses.positions();
        }
        if (in.live==later && in.upper==upper) return false;
        in={later,upper};
        return true;
    };
    return abi_blocks<AbiDirection::Backward,Demand>(cfg,unsigned(cfg.blocks.size()),budget.remaining,update);
}

template<class State>
bool sysv_inputs(const Image &image,const FunctionCode &code,const FunctionCFG &cfg,
                 std::span<const Step> steps,unsigned start,Budget &budget,
                 std::vector<std::optional<State>> &before) {
    const auto enter=[&](unsigned id,State &state) {
        if (id!=start && (steps[cfg.blocks[id].first].op.non_branch_entry ||
            cfg.external(id) || cfg.call_entry(id,steps[cfg.blocks[start].first].ip))) state.forget();
    };
    const auto advance=[&](unsigned id,State &state) {
        const auto &b=cfg.blocks[id];
        if (!budget.spend(b.last-b.first+1+state.weight())) return false;
        for (const auto &s:steps.subspan(b.first,b.last-b.first+1))
            if (!state.advance(image,code,s)) {state.forget();break;}
        return true;
    };
    return abi_inputs(cfg,start,unsigned(cfg.blocks.size()),State{},budget.remaining,advance,&before,enter);
}

void publish_call(FunctionCode &code,U32 ip,FunctionCode::KnownCall site) {
    auto &where=code.known_calls[ip];
    if (where.sysv) code.sysv_bytes-=where.sysv->storage_bytes();
    code.sysv_bytes+=site.sysv->storage_bytes();
    where=std::move(site);
}

void publish(FunctionCode &code,BodyRow &row,const Step &step,const SysVInputs &state) {
    if (!step.target || row.region!=RegionForm::None || row.compact_exit()) return;
    const bool setup=row.kind==BodyRowKind::CallSetup;
    if (!setup && ((row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::ShortAssembly &&
        row.kind!=BodyRowKind::ForwardCall) || row.rva!=step.ip || row.count!=1)) return;
    if (const auto prior=code.known_calls.find(step.ip);prior!=code.known_calls.end() &&
        !prior->second.incomplete && (prior->second.observed || prior->second.count)) return;
    FunctionCode::KnownCall site;
    if (!state.bind(step,site,row.rva)) return;
    site.sequence_setup=setup;
    publish_call(code,step.ip,std::move(site));
    if (!setup) row.kind=BodyRowKind::ForwardCall;
}

void bind_body_calls(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry) {
    if (!image.is_elf() || image.project || code.automatic_types || !code.bound || code.inferred ||
        code.fragment || code.windowed || code.overlap || !code.partial.empty() || code.resume_rva ||
        code.apx || code.ops.empty() || !code.ops.contains(entry) || image.go_code(entry) ||
        (image.has_entry() && entry==image.pe.entry_rva)) return;
    std::map<const FunctionOp *,BodyRow *> rows;
    for (auto &row:body.rows) if (row.op && (row.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL ||
        (row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP && !row.op->linked()))) rows.emplace(row.op,&row);
    if (rows.empty()) return;
    Targets targets(image,code.ops.size());
    std::vector<Step> steps;
    steps.reserve(code.ops.size());
    const auto &base=function_cfg(image,code);
    const auto initial=base.block_at(entry);
    if (initial==FunctionCFG::absent) return;
    std::unique_ptr<FunctionCFG> split;
    if (base.instructions[base.blocks[initial].first].ip!=entry)
        split=std::make_unique<FunctionCFG>(code,image.pe.subsystem,std::span<const U32>{},CFGPartition{entry});
    const auto &cfg=split ? *split : base;
    const auto &blocks=cfg.blocks;
    const auto start=cfg.block_at(entry);
    bool prefixes=false;
    for (const auto &[ip,op]:code.ops) {
        const auto &flow=cfg.instructions[steps.size()];
        auto &s=steps.emplace_back(Step{ip,op,{},{}});
        s.transfer=flow.flow==Flow::Call;
        s.tail=op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && !op.linked() &&
            (op.direct ? *op.direct<entry || *op.direct>=*code.bound :
                         !code.switches.contains(ip) && !code.jumps.contains(ip));
        if (s.external()) {
            if ((!op.linked() || (s.transfer && op.direct==entry)) && !op.remote_label &&
                (!op.direct || !code.transfers.contains(ip)) &&
                (op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ||
                    (s.tail && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT)) &&
                (!op.direct || (op.ins.raw.imm[0].is_relative &&
                    (*op.direct<entry || *op.direct>=*code.bound || *op.direct==entry)))) {
                s.target=targets.get(ip,op);
                if (s.target) {s.valid=true;s.access=s.target->effects;}
                else if (s.transfer && op.direct && !op.no_return) prefixes=s.prefix=true;
                else if (s.tail && !op.direct) return;
            }
        } else {
            const auto physical=micro_op(image,code,ip,op);
            if (!physical) return;
            const auto v=physical.operands;
            auto ins=op.ins;
            ins.operand_count=U8(v.size());
            s.valid=effects(image,flow,ins,v.data(),s.access);
        }
    }
    Budget work{4096+unsigned(steps.size())*64};
    for (unsigned i=0;i<blocks.size();++i) if (!sysv_closed(cfg,code,steps,i,work)) return;
    if (prefixes) {
        std::vector<std::optional<Constants>> literals;
        if (!sysv_inputs(image,code,cfg,steps,start,work,literals)) return;
        for (unsigned i=0;i<blocks.size();++i) if (literals[i]) {
            auto &state=*literals[i];
            for (unsigned j=blocks[i].first;j<=blocks[i].last;++j) {
                auto &s=steps[j];
                if (s.prefix) {
                    bool test_al=false;
                    s.access.uses=targets.prefix(*s.op.direct,state.al,test_al);
                    if (test_al && state.al) s.target=targets.variadic(*s.op.direct,*state.al,state.snapshot());
                    if (s.target) {s.valid=true;s.access=s.target->effects;}
                }
                state.advance(image,code,s);
            }
        }
    }
    std::vector<std::optional<SysVInputs>> inputs;
    if (!later_uses(cfg,steps,work) || !sysv_inputs(image,code,cfg,steps,start,work,inputs)) return;
    for (unsigned i=0;i<blocks.size();++i) if (inputs[i] && inputs[i]->stack.frame.sp!=Frame::none) {
        auto &state=*inputs[i];
        for (unsigned j=blocks[i].first;j<=blocks[i].last;++j) {
            const auto &s=steps[j];
            if (s.target) if (auto row=rows.find(&s.op);row!=rows.end()) publish(code,*row->second,s,state);
            if (s.tail || !state.advance(image,code,s)) break;
        }
    }
}
} // namespace

bool sysv_import_call(const Image &image,U32 ip) {
    return image.is_elf() && import_proof(image,ip,false).has_value();
}

// A fixed declaration gives locations, never values. A separate local
// SSA proof can establish an immediate before an otherwise open call.
// Preserve its physical writer even if it is outside the displayed row.
static void import_constants(const Image &image,const FunctionCode &code,U32 ip,U32 row,
                             SysVCall &call,unsigned &remaining) {
    if (!call.integer_slots || !remaining || !code.bound || code.inferred || code.fragment ||
        code.windowed || code.resume_rva || code.overlap || !code.partial.empty()) return;
    const auto &cfg=function_cfg(image,code);
    const auto block=cfg.block_at(ip);
    if (block==FunctionCFG::absent || cfg.instructions[cfg.blocks[block].first].ip>=row) return;
    for (unsigned mask=call.integer_slots;mask;mask&=mask-1) {
        auto limit=std::min(remaining,integer_work(cfg,IntegerScope::Local));
        if (!limit) return;
        const auto allowance=limit;
        const auto slot=std::countr_zero(mask);
        const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+gprs[slot]);
        const auto proof=known_register(image,code,ip,reg,IntegerScope::Local,limit);
        remaining-=allowance-limit;
        const auto pc=proof.witnesses.first;
        if (proof.bounded || !proof.value.full() || pc>=row || pc!=proof.witnesses.last) continue;
        const auto &writer=code.ops.at(pc);
        if (writer.names || !visible_data(writer.ins) || !image.loader_unchanged(pc,writer.ins.length) ||
            direct_gpr_literal(writer.ins,writer.ops)!=proof.value.value) continue;
        call.constants.push_back({proof.value.value,{pc},U8(slot),1});
    }
}

// The loader contract still identifies input locations if a preceding
// path was truncated or clobbered all our value evidence. This is
// separate from caller-side recovery. Preserve every setup in order,
// never invent an assignment or let this row rewrite the flow graph.
void bind_sysv_imports(const Image &image,FunctionCode &code,FunctionBody &body) {
    if (!image.is_elf() || image.project || code.automatic_types || code.overlap ||
        image.nonreturning_imports().libc.empty()) return;
    unsigned remaining=4096u+unsigned(std::min<std::size_t>(code.ops.size(),65536))*64u;
    for (auto &row:body.rows) {
        if (!row.op || row.region!=RegionForm::None || row.compact_exit()) continue;
        const auto &op=*row.op;
        const bool tail=op.ins.mnemonic==ZYDIS_MNEMONIC_JMP;
        if ((!tail && op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL) || op.linked() ||
            op.remote_label || op.no_return || (op.direct && !op.ins.raw.imm[0].is_relative) ||
            (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR &&
             !(tail && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT))) continue;
        const bool setup=row.kind==BodyRowKind::CallSetup;
        if (!setup && ((row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::ShortAssembly &&
                        row.kind!=BodyRowKind::Assembly && row.kind!=BodyRowKind::ForwardCall) || row.count!=1)) continue;
        auto at=code.ops.find(row.rva);
        if (setup) std::ranges::advance(at,row.count,code.ops.end());
        if (at==code.ops.end() || &at->second!=&op) continue;
        const auto ip=at->first;
        if (code.transfers.contains(ip) || code.switches.contains(ip) || code.jumps.contains(ip)) continue;
        if (const auto prior=code.known_calls.find(ip);prior!=code.known_calls.end() &&
            !prior->second.incomplete && (prior->second.observed || prior->second.count)) continue;
        auto p=import_proof(image,op.direct.value_or(ip),op.direct || tail);
        if (!p) continue;
        auto physical=std::make_shared<SysVCall>();
        FunctionCode::KnownCall site;
        U32 holes=0;
        unsigned vectors=0;
        if (!registers(*p,*physical,site,holes,vectors) || holes) continue;
        physical->declaration_only=true;
        import_constants(image,code,ip,row.rva,*physical,remaining);
        site.sysv=std::move(physical);
        site.name=p->import;
        site.observed=true;
        site.sequence_setup=setup;
        publish_call(code,ip,std::move(site));
        if (!setup) row.kind=BodyRowKind::ForwardCall;
    }
}

void bind_sysv_calls(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry) {
    bind_body_calls(image,code,body,entry);
    if (!code.inferred && !code.apx && !image.go_code(entry))
        bind_sysv_imports(image,code,body);
}
} // namespace dfa::native
