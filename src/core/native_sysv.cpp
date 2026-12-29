#include "native_sysv.hpp"
#include "native_entry_reads.hpp"
#include "native_function.hpp"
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
constexpr auto gprs=EntryReads::unix_regs;
constexpr bool scalar(unsigned bits) {return bits==8 || bits==16 || bits==32 || bits==64;}

// The masks are byte-granular for GPRs and dword-granular for SIMD.
// RAX, R10 and R11 are checked for non-standard live-ins (including AL).
struct Mask {
    std::array<U8,24> bits{};
    U8 &operator[](unsigned i) {return bits[i];}
    U8 operator[](unsigned i) const {return bits[i];}
    static Mask full() {
        Mask m;
        for (unsigned i:gprs) m[i]=255;
        m[0]=m[10]=m[11]=255;
        std::fill_n(m.bits.begin()+16,8,U8(15));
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
const U32 arguments=all.positions()&~(1u|(1u<<10)|(1u<<11));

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
    EntryReads reads(true);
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

struct Frame {
    static constexpr int none=INT_MAX;
    int sp=0,bp=none;
    bool operator==(const Frame &) const=default;
    // Stay in a signed interval with room for one full operand.
    static int offset(int base,std::int64_t disp) {
        if (base==none || disp<INT_MIN || disp>INT_MAX || disp+base<INT_MIN+64 || disp+base>0x3fffffff)
            return none;
        return int(base+disp);
    }
    int address(const Operand &a) const {
        return offset(a.mem.base==ZYDIS_REGISTER_RSP ? sp : bp,a.mem.disp.value);
    }
    bool step(const Instruction &ins,const Operand *v,bool caller=false) {
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_count_visible!=1 || ins.operand_width!=64) return false;
            if (m==ZYDIS_MNEMONIC_POP) {
                if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].reg.value==ZYDIS_REGISTER_RSP) return false;
                if (v[0].reg.value==ZYDIS_REGISTER_RBP) bp=none;
            }
            sp=offset(sp,m==ZYDIS_MNEMONIC_PUSH ? -8 : 8);
        } else if (m==ZYDIS_MNEMONIC_LEAVE && ins.operand_width==64) {
            sp=offset(bp,8);
            bp=none;
        } else {
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &a=v[i];
                if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto id=gpr_number(a.reg.value);
                if (id!=4 && id!=5) continue;
                int value=none;
                if (!i && ins.operand_count_visible==2 && a.size==64) {
                    const auto &b=v[1];
                    if (m==ZYDIS_MNEMONIC_MOV && b.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        if (b.reg.value==ZYDIS_REGISTER_RSP) value=sp;
                        if (b.reg.value==ZYDIS_REGISTER_RBP) value=bp;
                    } else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                               b.mem.index==ZYDIS_REGISTER_NONE &&
                               (b.mem.base==ZYDIS_REGISTER_RSP || b.mem.base==ZYDIS_REGISTER_RBP)) {
                        value=address(b);
                    } else if (id==4 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                               b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ins.raw.imm[0].size<=32) {
                        value=offset(sp,m==ZYDIS_MNEMONIC_ADD ? b.imm.value.s : -b.imm.value.s);
                    }
                }
                // In callers compiled without a frame pointer, RBP is
                // routinely reused as a saved GPR. Lose just the RBP
                // relation. RSP-relative evidence remains exact, unknown
                // RBP stores still invalidate the submitted stack area,
                // and LEAVE or a restore from this RBP still fails.
                if (value==none && (id==4 || !caller)) return false;
                (id==4 ? sp : bp)=value;
            }
        }
        return sp<=0 && sp%8==0;
    }
};

struct Proof {
    Effects effects;
    std::map<U32,U8> stack;
    std::string import;
    std::array<U8,8> before{};
    std::optional<U8> variadic_al;
};

// A name or a jump through memory alone is insufficient. The ELF
// loader must have verified provider, symbol version and relocation.
std::optional<Proof> import_proof(const Image &image,U32 ip,bool thunk) {
    auto bytes=image.at(ip,true);
    if (thunk && bytes.size()>=4 && bytes[0]==0xf3 && bytes[1]==0x0f && bytes[2]==0x1e && bytes[3]==0xfa) {
        if (ip>UINT32_MAX-4) return {};
        ip+=4;
        bytes=bytes.subspan(4);
    }
    if (bytes.empty() || (bytes[0]!=0xff && bytes[0]!=0xf2)) return {};
    Instruction ins;
    Operand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes,ins,v) || ins.operand_count_visible!=1 ||
        ins.mnemonic!=(thunk ? ZYDIS_MNEMONIC_JMP : ZYDIS_MNEMONIC_CALL) ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.address_width!=64 ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) ||
        v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || v[0].mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        v[0].size!=64 || v[0].mem.base!=ZYDIS_REGISTER_RIP || v[0].mem.index!=ZYDIS_REGISTER_NONE) return {};
    const auto slot=std::int64_t(ip)+ins.length+v[0].mem.disp.value;
    if (slot<0 || slot>UINT32_MAX) return {};
    const auto &libc=image.nonreturning_imports().libc;
    const auto it=std::ranges::lower_bound(libc,U32(slot),{},&NoReturnImports::LibcSlot::slot);
    if (it==libc.end() || it->slot!=slot) return {};
    Proof p;
    p.import=image.import_slot_name(U32(slot));
    const std::string_view label=p.import;
    if (!label.starts_with("got:") || label.substr(4)!=it->name) return {};
    auto &e=p.effects;
    e.returns=true;
    e.changes=all;
    // The two register banks advance independently. Save the source
    // order only for an actual verified declaration. An inferred call
    // continues to expose the two physical banks separately.
    unsigned integer=0,vector=0;
    for (const char arg:it->inputs) {
        if (arg=='s' || arg=='d') {
            if (vector==8) return {};
            p.before[vector]=U8(integer+1);
            e.uses[16+vector++]=arg=='s' ? 1 : 3;
        } else {
            if (integer==gprs.size()) return {};
            const auto mask=arg=='b' ? 1 : arg=='w' ? 3 : arg=='i' ? 15 : arg=='q' ? 255 : 0;
            if (!mask) return {};
            e.uses[gprs[integer++]]=U8(mask);
        }
    }
    for (unsigned i=0;i<vector;++i) if (p.before[i]>integer) p.before[i]=0;
    return p;
}

struct Budget {
    unsigned remaining;
    bool spend(unsigned cost=1) {
        if (cost>remaining) {remaining=0;return false;}
        remaining-=cost;
        return true;
    }
};

// Follow only independently bounded, non-overlapping functions. The
// graph is private to one target proof, including every SCC member.
class Contracts {
    struct Node {
        U32 ip=0,owner=0,end=0;
        Frame frame;
        Effects local,summary;
        Node *next=nullptr,*branch=nullptr,*callee=nullptr;
        std::vector<Node *> users;
        int copy_from=-1,vector_dst=-1;
        bool scalar_result=false;
        unsigned length=0;
        bool queued=false;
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
        if (user) n.users.push_back(user);
        return &n;
    }
    Node *function(U32 entry,Node *user) {
        if (!work.spend(4) || image.go_code(entry) || (image.has_entry() && entry==image.pe.entry_rva)) return nullptr;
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
                if (addr<8 || addr%8 || a.actions!=ZYDIS_OPERAND_ACTION_READ || !scalar(a.size)) return false;
                access.stack=true;
                auto &bits=result.stack[U32(addr-8)];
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
                if (call ? (frame.sp+8)%16 : frame.sp) return false;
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
                    if (conditional || (call ? ((frame.sp+8)%16)!=0 : frame.sp!=0)) return false;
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
    bool solve() {
        for (auto it=nodes.rbegin();it!=nodes.rend();++it) {
            it->second.queued=true;
            pending.push_back(&it->second);
        }
        while (!pending.empty()) {
            if (!work.spend()) return false;
            auto &n=*pending.front();
            pending.pop_front();
            n.queued=false;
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
                if (dst<=1 && (next.passes[16+dst]&1)) updated.returned[src]|=next.passes[16+dst];
            }
            if (updated==n.summary) continue;
            n.summary=updated;
            if (!work.spend(unsigned(n.users.size()))) return false;
            for (auto user:n.users) if (!user->queued) {
                user->queued=true;
                pending.push_back(user);
            }
        }
        return true;
    }
public:
    Contracts(const Image &image,Budget &work):image(image),work(work) {}
    std::optional<Proof> inspect(U32 entry) {
        const auto root=function(entry,nullptr);
        if (!root) return {};
        while (!pending.empty()) {
            auto &n=*pending.front();
            pending.pop_front();
            if (!decode(n)) return {};
        }
        if (!solve() || !root->summary.returns) return {};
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
    struct Slot {
        U32 key;
        unsigned cost=0;
        std::shared_ptr<const Proof> proof;
    };
    const Image &image;
    Budget budget;
    std::array<Slot,64> slots{};
public:
    Targets(const Image &image,std::size_t count)
        :image(image),budget{4096u+unsigned(std::min<std::size_t>(count,8192))*48u} {}
    std::shared_ptr<const Proof> variadic(U32 entry,U8 al,
            const std::array<std::optional<std::uint64_t>,16> &constants) {
        if (al>8 || !budget.remaining) return {};
        const auto allowance=std::min(budget.remaining,4096u);
        auto work=allowance;
        auto result=sysv_detail::VariadicPath(image,constants,work,al).inspect(entry);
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
        EntryReads reads(true);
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
        auto &slot=slots[(entry*2654435761u)>>26];
        if (slot.cost && slot.key==entry)
            return budget.spend(slot.cost) ? slot.proof : nullptr;
        const auto allowance=std::min(budget.remaining,4096u);
        Budget work{allowance};
        if (!work.spend()) return {};
        auto proof=import_proof(image,entry,true);
        if (!proof) proof=Contracts(image,work).inspect(entry);
        // Replacement changes only speed. A hit always pays for the
        // traversed graph, including unsuccessful decoding and joins.
        slot={entry,allowance-work.remaining,proof ? std::make_shared<Proof>(std::move(*proof)) : nullptr};
        budget.spend(slot.cost);
        return slot.proof;
    }
};

struct Step {
    U32 ip;
    const FunctionOp &op;
    FlowInstruction insn;
    Effects access;
    std::shared_ptr<const Proof> target;
    U32 after=0,upper_after=0;
    bool transfer=false,tail=false,valid=false,prefix=false;
    bool external() const {return transfer || tail;}
};

bool registers(const Proof &p,SysVCall &physical,FunctionCode::KnownCall &site,U32 &holes,unsigned &vectors) {
    physical.import=p.import;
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

// Constant facts for a one-row query. A value is useful only together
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

    bool merge(const Constants &other) {
        const auto old=known;
        known&=other.known;
        bool changed=old!=known;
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
        if (next.size) {
            known|=1u<<dst;
            values[dst]=next;
        }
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

// A preparation belongs to this CALL only when it supplies bytes that
// the callee actually reads. Optimizers may pre-load values for later
// calls. Each extra assignment needs a later use and a no-write proof.
struct Prepared {
    Frame frame;
    Mask available=all;
    Constants constants;
    U32 pending=0,zeroed=0;
    bool prologue=true;
    std::map<int,U8> stores;
    Prepared() {available[0]=available[10]=available[11]=0;}

    unsigned weight() const {return unsigned(stores.size());}
    void forget() {frame.sp=Frame::none;stores.clear();}

    // A stack slot has to be available at the same physical address on
    // *every* edge. The arguments themselves need not have equal values.
    // A competing setter on just one edge is enough to block closure.
    bool merge(const Prepared &other) {
        if (frame.sp==Frame::none) return false;
        if (frame.sp!=other.frame.sp) {
            frame.sp=Frame::none;
            stores.clear();
            return true;
        }
        bool changed=constants.merge(other.constants);
        const auto update=[&](auto &dst,auto value) {
            if (dst==value) return;
            dst=value;
            changed=true;
        };
        if (frame.bp!=other.frame.bp) update(frame.bp,Frame::none);
        for (unsigned i=0;i<all.bits.size();++i)
            update(available[i],U8(available[i]&other.available[i]));
        update(pending,pending|other.pending);
        update(zeroed,zeroed&other.zeroed);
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
    bool advance(const Image &image,const Step &step) {
        if (frame.sp==Frame::none) return false;
        if (step.transfer) {
            constants.known=0;
            stores.clear();
            prologue=false;
            if (!step.target) {pending=zeroed=0;available={};return true;}
            pending&=~(step.access.uses.positions()|step.access.changes.positions());
            zeroed&=pending;
            for (unsigned i=0;i<all.bits.size();++i) available[i]&=~step.access.changes[i];
            return true;
        }
        if (!step.valid) return false;
        const auto &op=step.op;
        Operand decoded[ZYDIS_MAX_OPERAND_COUNT];
        const auto v=data_operands(image,step.ip,op,decoded);
        if (!v.data()) return false;
        auto ins=op.ins;
        ins.operand_count=U8(v.size());
        const auto m=ins.mnemonic;
        const auto sp=frame.sp;
        const auto before=frame;
        if (!frame.step(ins,v.data(),true)) return false;
        constants.advance(image,step,ins,v);
        if (frame.sp>sp) stores.erase(stores.begin(),stores.lower_bound(frame.sp));
        if (m==ZYDIS_MNEMONIC_PUSH) {
            const bool value=v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (!prologue && available.covers(step.access.uses));
            store(frame.sp,64,value);
        } else if (m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_LEAVE) {
            for (unsigned i=0;i<v.size();++i) if (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto &a=v[i];
                if (frame_slot(a,ins.address_width) && !bit_string_index(ins,v.data())) {
                    store(before.address(a),a.size,!i && a.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        (m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,v.data())) && available.covers(step.access.uses));
                } else if (a.mem.base!=ZYDIS_REGISTER_RIP) stores.clear();
            }
        }
        if (m!=ZYDIS_MNEMONIC_PUSH && m!=ZYDIS_MNEMONIC_ENDBR64 &&
            !address_hint(ins) && !(m==ZYDIS_MNEMONIC_MOV && v.size()>=2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP))
            prologue=false;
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
        if (!step.target || (step.tail ? frame.sp!=0 : (frame.sp+8)%16)) return false;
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
            for (const auto &[offset,bits]:p.stack) {
                if (offset!=physical->stack.size()*8 || offset>unsigned(-std::int64_t(frame.sp))) return false;
                const auto address=frame.sp+int(offset);
                auto store=stores.upper_bound(address);
                if (store==stores.begin()) return false;
                --store;
                if (store->first+int(store->second/8)<address+int(bits/8)) return false;
                physical->stack.push_back({offset,bits,store->second});
            }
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

// Keep one incoming state per basic block. In particular a call after a
// join is published once, after the back edges have also been visited.
// An open predecessor propagates a barrier, never an unseen predecessor.
struct Block {
    unsigned first,last=0;
    std::vector<unsigned> next,prev;
    U32 live=0,upper=0;
    bool exits=false,queued=false;
};

bool connect(const FunctionCode &code,std::span<const Step> steps,std::vector<Block> &blocks,Budget &budget) {
    for (unsigned index=0;index<blocks.size();++index) {
        auto &b=blocks[index];
        const auto &s=steps[b.last-1];
        const auto &op=s.op;
        bool valid=true;
        auto edge=[&](U32 target) {
            if (!valid || !budget.spend()) {valid=false;return;}
            const auto it=std::ranges::lower_bound(blocks,target,{},[&](const Block &v){return steps[v.first].ip;});
            if (it==blocks.end() || steps[it->first].ip!=target) {
                // A conditional tail may exit the function. It cannot
                // justify sharing a later use on the fall-through.
                if (!code.ops.contains(target) && !op.linked() && op.direct==target) b.exits=true;
                else valid=false;
                return;
            }
            b.next.push_back(unsigned(it-blocks.begin()));
            it->prev.push_back(index);
        };
        if (!s.insn.stops()) edge(s.ip+op.ins.length);
        if (s.insn.flow==Flow::Jump || s.insn.flow==Flow::Conditional) {
            if (!op.direct || !op.ins.raw.imm[0].is_relative || op.remote_label) return false;
            if (!s.tail) edge(*op.direct);
        }
        if (s.insn.flow==Flow::IndirectJump && !s.tail) {
            if (auto t=code.switches.find(s.ip);t!=code.switches.end()) {
                if (t->second.possible() || t->second.roots_only) return false;
                t->second.each_transfer([&](auto target,unsigned){edge(target);});
            } else if (auto j=code.jumps.find(s.ip);j!=code.jumps.end()) {
                for (auto target:j->second) edge(target);
            } else return false;
            if (b.next.empty()) return false;
        }
        if (!valid) return false;
    }
    return true;
}

// A value assigned before an unrelated call can be left for a later
// one only if every continuation consumes it before replacement. The
// least fixed point leaves cycles without such a use empty.
bool later_uses(std::span<Step> steps,std::vector<Block> &blocks,Budget &budget) {
    std::deque<unsigned> pending;
    for (unsigned i=unsigned(blocks.size());i;) {
        pending.push_back(--i);
        blocks[i].queued=true;
    }
    while (!pending.empty()) {
        auto &b=blocks[pending.front()];
        pending.pop_front();
        b.queued=false;
        if (!budget.spend(b.last-b.first+unsigned(b.next.size()+b.prev.size()))) return false;
        U32 later=0,upper=0;
        if (!b.exits && !b.next.empty()) {
            later=upper=UINT32_MAX;
            for (auto i:b.next) {
                later&=blocks[i].live;
                upper&=blocks[i].upper;
            }
        }
        for (unsigned i=b.last;i>b.first;) {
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
        if (b.live==later && b.upper==upper) continue;
        b.live=later;
        b.upper=upper;
        for (auto id:b.prev) if (!blocks[id].queued) {
            blocks[id].queued=true;
            pending.push_back(id);
        }
    }
    return true;
}

// SysV AL describes the conditional save area. A literal may have
// been hoisted above a branch, but a single conflicting edge removes
// it. Unknown calls invalidate every literal, including the AL bound.
struct Literals {
    std::array<std::optional<std::uint64_t>,16> regs{};
    std::optional<U8> al;
    bool merge(const Literals &other) {
        bool changed=false;
        auto meet=[&](auto &a,const auto &b) {
            if (a && a!=b) {a.reset();changed=true;}
        };
        meet(al,other.al);
        for (unsigned i=0;i<regs.size();++i) meet(regs[i],other.regs[i]);
        return changed;
    }
    unsigned weight() const {return 0;}
    void forget() {*this={};}
    bool advance(const Image &image,const Step &s) {
        if (!s.valid || s.external()) {forget();return true;}
        for (unsigned i=0;i<regs.size();++i) if (s.access.changes[i]) regs[i].reset();
        if (s.access.changes[0]&1) al.reset();
        const auto &ins=s.op.ins;
        const auto *v=s.op.ops;
        if (ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return true;
        const auto id=gpr_number(v[0].reg.value);
        if (id<0 || !s.access.changes[id]) return true;
        const auto number=direct_gpr_literal(ins,v);
        const bool low=id==0 && v[0].reg.value==ZYDIS_REGISTER_AL &&
            ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        if ((number || low) && image.loader_unchanged(s.ip,ins.length)) {
            regs[id]=number;
            if (!id) al=U8(low ? v[1].imm.value.u : *number);
        }
        return true;
    }
};

template<class State>
bool propagate(const Image &image,std::span<const Step> steps,std::vector<Block> &blocks,
               unsigned start,Budget &budget,std::vector<std::optional<State>> &before) {
    before.resize(blocks.size());
    before[start].emplace();
    blocks[start].queued=true;
    std::deque<unsigned> pending{start};
    while (!pending.empty()) {
        const auto index=pending.front();
        pending.pop_front();
        auto &b=blocks[index];
        b.queued=false;
        if (b.next.empty()) continue;
        if (!budget.spend(b.last-b.first+before[index]->weight())) return false;
        State out=*before[index];
        for (const auto &s:steps.subspan(b.first,b.last-b.first)) {
            if (!out.advance(image,s)) {out.forget();break;}
        }
        for (auto id:b.next) {
            auto &dest=before[id];
            if (!budget.spend(1+out.weight()+(dest ? dest->weight() : 0))) return false;
            if (!dest) {
                if (id!=start && steps[blocks[id].first].op.non_branch_entry) dest.emplace().forget();
                else dest=out;
            } else if (!dest->merge(out)) continue;
            if (!blocks[id].queued) {
                blocks[id].queued=true;
                pending.push_back(id);
            }
        }
    }
    return true;
}

void publish(FunctionCode &code,BodyRow &row,const Step &step,const Prepared &state) {
    if (!step.target || row.region!=RegionForm::None || row.compact_exit()) return;
    const bool setup=row.kind==BodyRowKind::CallSetup;
    if (!setup && ((row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::ShortAssembly &&
        row.kind!=BodyRowKind::ForwardCall) || row.rva!=step.ip || row.count!=1)) return;
    if (const auto prior=code.known_calls.find(step.ip);prior!=code.known_calls.end() &&
        !prior->second.incomplete && (prior->second.observed || prior->second.count)) return;
    FunctionCode::KnownCall site;
    if (!state.bind(step,site,row.rva)) return;
    site.sequence_setup=setup;
    code.known_calls.insert_or_assign(step.ip,std::move(site));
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
    std::vector<Block> blocks;
    unsigned start=0;
    bool prefixes=false;
    for (const auto &[ip,op]:code.ops) {
        const auto flow=op.as_flow(ip,image.pe.subsystem);
        if (ip==entry || steps.empty() || op.incoming || op.non_branch_entry ||
            steps.back().ip+steps.back().op.ins.length!=ip || steps.back().insn.stops() ||
            steps.back().insn.flow==Flow::Conditional) {
            if (ip==entry) start=unsigned(blocks.size());
            blocks.push_back({unsigned(steps.size())});
        }
        auto &s=steps.emplace_back(Step{ip,op,flow,{},{}});
        blocks.back().last=unsigned(steps.size());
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
            Operand operands[ZYDIS_MAX_OPERAND_COUNT];
            const auto v=data_operands(image,ip,op,operands);
            if (!v.data()) return;
            auto ins=op.ins;
            ins.operand_count=U8(v.size());
            s.valid=effects(image,flow,ins,v.data(),s.access);
        }
    }
    Budget work{4096+unsigned(steps.size())*64};
    if (!connect(code,steps,blocks,work)) return;
    if (prefixes) {
        std::vector<std::optional<Literals>> literals;
        if (!propagate(image,steps,blocks,start,work,literals)) return;
        for (unsigned i=0;i<blocks.size();++i) if (literals[i]) {
            auto &state=*literals[i];
            for (unsigned j=blocks[i].first;j<blocks[i].last;++j) {
                auto &s=steps[j];
                if (s.prefix) {
                    bool test_al=false;
                    s.access.uses=targets.prefix(*s.op.direct,state.al,test_al);
                    if (test_al && state.al) s.target=targets.variadic(*s.op.direct,*state.al,state.regs);
                    if (s.target) {s.valid=true;s.access=s.target->effects;}
                }
                state.advance(image,s);
            }
        }
    }
    std::vector<std::optional<Prepared>> inputs;
    if (!later_uses(steps,blocks,work) || !propagate(image,steps,blocks,start,work,inputs)) return;
    for (unsigned i=0;i<blocks.size();++i) if (inputs[i] && inputs[i]->frame.sp!=Frame::none) {
        auto &state=*inputs[i];
        for (unsigned j=blocks[i].first;j<blocks[i].last;++j) {
            const auto &s=steps[j];
            if (s.target) if (auto row=rows.find(&s.op);row!=rows.end()) publish(code,*row->second,s,state);
            if (s.tail || !state.advance(image,s)) break;
        }
    }
}
} // namespace

bool sysv_import_call(const Image &image,U32 ip) {
    return image.is_elf() && import_proof(image,ip,false).has_value();
}

// The loader contract still identifies input locations if a preceding
// path was truncated or clobbered all our value evidence. This is
// separate from caller-side recovery. Preserve every setup in order,
// never invent an assignment or let this row rewrite the flow graph.
void bind_sysv_imports(const Image &image,FunctionCode &code,FunctionBody &body) {
    if (!image.is_elf() || image.project || code.automatic_types || code.overlap ||
        image.nonreturning_imports().libc.empty()) return;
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
        site.sysv=std::move(physical);
        site.name=p->import;
        site.observed=true;
        site.sequence_setup=setup;
        code.known_calls.insert_or_assign(ip,std::move(site));
        if (!setup) row.kind=BodyRowKind::ForwardCall;
    }
}

void bind_sysv_calls(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry) {
    bind_body_calls(image,code,body,entry);
    if (!code.inferred && !code.apx && !image.go_code(entry))
        bind_sysv_imports(image,code,body);
}
} // namespace dfa::native
