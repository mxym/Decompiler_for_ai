#include "native_abi.hpp"
#include "native_abi_arm.hpp"
#include "native_register_ssa.hpp"
#include "native_call_inputs.hpp"
#include "native_stack_calls.hpp"
#include "native_call_predecessors.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_xmm.hpp"
#include "native_xref_step.hpp"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cstring>
#include <list>
#include <mutex>
#include <unordered_map>

namespace dfa::native {
namespace {
using U32=std::uint32_t;

// Require a run of independent writes to slots [0,n). A computed branch
// into the middle or an instruction overlapping the E8 cannot contribute.
unsigned slot(ZydisRegister reg) {
    const auto n=win64_abi.ordinal(gpr_number(reg));
    return n<0 ? 0u : 1u<<n;
}

// Discovery adds every destination of a closed switch to labels. It
// can therefore invalidate a group in its own arm, without discarding
// independent call sites in other arms. Do not rely on a table prefix.
bool complete_edges(const FlowListing &code) {
    if (code.apx || code.overlapping || code.resume || code.switch_limited ||
        !code.jumps.empty() || !code.call_entries.empty()) return false;
    for (const auto &[ip,table]:code.switches)
        if (table.possible() || table.prefix || !table.other_local.empty()) return false;
    return true;
}

// One owner often prepares calls to several different targets. Keep
// the graph needed for proof, not the switch tables or rendered text.
// Remember unclosed graphs too. Proving a large caller has an open
// exit can cost more than the other callers in the entire search.
// Neither decision depends on the target or the query order.
struct PeerBody : FlowListing {
    std::vector<U32> linked;
    U32 end=0;
    bool dispatch=false,external_cleanups=false,local_only=false;
    bool transfer(U32 pc) const {
        return std::binary_search(linked.begin(),linked.end(),pc);
    }
};

// A cleanup may name an import or an incremental-link thunk with no
// .pdata row. Admit only one complete, immutable transfer outside all
// runtime ranges. A direct hop must end at a separate runtime entry.
bool separate_cleanup(const Image &image,const Image::RuntimePiece &owner,U32 pc) {
    const auto disjoint=[&](const Image::RuntimePiece &row,U32 at) {
        return row.entry==at && row.begin==at && row.entry_end==row.end &&
               (row.end<=owner.begin || owner.end<=row.begin);
    };
    if (const auto row=image.runtime_piece(pc)) return disjoint(*row,pc);
    const auto bytes=image.at(pc,true);
    if (bytes.size()<5) return false;
    const bool direct=bytes[0]==0xe9;
    const unsigned n=direct ? 5 : 6;
    if (bytes.size()<n || !image.readonly_section(pc,n,true) || !image.loader_unchanged(pc,n)) return false;
    if (!direct && (bytes[0]!=0xff || bytes[1]!=0x25)) return false;
    for (unsigned i=1;i<n;++i) if (image.runtime_piece(pc+i)) return false;
    if (!direct) return !ordinary_import_thunk_name(image,pc).empty();
    std::int32_t displacement;
    std::memcpy(&displacement,bytes.data()+1,4);
    const auto dest=std::int64_t(pc)+n+displacement;
    if (dest<=0 || dest>=image.pe.image_size) return false;
    const auto target=static_cast<U32>(dest);
    const auto row=image.runtime_piece(target);
    return row && disjoint(*row,target);
}

struct PeerBodies {
    using Body=std::shared_ptr<const PeerBody>;
    static constexpr unsigned extended_bytes=24*1024;
    static std::uint64_t range_key(const Image::RuntimePiece &owner) {
        return (std::uint64_t(owner.begin)<<32)|owner.end;
    }
    struct Slot {
        std::uint64_t key;
        Body body;
        std::size_t bytes() const {
            if (!body) return 0;
            return sizeof(PeerBody)+sizeof(FlowInstruction)*body->ops.capacity()+
                   sizeof(U32)*(body->labels.capacity()+body->linked.capacity());
        }
    };
    // Interleaved targets revisit the same peer after many other owners.
    // Use the exact range so a colliding small caller cannot evict a
    // costly control-flow walk. Bound both payload and negative entries.
    static constexpr std::size_t capacity=4096,budget=16u<<20;
    std::list<Slot> recent;
    std::unordered_map<std::uint64_t,decltype(recent)::iterator> entries;
    std::size_t retained=0;
    std::mutex mutex;

    static Body decode(const Image &image,const Image::RuntimePiece &owner,ExceptionRootScan &exceptions) {
        ExceptionPaths paths;
        if (owner.handler_flags) {
            if (!owner.win64_unwind) return {};
            paths=exceptions.get(owner,false);
            if (!paths.cleanup_only || paths.paths.size()>64) return {};
            // MSVC cleanup-only funclets unwind in disjoint runtime
            // ranges. A catch, a resume or a local landing could enter
            // the setup and bypass a write. Never feed these funclets
            // to the GNU protected-interval walk.
            if (!paths.gnu_roots) {
                if (!paths.msvc_roots || paths.paths.empty()) return {};
                for (const auto &p:paths.paths) {
                    if (!p.entry || p.filter || !p.continuations.empty() ||
                        (p.entry>=owner.begin && p.entry<owner.end)) return {};
                    if (!separate_cleanup(image,owner,p.entry)) return {};
                }
            }
        }
        auto code=peer_listing(image,{owner.begin,owner.end},paths.gnu_roots && !paths.paths.empty() ? &paths : nullptr);
        if (code.ops.empty() || !complete_edges(code)) return {};
        // An aligned gap or the last breakpoint in a runtime range
        // cannot add an entry through an earlier argument setup. Limit
        // this evidence to projected, nonempty trials. The function
        // itself remains partial and proves neither an exit nor a
        // parameter count by itself.
        auto &last=code.ops.back();
        const bool local=!code.partial.empty();
        if (local) {
            if (owner.handler_flags || !owner.win64_unwind || std::uint64_t(last.ip)+last.length!=owner.end ||
                !image.loader_unchanged(last.ip,last.length)) return {};
            if (code.partial=="extent ends at fall-through" &&
                padded_runtime_exit(image,owner.begin,owner.end,last.ip,last.length))
                last.flow=Flow::Stop;
            else if (code.partial=="interrupt transfer" && last.interrupt && last.length==1) {
                const auto bytes=image.at(last.ip,true);
                if (bytes.empty() || bytes[0]!=0xcc ||
                    std::ranges::any_of(code.ops.begin(),code.ops.end()-1,
                        [](const auto &op){return op.interrupt;})) return {};
                last.interrupt=false;
                last.flow=Flow::Stop;
            } else return {};
        }
        auto out=std::make_shared<PeerBody>();
        out->end=owner.end;
        out->local_only=local;
        out->dispatch=!code.switches.empty();
        out->external_cleanups=paths.msvc_roots;
        out->ops=std::move(code.ops);
        out->labels=std::move(code.labels);
        if (out->ops.capacity()>2*out->ops.size()+64) out->ops.shrink_to_fit();
        if (out->labels.capacity()>2*out->labels.size()+64) out->labels.shrink_to_fit();
        out->linked.reserve(code.transfers.size());
        for (const auto &[pc,note]:code.transfers) out->linked.push_back(pc);
        return out;
    }

    Body get(const Image &image,const Image::RuntimePiece &owner,ExceptionRootScan &exceptions) {
        const auto key=range_key(owner);
        {
            std::lock_guard lock(mutex);
            const auto hit=entries.find(key);
            if (hit!=entries.end()) {
                recent.splice(recent.begin(),recent,hit->second);
                return hit->second->body;
            }
        }
        return remember({key,decode(image,owner,exceptions)});
    }

    Body remember(Slot fresh) {
        const auto cost=fresh.bytes();
        if (cost>budget) return fresh.body;
        std::lock_guard lock(mutex);
        const auto [hit,added]=entries.try_emplace(fresh.key);
        if (!added) return hit->second->body;
        retained+=cost;
        recent.push_front(std::move(fresh));
        hit->second=recent.begin();
        while (retained>budget || entries.size()>capacity) {
            retained-=recent.back().bytes();
            entries.erase(recent.back().key);
            recent.pop_back();
        }
        return recent.front().body;
    }
};

// Only two groups independent of frame spills and SETcc may skip the
// original caller window. A newly proved match near the target must
// not hide a conflicting longer group near a distant caller.
struct PeerEvidence : CallPeers {
    bool plain_stack=false;
};

// A scan can meet several calls in the same peer. Reuse the complete
// graph once, then release it before advancing to the next body. Only
// the compact evidence survives in the image cache.
struct PeerGroup : PeerEvidence {
    std::shared_ptr<const StackCallCache> projection;
    std::unique_ptr<FunctionCFG> cfg;

    const FunctionCFG &graph(const PeerBody &code) {
        const auto start=code.ops.front().ip;
        if (!cfg) cfg=std::make_unique<FunctionCFG>(code,nullptr,FlowRange{start,code.end},
                                                  std::span<const U32>{},CFGPartition{start});
        return *cfg;
    }
};

using Position=std::vector<FlowInstruction>::const_iterator;

// A peer may reach a setup through several returning calls. Query the
// last reset on the shared graph, exactly as for a register definition.
// Only the raw phi inputs retain cycles and non-branch entries. They
// cannot be discharged by a trivial loop phi with a single reset.
enum class ResetSource { Unknown, Setup, Returned };
ResetSource reset_sources(const Image &image,const PeerBody &code,PeerGroup &group,Position start,U32 call) {
    if (code.dispatch || code.ops.size()>1024 || start==code.ops.begin()) return ResetSource::Unknown;
    const auto &cfg=group.graph(code);
    const auto at=static_cast<unsigned>(start-code.ops.begin());
    const auto &prev=start[-1];
    if (!cfg.partition_valid || (start->ip!=call && !prev.stops() && prev.ip+prev.length==start->ip &&
        std::ranges::binary_search(code.labels,start->ip))) return ResetSource::Unknown;
    bool setup=false;
    using Step=BraunSSA::Step;
    const auto classify=[&](unsigned i) {
        const auto &row=cfg.instructions[i];
        if (row.ip==call || row.interrupt || row.no_return || code.transfer(row.ip)) return Step::Barrier;
        if (row.flow==Flow::Call) return row.target!=row.ip+row.length ? Step::Write : Step::Barrier;
        const auto op=cfg.micro_ir().read(image,row.ip,row.length);
        if (!op || op.ins->address_width!=64 ||
            (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return Step::Barrier;
        const auto &ins=*op.ins;
        if (row.flow==Flow::Jump || row.flow==Flow::Conditional)
            return row.target!=row.ip && (row.flow==Flow::Jump || abi_flag_branch(ins)) ? Step::Pass : Step::Barrier;
        if (row.flow!=Flow::Next) return Step::Barrier;
        // A partial assignment, a vector setter or any overlap of the
        // first outgoing slot can contradict an empty submission.
        for (const auto &v:op.operands) {
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto lane=xmm_id(v.reg.value);
                if (!slot(v.reg.value) && (lane<0 || lane>=4)) continue;
            } else if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.base!=ZYDIS_REGISTER_RSP ||
                       v.mem.disp.value>=40 || v.mem.disp.value+v.size/8<=32) continue;
            setup=true;
            return Step::Barrier;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP || ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
            ins.mnemonic==ZYDIS_MNEMONIC_CMP) return Step::Pass;
        if (ins.operand_count_visible!=2) return Step::Barrier;
        const auto &dst=op.operands[0];
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY)
            return ins.mnemonic==ZYDIS_MNEMONIC_MOV && win64_nonvolatile_gpr(dst.mem.base) &&
                dst.mem.base!=ZYDIS_REGISTER_RBP && dst.mem.index==ZYDIS_REGISTER_NONE ? Step::Pass : Step::Barrier;
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(dst.reg.value)<0 ||
            enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP || slot(dst.reg.value)) return Step::Barrier;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_AND:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_OR: return Step::Pass;
        default:return Step::Barrier;
        }
    };
    unsigned work=28,labels=4;
    const auto entry=code.ops.front().ip;
    const auto marked=[&](unsigned id) {
        return std::ranges::binary_search(code.labels,cfg.instructions[cfg.blocks[id].first].ip);
    };
    const BraunSSA::View use{cfg.owner[at],at,cfg.block_at(entry),
        [&](unsigned id){const auto &b=cfg.blocks[id];return std::pair{b.first,b.last+1};},
        [&](unsigned id) {
            if (marked(id)) {
                if (!labels) return std::span<const unsigned>{};
                --labels;
            }
            return cfg.predecessors(id);
        },
        [&](unsigned id){return cfg.external(id) || cfg.call_entry(id,entry);}};
    const BraunSSA defs(use,work,classify);
    if (setup) return ResetSource::Setup;
    if (start->ip==call || defs.bounded()) return ResetSource::Unknown;
    bool ok=true;
    const bool closed=defs.project(1,work,[&](unsigned,unsigned block,unsigned depths) {
        if (marked(block)) depths<<=1;
        if (depths&~31u) ok=false;
        return depths&31u;
    },[&](const BraunSSA::Value &v,unsigned){ok&=v.kind==BraunSSA::Kind::Write;});
    return closed && ok ? ResetSource::Returned : ResetSource::Unknown;
}

// A store through RBP may be a private local interleaved with the
// outgoing arguments. Verify the frame against the unwind record, then
// require an uninterrupted path from its establishment to this call.
std::optional<Win64PointerFrame> peer_frame(const Image &image,const PeerBody &code,Position call,
                                               unsigned end,const FunctionCFG &cfg) {
    const auto entry=code.ops.front().ip;
    if (code.dispatch || code.external_cleanups || call-code.ops.begin()>32) return {};
    const auto owner=image.runtime_piece(call->ip);
    if (!owner || owner->begin!=entry || owner->handler_flags) return {};
    const auto frame=checked_pointer_frame(image,entry,owner->end);
    if (!frame || frame->body>call->ip || frame->bias<end) return {};
    using Route=FunctionCFG::Route;
    auto work=unsigned(call-code.ops.begin())+1;
    const auto valid=cfg.project(entry,work,[&](const FlowInstruction &row) {
        if (row.ip==call->ip) return Route::Done;
        if (row.ip<frame->body) return Route::Fall;
        const auto op=cfg.micro_ir().read(image,row.ip,row.length);
        if (!op || op.ins->address_width!=64 || (op.gprs().written&((1u<<4)|(1u<<5))) ||
            (row.flow!=Flow::Next && (row.flow!=Flow::Conditional || !abi_flag_branch(*op.ins))))
            return Route::Reject;
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_LEA) {
            const auto &mem=op.operands[1].mem;
            if (mem.index==ZYDIS_REGISTER_RBP || (mem.base==ZYDIS_REGISTER_RBP &&
                (mem.index!=ZYDIS_REGISTER_NONE || mem.disp.value+frame->bias<end))) return Route::Reject;
        }
        return Route::Fall;
    });
    return valid ? frame : std::nullopt;
}

// A direct call may simultaneously need integer reset evidence and a
// veto for an unexpected stack argument. Both use the same physical
// setters. The longer stack window cannot extend the integer suffix.
void observe(const Image &image,const PeerBody &code,Position it,PeerGroup &owner,unsigned &guarded,
             bool ordinary,const WinCallTrial *requested) {
    const auto pc=it->ip;
    // A separate cleanup funclet cannot bypass the local setup. Keep
    // register-only evidence to a complete mixed four-position group,
    // never an integer reset or a potentially open suffix.
    if (code.external_cleanups &&
        (!requested || (!requested->stack[0] && !(requested->vectors && requested->bits[3])))) return;
    if (requested) {
        if (requested->projected && requested->saved_site==pc) return;
        // A short competing assignment in the original target
        // interval always vetoes an empty trial. Only the caller CFG
        // can supply positive evidence, including a genuine reset.
        if (!*requested) {
            if (reset_sources(image,code,owner,it,pc)==ResetSource::Setup) owner.counts|=2u;
            return;
        }
    }
    const auto call=it;
    const WinCallTrial empty{};
    const auto &trial=requested ? *requested : empty;
    const bool projected=trial.stack[0] && (trial.holes || trial.projected);
    std::optional<Win64PointerFrame> frame;
    bool saw_setcc=false;
    auto saved=ZYDIS_REGISTER_NONE;
    unsigned written=0,integer=0,vectors=0,consumed=0,seen=0;
    constexpr auto stack_end=32+8*static_cast<int>(WinStackWidths{}.size());
    // Only the first adjacent extra slot is needed to establish a
    // longer group. Keep scanning past disjoint local writes so an
    // earlier setup of that extra slot can still veto the trial.
    const auto slots=std::find(trial.stack.begin(),trial.stack.end(),0)-trial.stack.begin();
    const auto group_end=slots ? 40+8*static_cast<int>(slots) : stack_end;
    const unsigned expected_stack=(1u<<slots)-1;
    unsigned stack_gpr=0,stack_xmm=0,needs_integer=0,addressed=0,stored_gpr=0;
    bool widths=true,full_required=true,older=false,interrupted=false,split_integer=false;
    const auto label=std::upper_bound(code.labels.begin(),code.labels.end(),it->ip);
    const auto start=label==code.labels.begin() ? 0u : *std::prev(label);
    auto first_write=call,begin=call;
    unsigned prefix=0,wide=0,read=0;
    bool conditional=false,dependent=false;
    // A scratch move or comparison may precede the setup but may not
    // connect it to older assignments.
    const auto setter=[&](const Win64Setup &op) {
        const auto &ins=op.ins;
        if (it->flow==Flow::Conditional) {
            if (!prefix || !abi_flag_branch(ins)) return false;
            conditional=true;
            return true;
        }
        if (ins.operand_count_visible!=2) return false;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP) return true;
        if (dst.size<32 || op.destination()<0) return false;
        const auto bit=slot(dst.reg.value);
        const bool clear=ins.mnemonic==ZYDIS_MNEMONIC_XOR && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            dst.reg.value==src.reg.value;
        if (!clear && ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
            ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX &&
            ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) return false;
        if (!bit) return true;
        if (prefix && first_write!=begin) return false;
        if ((read|prefix)&bit) {
            prefix=0;
            return false;
        }
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) read|=slot(src.mem.base)|slot(src.mem.index);
        else if (!clear && src.type==ZYDIS_OPERAND_TYPE_REGISTER) read|=slot(src.reg.value);
        // MOV RCX,[RCX] supplies a new pointer but inherits its
        // address. Record the physical slots without crediting an
        // independent reset to this group.
        dependent|=(read&bit)!=0;
        prefix|=bit;
        if (dst.size==64) wide|=bit;
        first_write=it;
        return true;
    };
    bool counting=!slots && !trial.vectors,stack=bool(requested) && pc>start;
    const auto &cfg=owner.graph(code);
    bool rejected=false;
    const auto index=unsigned(call-code.ops.begin());
    constexpr unsigned prefix_limit=12;
    const auto window=stack ? 32u : prefix_limit;
    unsigned left=window;
    const auto *stop=Win64Setup::before(image,cfg,index,window,left,[&](const Win64Setup &physical) {
        counting&=physical.depth<prefix_limit;
        stack&=it->ip>start;
        if (!counting && !stack) return false;
        const auto next=it->ip;
        it=code.ops.begin()+physical.index;
        if (counting) {
            counting=setter(physical);
            if (counting) begin=it;
        }
        if (!stack) return counting;
        const auto &op=physical.flow;
        const auto &ins=physical.ins;
        const auto *ops=physical.ops;
        if (op.flow==Flow::Conditional) {
            if (!slots) {stack=false;return true;}
            // Do not grow an already complete group across the guard.
            // A value saved for its failure arm can occupy the next slot.
            return (written&expected_stack)!=expected_stack && abi_flag_branch(ins) && op.target!=next;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) return true;
        // A complete group must not grow across an instruction we
        // would otherwise stop at. For an incomplete setup,
        // VZEROUPPER leaves the low XMM lanes and GPRs untouched.
        // Sign-extension of AX/EAX cannot set an argument register.
        const bool missing=(written&expected_stack)!=expected_stack;
        const bool pending=slots && (trial.vectors ? !older && (missing || (integer|vectors)!=15) :
            missing || std::popcount(integer)<2 || (trial.required&~integer));
        if (pending && (ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER ||
            (!(stored_gpr&1) && (ins.mnemonic==ZYDIS_MNEMONIC_CDQE || ins.mnemonic==ZYDIS_MNEMONIC_CWDE)))) {
            interrupted=true;
            return true;
        }
        if (!ins.operand_count_visible || ins.mnemonic==ZYDIS_MNEMONIC_PUSH ||
            ins.mnemonic==ZYDIS_MNEMONIC_POP || ins.mnemonic==ZYDIS_MNEMONIC_XCHG) return false;
        const auto &dst=ops[0];
        if (!(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
            if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP) return true;
            return false;
        }
        const bool clear=dst.type==ZYDIS_OPERAND_TYPE_REGISTER && ins.operand_count_visible==2 &&
            (ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].reg.value==dst.reg.value;
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP) return false;
            const auto reg=slot(dst.reg.value);
            const auto id=xmm_id(dst.reg.value);
            // LEA can pass a local buffer either in a register or
            // through a pointer stored in an outgoing stack slot.
            const auto gpr=gpr_number(dst.reg.value);
            if (gpr>=0) {
                const auto source=1u<<gpr;
                // A register that is overwritten closer to the call,
                // or outside the argument bank, cannot be a new setter.
                // Keep looking for independent writes to the other slots.
                if (!older && !clear && pending && !(reg&~integer) && !(stored_gpr&source) &&
                    dst.actions==(ZYDIS_OPERAND_ACTION_READ|ZYDIS_OPERAND_ACTION_WRITE)) {
                    switch (ins.mnemonic) {
                    case ZYDIS_MNEMONIC_ADD:case ZYDIS_MNEMONIC_SUB:case ZYDIS_MNEMONIC_AND:
                    case ZYDIS_MNEMONIC_OR:case ZYDIS_MNEMONIC_XOR:case ZYDIS_MNEMONIC_SHL:
                    case ZYDIS_MNEMONIC_SHR:case ZYDIS_MNEMONIC_SAR:
                    case ZYDIS_MNEMONIC_INC:case ZYDIS_MNEMONIC_DEC:interrupted=true;return true;
                    default:break;
                    }
                }
                if (((reg&~integer) || (stored_gpr&source)) && ins.mnemonic==ZYDIS_MNEMONIC_LEA &&
                    dst.size==64 && ops[1].mem.base==ZYDIS_REGISTER_RSP &&
                    ops[1].mem.index==ZYDIS_REGISTER_NONE) {
                    const auto offset=ops[1].mem.disp.value;
                    if (offset>=32 && offset<stack_end) addressed|=1u<<((offset-32)/8);
                }
                stored_gpr&=~source;
            }
            if (older) return true;
            // A temporary that supplied a proved stack slot is not
            // another argument of the same ordinal. It cannot stand
            // in for the matching register in the other bank. A later
            // write, if present, was checked before we saw the store.
            if (reg && (reg&stack_gpr&trial.vectors)) {
                if (clear || dst.actions==ZYDIS_OPERAND_ACTION_WRITE) return true;
                return false;
            }
            if (id>=0 && id<4 && (stack_xmm&(1u<<id)) && !(trial.vectors&(1u<<id))) {
                const unsigned bit=1u<<id;
                if (trial.required&bit) widths=false;
                needs_integer|=bit;
                if (!(dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    (dst.actions==ZYDIS_OPERAND_ACTION_WRITE || xmm_write(ins,ops,15).zero==15)) return true;
                return false;
            }
            // A conditional or read/modify/write destination cannot
            // establish a fresh register. It does not invalidate the
            // other positions already proved closer to the call.
            if (!clear && dst.actions!=ZYDIS_OPERAND_ACTION_WRITE &&
                !(id>=0 && id<4 && (trial.vectors&(1u<<id)))) {
                if ((trial.vectors&reg) || (id>=0 && id<4 && !(trial.vectors&(1u<<id))))
                    widths=false;
                return false;
            }
            // Check even the positions already read by the target. A
            // conflicting class or a narrow last write cannot support a
            // different caller. Retain longer groups as vetoes.
            if (reg && !(integer&reg)) {
                const auto width=trial.bits[std::countr_zero(reg)];
                if ((reg&trial.required) && dst.size<width) full_required=false;
                if ((reg&trial.vectors) || (dst.size<32 && (dst.size<width || (reg&trial.required) ||
                        (dst.reg.value>=ZYDIS_REGISTER_AH && dst.reg.value<=ZYDIS_REGISTER_BH))))
                    widths=false;
                integer|=reg;
            } else if (id>=0 && id<4 && !(seen&(1u<<id))) {
                const auto flag=1u<<id;
                seen|=flag;
                // A scratch input of the final scalar computation can
                // share an ordinal with a separately prepared integer.
                // Never use it to fill a missing position.
                if ((consumed&flag) && !(trial.vectors&flag) && (integer&flag)) return true;
                const auto width=trial.bits[id];
                const auto effect=xmm_write(ins,ops,width==32 ? 1u : 3u);
                if (!(trial.vectors&flag) || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                    !xmm_argument_write(ins,effect,width,(trial.typed_setup&flag)!=0)) widths=false;
                else if ((trial.typed_setup&flag) && !trial.stack[0]) {
                    for (unsigned i=1;i<ins.operand_count_visible;++i) {
                        if (!effect.inputs[i] || ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                        const auto src=xmm_id(ops[i].reg.value);
                        if (src>=0 && src<4) consumed|=1u<<src;
                    }
                }
                vectors|=flag;
            }
            return true;
        }
        using Store=Win64Setup::Store;
        const auto store=Win64Setup::store(ins,ops);
        if ((store!=Store::Fixed && dst.actions!=ZYDIS_OPERAND_ACTION_WRITE) ||
            dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.index!=ZYDIS_REGISTER_NONE) return false;
        const bool copy=store==Store::Move || store==Store::Vector;
        const auto off=dst.mem.disp.value;
        if (!physical.depth && !slots && !trial.vectors) saved=win64_rsp_copy(ins,ops,false,win64_abi.shadow);
        // SETcc writes one byte unconditionally. Check its width like
        // a MOV, but it has no second operand to trace.
        const bool flag=slots && store==Store::Flag &&
            dst.mem.base==ZYDIS_REGISTER_RSP && off>=32 && off<group_end && off<stack_end &&
            !(off%8) && (pending || (off==group_end-8 && !(written&~expected_stack)));
        if (ins.operand_count_visible!=2 && !flag) return false;
        saw_setcc|=flag;
        if (dst.mem.base!=ZYDIS_REGISTER_RSP) {
            // Only cross a fixed local when the current group cannot yet
            // corroborate the trial. Retain the first extra slot as a veto.
            if (dst.mem.base!=ZYDIS_REGISTER_RBP || !pending || trial.vectors || (written&~expected_stack) ||
                start>code.ops.front().ip || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !dst.size || dst.size>64) return false;
            if (!frame) frame=peer_frame(image,code,call,group_end,owner.graph(code));
            if (!frame || op.ip<frame->body || off+frame->bias<group_end ||
                off+frame->bias+dst.size/8>frame->bytes) return false;
            interrupted=true;
            return true;
        }
        if (off<32) return false;
        // A disjoint copy can split an integer setup. An extra slot
        // is a veto when the whole longer group is already present.
        // Do not grow an isolated spill into such a group.
        if (off>=group_end && pending && !trial.vectors && written && !older &&
            std::popcount(integer)<2 && (!(written&~expected_stack) || !(written&(written+1))) &&
            copy) {
            split_integer=true;
            return true;
        }
        if (off>=stack_end) {
            // Spills beyond the entire tracked area do not occupy
            // a scalar register. Do not skip the first extra slot.
            if (!slots && trial.vectors && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                (dst.size==32 || dst.size==64) && !(off%8)) return true;
            if (pending && (!written || trial.vectors) && off>=group_end &&
                copy) {
                interrupted=true;
                return true;
            }
            return false;
        }
        if (off>=group_end) {
            if (!copy) return false;
            // An older setup will count only if all four registers match.
            if (pending && trial.vectors && written && std::popcount(integer|vectors)<2) {
                interrupted=true;
                return true;
            }
            // Older scratch registers cannot corroborate the group.
            // Keep scanning for a conflicting store in its next slot.
            if (written) {
                if (std::popcount(integer|vectors)<2) return false;
                older=true;
            }
            return true;
        }
        if (off%8 || !frame_slot(dst,ins.address_width) || !dst.size || store==Store::Unknown) {
            rejected=true;
            return false;
        }
        const auto ordinal=static_cast<unsigned>((off-32)/8);
        if (dst.size>64) {
            // An aligned start and whole slots are required even for
            // unaligned SIMD stores. Nonvolatile saves may look like
            // an argument group and cannot corroborate another caller.
            // A block copy can also initialize a local object beside
            // the arguments. Require independent callee evidence for
            // every position before counting it, even for a veto.
            if (dst.size%64 || ops[1].size!=dst.size || store!=Store::Vector) {rejected=true;return false;}
            if (off+dst.size/8>stack_end || !trial.stack[ordinal+dst.size/64-1]) {
                widths=false;
                return true;
            }
            const auto id=xmm_id(ops[1].reg.value);
            if (id<0 || (id>=6 && id<=15)) {rejected=true;return false;}
            const auto mask=((1u<<(dst.size/64))-1u)<<ordinal;
            if ((mask&~written) && id<4) stack_xmm|=1u<<id;
            written|=mask;
            return true;
        }
        if (!(written&(1u<<ordinal))) {
            if (dst.size<trial.stack[ordinal]) widths=false;
            else if (!flag && trial.stack[ordinal] && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto gpr=gpr_number(ops[1].reg.value);
                if (gpr>=0 && dst.size==64) stored_gpr|=1u<<gpr;
                stack_gpr|=slot(ops[1].reg.value);
                const auto id=xmm_id(ops[1].reg.value);
                if (id>=0 && id<4) stack_xmm|=1u<<id;
            }
        }
        written|=1u<<ordinal;
        return true;
    });
    const bool reset=stop && counting && window-left<=prefix_limit && !stop->no_return &&
        stop->target!=stop->ip+stop->length && !code.transfer(stop->ip);
    if (prefix && !(prefix&(prefix+1)) && start<=first_write->ip) {
        const auto count=1u<<std::bit_width(prefix);
        owner.counts|=count;
        if (wide&std::bit_floor(prefix)) owner.wide|=count;
        if (!dependent) {
            if (reset && start<begin->ip) (conditional ? guarded : owner.fresh)|=count;
            else if (ordinary && !(guarded&count) &&
                     reset_sources(image,code,owner,first_write,pc)==ResetSource::Returned) guarded|=count;
        }
    }
    if (!requested) return;
    if (!rejected && trial.vectors && (trial.peers || trial.typed_setup) && !trial.stack[0] && !written) {
        unsigned expected=0;
        for (unsigned i=0;i<trial.bits.size();++i) if (trial.bits[i]) expected|=1u<<i;
        if (widths && vectors==trial.vectors && (integer|vectors)==expected) owner.scalar_repeated=true;
        // Another complete group which continues at the next
        // ordinal keeps an open candidate from closing too early.
        if (trial.peers && (vectors&expected)==trial.vectors && (integer&expected)==(expected^trial.vectors) &&
            ((integer|vectors)&(expected+1))) owner.scalar_longer=true;
    }
    if (written&addressed) {
        // Retain independent lower slots as possible conflicts.
        written&=(1u<<std::countr_zero(addressed))-1;
        widths=false;
    }
    bool matched=false;
    const auto positions=std::popcount(integer|vectors);
    if (rejected || (written&(written+1)) || (split_integer && integer!=15 && positions>=2)) written=0;
    if (written && positions<2) {
        // A wrapper may supply everything from its own entry. Require
        // the shared projection's exact same-position copy for every
        // slot. An extra write still vetoes a shorter trial.
        if (slots && written>=expected_stack && !integer && !vectors && !needs_integer && widths &&
            start==code.ops.front().ip && !code.dispatch && !code.external_cleanups &&
            call-code.ops.begin()<=32 && confirm_forwarded_peer(image,owner.graph(code),pc,trial,
                                                               static_cast<unsigned>(slots),owner.projection))
            matched=written==expected_stack;
        else written=0;
    } else if (written) {
        if (!slots && !trial.vectors && !owner.unpaired_stack) {
            // Only the immediately adjacent inverse pair can explain a
            // first-slot save. It never supplies a missing position.
            const auto reg=slot(saved);
            const auto paired=[&] {
                if (!reg || trial.bits[std::countr_zero(reg)]!=64 || call->no_return ||
                    call+1==code.ops.end() || call[1].flow!=Flow::Next ||
                    pc+call->length!=call[1].ip || std::ranges::binary_search(code.labels,call[1].ip)) return false;
                const auto load=cfg.micro_ir().read(image,call[1].ip,call[1].length);
                return load && win64_rsp_copy(*load.ins,load.operands.data(),true,win64_abi.shadow)==saved;
            };
            owner.unpaired_stack=trial.bits[3] || (integer&8) || vectors || !paired();
        }
        // Interrupted groups need all four positions. A mismatched
        // bank or a narrow setter may veto, but never supplies a gap.
        matched=widths && (!interrupted || (integer==(15u^trial.vectors) &&
            (!trial.vectors || full_required))) && vectors==trial.vectors &&
            !((trial.required|needs_integer)&~integer);
    }
    // Sparse positions always require a complete projection, as do
    // calls with supporting definitions outside this physical suffix.
    const auto highest=std::bit_floor(written);
    owner.stack_seen|=highest;
    if (matched && (!projected || (!trial.holes && written==expected_stack))) {
        owner.stack_repeated|=highest;
        owner.plain_stack|=(integer || vectors) && !frame && !saw_setcc && written==expected_stack;
    } else if (projected && !code.dispatch && !code.external_cleanups && !(owner.stack_seen>>slots) &&
               confirm_stack_peer(image,owner.graph(code),pc,trial,owner.stack_seen,owner.projection)) {
        const auto expected=1u<<(slots-1);
        owner.stack_seen|=expected;
        owner.stack_repeated|=expected;
    }
}

// Sample a bounded neighborhood only for ambiguous outer calls. Raw E8
// matches select small runtime functions for the existing flow decoder.
// Neither a byte match nor a previous interactive query is evidence.
constexpr U32 peer_radius=256*1024,peer_tile=64*1024;
// One bit per length, in the same numbering as CallPeers::counts.
unsigned integer_group(const WinCallTrial &trial) {
    if (trial.stack[0] || trial.vectors || (!trial && !trial.projected)) return 0;
    return 1u<<(std::find(trial.bits.begin(),trial.bits.end(),0)-trial.bits.begin());
}

// Cache the exact interval. At a section edge only part of a tile
// may be usable and the window need not be centered on the caller.
struct PeerWindow {
    U32 start=0,size=0;
    bool operator==(const PeerWindow &) const=default;
};

// Candidate positions are immutable across width, class and excluded-owner
// trials. Even a match inside an immediate pays the original sampling cost.
// This index carries no decoded instructions, input evidence or owner votes.
struct PeerSites {
    static constexpr unsigned small=12,large=6,common=48,extra=24;
    struct Owner {Image::RuntimePiece piece; unsigned begin,end; bool ordinary;};
    std::array<Owner,small+large> owners;
    // A trial may retain the first site in each remaining owner.
    std::array<U32,common+extra+small+large> sites;
    unsigned count=0;
};

std::shared_ptr<const PeerSites> candidates_for(const Image &image,U32 target,PeerWindow window,bool trial) {
    const auto *section=image.readonly_section(window.size ? window.start : target,1,true);
    if (!section || !(section->characteristics&0x20000000u)) return {};
    const auto start=window.size ? window.start : std::max(section->rva,target-std::min(target,peer_radius));
    const auto wanted=window.size ? window.size : target-start+peer_radius;
    auto bytes=image.at(start,true);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),wanted));
    if (bytes.size()<5 || !image.contiguous_code(start,bytes.size())) return {};
    // A local decode window need not cover all prospective call sites.
    // Retain the same peer radius across disjoint records in a dump.
    std::vector<std::uint8_t> joined;
    if (image.windows && bytes.size()<wanted) {
        const auto n=std::min(wanted,image.available_end(start,bytes.size())-start);
        if (bytes.size()<n) {
            joined.reserve(n);
            while (joined.size()<n) {
                const auto part=image.at(start+static_cast<U32>(joined.size()),true);
                if (part.empty()) return {};
                const auto size=std::min(n-joined.size(),part.size());
                joined.insert(joined.end(),part.data(),part.data()+size);
            }
            bytes=joined;
        }
    }
    const auto *p=bytes.data(),*limit=p+bytes.size()-4;
    // One slot for the first hit in each owner plus one per charged
    // site bounds the arrays even when many byte matches are spurious.
    auto sample=std::make_shared_for_overwrite<PeerSites>();
    unsigned owners=PeerSites::small,remaining=PeerSites::common,candidates=256,used=0;
    unsigned extended=PeerSites::large,extra_sites=PeerSites::extra,extra_bytes=PeerBodies::extended_bytes;
    U32 last=UINT32_MAX;
    while (p<limit && candidates && (remaining || extra_sites || (trial && (owners || extended)))) {
        p=static_cast<const std::uint8_t *>(std::memchr(p,0xe8,limit-p));
        if (!p) break;
        const U32 pc=start+static_cast<U32>(p-bytes.data());
        const auto disp=xref::detail::signed32(++p);
        if (std::int64_t(pc)+5+disp!=target || !disp) continue;
        --candidates;
        const auto owner=image.runtime_piece(pc);
        if (!owner || owner->entry==target || owner->entry!=owner->begin || owner->entry_end!=owner->end ||
            owner->end-pc<5) continue;
        const auto length=owner->end-owner->begin;
        const bool ordinary=!owner->handler_flags && length<=4096;
        auto &sites=ordinary ? remaining : extra_sites;
        // One large loop can use up every site in this class. For a
        // trial, retain the first call in each remaining independent
        // owner. Both the owner count and decoded byte cap still apply.
        if (!sites && (!trial || owner->begin==last)) continue;
        if (owner->begin!=last) {
            if (!ordinary && length>extra_bytes) continue;
            auto &allowance=ordinary ? owners : extended;
            if (!allowance) {sites=0;continue;}
            if (!image.readonly_section(owner->begin,length,true)) continue;
            --allowance;
            last=owner->begin;
            if (!ordinary) extra_bytes-=length;
            sample->owners[sample->count++]={*owner,used,used,ordinary};
        }
        sample->sites[used++]=pc;
        sample->owners[sample->count-1].end=used;
        if (sites) --sites;
        if (trial && !sites) {
            // No further sites in this runtime range can count. Do not
            // let repeated E8 bytes consume the remaining candidate budget.
            p=bytes.data()+std::min<std::size_t>(owner->end-start,bytes.size()-4);
        }
    }
    return sample;
}

PeerEvidence inspect(const Image &image,U32 target,PeerBodies &bodies,const WinCallTrial *trial,
                     const PeerSites &sites,bool remote) {
    PeerEvidence result;
    const auto expected=trial && trial->stack[0] ? 1u<<(std::find(trial->stack.begin(),
        trial->stack.end(),0)-trial->stack.begin()-1) : 0u;
    const unsigned registers=trial ? integer_group(*trial) : 0u;
    unsigned guarded=0,stack=0,projection_budget=4096;
    bool scalar=false,plain=false;
    ExceptionRootScan exceptions(image);
    for (const auto &item:std::span(sites.owners).first(sites.count)) {
        const auto listing=bodies.get(image,item.piece,exceptions);
        if (!listing || (listing->local_only && (!trial || !trial->projected || !*trial))) continue;
        PeerGroup group;
        for (const auto pc:std::span(sites.sites).subspan(item.begin,item.end-item.begin)) {
            if (listing->transfer(pc)) continue;
            const auto at=std::ranges::lower_bound(listing->ops,pc,{},&FlowInstruction::ip);
            const bool valid=at!=listing->ops.end() && at->ip==pc && at->length==5 &&
                at->flow==Flow::Call && at->target==target;
            // An additional remote window for an empty declaration
            // uses the complete projection for both matches and vetoes.
            const bool local=trial && !*trial && trial->site_only;
            if (valid && !local && (!remote || !trial || *trial))
                observe(image,*listing,at,group,guarded,item.ordinary,trial);
            // The short reverse scan can stop at a join or at a
            // distant definition. A complete forward projection of
            // this owner can still establish one independent setup.
            // A projected empty group can also disprove a prior
            // match. Inspect later submissions even after two owners.
            bool verified=false;
            if (trial && (*trial ? trial->projected : item.ordinary) && !expected && !listing->dispatch &&
                !listing->external_cleanups && !group.stack_seen &&
                (!*trial || (registers ? !((group.counts|result.repeated)&registers) :
                              !group.scalar_repeated && !result.scalar_repeated)) &&
                (group.projection || listing->ops.size()<=projection_budget)) {
                if (!group.projection) projection_budget-=static_cast<unsigned>(listing->ops.size());
                const auto proof=confirm_register_peer(image,group.graph(*listing),pc,*trial,group.projection);
                if (!valid) continue; // Reserve ordinary projection cost even for a raw byte match.
                verified=proof!=RegisterPeer::Unknown;
                if (proof==RegisterPeer::Group) {
                    if (!*trial) group.counts|=1u;
                    else if (registers) group.counts|=registers;
                    else group.scalar_repeated=true;
                } else if (proof==RegisterPeer::Pointer) result.pointer_owner=item.piece.entry;
                else if (proof==RegisterPeer::Competing) group.counts|=2u;
                else if (proof==RegisterPeer::Split) result.split_empty=true;
            }
            if (valid && local && !verified) observe(image,*listing,at,group,guarded,item.ordinary,trial);
        }
        // Every site can contradict the trial. Positive support from this
        // runtime entry is counted once and only against another owner.
        result.stack_seen|=group.stack_seen;
        result.unpaired_stack|=group.unpaired_stack;
        if (expected && item.piece.entry==trial->excluded_owner) {
            group.stack_repeated=0;
            group.plain_stack=false;
        }
        result.stack_repeated|=stack&group.stack_repeated;
        result.plain_stack|=plain && group.plain_stack;
        if ((group.stack_repeated&expected) || (group.counts&registers) ||
            (!expected && group.scalar_repeated)) result.matching_owner=item.piece.entry;
        result.scalar_repeated|=scalar && group.scalar_repeated;
        result.scalar_longer|=group.scalar_longer;
        result.repeated|=result.counts&group.counts;
        result.counts|=group.counts;
        result.fresh|=group.fresh;
        result.wide|=group.wide;
        stack|=group.stack_repeated;
        scalar|=group.scalar_repeated;
        plain|=group.plain_stack;
    }
    result.fresh|=guarded&result.repeated;
    return result;
}
} // namespace

struct Image::CallPeerCache {
    static constexpr unsigned bits=12;
    std::array<std::atomic<std::uint64_t>,1u<<bits> cells{};
    // The unqualified register summary cannot answer a width- and
    // class-specific stack query, even for the same target.
    struct Detail {
        U32 target=0;
        WinCallTrial trial;
        PeerEvidence result;
        PeerWindow window;
        std::shared_ptr<const PeerSites> sites;
    };
    std::array<Detail,512> details{};
    static constexpr unsigned remote_bits=8;
    std::array<Detail,1u<<remote_bits> remote{};
    std::mutex mutex;
    PeerBodies bodies;
};

static auto &peer_cache(const Image &image) {
    std::call_once(image.peers_once,[&]{image.call_peers=std::make_shared<Image::CallPeerCache>();});
    return *image.call_peers;
}

void remember_peer_overflow(const Image &image,FlowRange range) {
    // Exception roots, fragments and chained ranges can have a different
    // traversal order. A range over the byte allowance is never visited.
    if (!range.end || *range.end-range.start>PeerBodies::extended_bytes || image.symbols || image.sysv_abi()) return;
    const auto owner=image.runtime_piece(range.start);
    if (!owner || owner->begin!=range.start || owner->end!=*range.end || owner->handler_flags ||
        owner->entry!=owner->begin || owner->entry_end!=owner->end ||
        !image.readonly_section(range.start,*range.end-range.start,true)) return;
    peer_cache(image).bodies.remember({PeerBodies::range_key(*owner),{}});
}

static PeerEvidence cached_peers(const Image &image,U32 target,const WinCallTrial *trial,PeerWindow window={}) {
    if (!target || image.sysv_abi()) return {};
    auto &cache=peer_cache(image);
    const auto key=(target^(target>>12)^(window.start/peer_tile))*2654435761u;
    const auto index=key>>(32-Image::CallPeerCache::bits);
    auto &word=cache.cells[index];
    auto &slot=window.size ? cache.remote[key>>(32-Image::CallPeerCache::remote_bits)] :
                            cache.details[index%cache.details.size()];
    std::shared_ptr<const PeerSites> sites;
    if (trial) {
        std::lock_guard lock(cache.mutex);
        if (slot.window==window && slot.target==target) {
            if (slot.trial==*trial) return slot.result;
            sites=slot.sites;
        }
    } else {
        const auto memo=word.load(std::memory_order_relaxed);
        if ((memo>>32)==target)
            return {{unsigned(memo&31),unsigned((memo>>5)&31),unsigned((memo>>10)&31),unsigned((memo>>15)&31)}};
    }
    if (!sites) sites=candidates_for(image,target,window,trial!=nullptr);
    const auto result=sites ? inspect(image,target,cache.bodies,trial,*sites,window.size!=0) : PeerEvidence{};
    if (trial) {
        std::lock_guard lock(cache.mutex);
        slot={target,*trial,result,window,std::move(sites)};
        return result;
    }
    word.store((std::uint64_t(target)<<32)|result.counts|(result.fresh<<5)|(result.wide<<10)|
               (result.repeated<<15),std::memory_order_relaxed);
    return result;
}

CallPeers win64_call_peers(const Image &image,U32 target,const WinCallTrial *trial) {
    return cached_peers(image,target,trial);
}

// Bound the second scan to 128 KiB. Prefer a distant caller's own tile
// and a half tile on each side. Always retain conflicts found near
// the target. A runtime entry can count only once.
CallPeers win64_trial_peers(const Image &image,U32 target,const WinCallTrial &trial,U32 entry) {
    auto result=cached_peers(image,target,&trial);
    if (!target || !entry || image.sysv_abi()) return result;
    const unsigned count=static_cast<unsigned>(std::find(trial.stack.begin(),trial.stack.end(),0)-trial.stack.begin());
    const auto registers=integer_group(trial);
    if (count) {
        if ((result.plain_stack && result.supports_stack(count)) || (result.stack_seen>>count)) return result;
    } else if (registers) {
        // A longer or incompatible preparation in the original interval
        // is already a veto. Do not search past it for a better fit.
        if ((result.repeated&registers) || result.stack_seen || std::bit_floor(result.counts)>registers ||
            (result.fresh&~registers)) return result;
    } else if (!trial.vectors || result.scalar_repeated || result.scalar_longer || result.stack_seen) return result;
    const auto distance=std::max(target,entry)-std::min(target,entry);
    const bool covered=distance<=peer_radius-peer_tile*3/2 &&
        image.contiguous_code(std::min(target,entry),distance+1);
    // A register trial may have seen only this same owner at the
    // edge of a target-centred scan. One disjoint, bounded interval
    // can provide a second owner. Retain every incompatible finding.
    const bool adjacent=(count && !result.supports_stack(count) &&
        (!result.matching_owner || result.matching_owner==entry)) ||
        (!count && trial.projected && registers && result.matching_owner==entry &&
         (result.counts&registers) && !(result.repeated&registers));
    // A target-centred interval can spend its owner budget before
    // reaching the actual caller. Recheck the caller's bounded tile
    // when an independent owner is already known, even inside that
    // interval. Overlap can never count the same owner twice.
    const bool one_owner=!count && registers && trial.projected && result.matching_owner &&
        result.matching_owner!=entry && (result.counts&registers) && !(result.repeated&registers);
    if (covered && !adjacent && !one_owner) return result;
    const auto *section=image.readonly_section(entry,1,true);
    if (!section || entry<section->rva) return result;
    const U32 tile=entry-(entry-section->rva)%peer_tile;
    if (!tile || image.readonly_section(tile,1,true)!=section) return result;
    const auto start=std::max(section->rva,tile-std::min(tile,peer_tile/2));
    PeerWindow window{start,tile-start+peer_tile*3/2};
    const auto left=target-std::min(target,peer_radius);
    const auto right=std::uint64_t(target)+peer_radius;
    if (!one_owner && (covered || (start>=left && std::uint64_t(tile)+peer_tile*3/2<=right &&
                    image.contiguous_code(std::min(target,entry),std::size_t(distance)+1)))) {
        // Sample the nearer edge of the same code section once.
        if (!adjacent || section!=image.readonly_section(target,1,true)) return result;
        const auto end=image.available_end(entry,image.at(entry,true).size());
        const auto before=left-std::min(left,section->rva);
        const auto after=end>right ? end-static_cast<U32>(right) : 0u;
        if (!before && !after) return result;
        // Four bytes of overlap cover E8 instructions crossing the edge.
        constexpr auto span=peer_tile*2-4;
        if (before && (!after || entry<target)) {
            const auto take=std::min(before,span);
            window={left-take,take+4};
        } else window={static_cast<U32>(right)-4,std::min(after,span)+4};
    } else if (count && window.size<2*peer_tile) {
        // At the section start, use a clipped half-tile on the other
        // side only if the whole extension has contiguous code.
        const auto end=image.available_end(start,image.at(start,true).size());
        const auto size=end>start ? std::min(end-start,2*peer_tile) : 0u;
        if (size>window.size && image.contiguous_code(start,size)) window.size=size;
    }
    const auto next=cached_peers(image,target,&trial,window);
    const bool distinct=next.matching_owner && result.matching_owner && next.matching_owner!=result.matching_owner;
    result.stack_seen|=next.stack_seen;
    result.unpaired_stack|=next.unpaired_stack;
    result.scalar_longer|=next.scalar_longer;
    result.split_empty|=next.split_empty;
    if (count) {
        result.stack_repeated|=next.stack_repeated;
        if (distinct) result.stack_repeated|=1u<<(count-1);
    } else if (registers) {
        result.counts|=next.counts;
        result.wide|=next.wide;
        result.fresh|=next.fresh;
        result.repeated|=next.repeated;
        // The same runtime entry may occur in both intervals. Only
        // the requested count has an owner in each summary.
        if (distinct) result.repeated|=registers;
    } else result.scalar_repeated|=next.scalar_repeated || distinct;
    if (!result.matching_owner) result.matching_owner=next.matching_owner;
    if (next.pointer_owner && next.pointer_owner!=result.matching_owner)
        result.pointer_owner=next.pointer_owner;
    return result;
}
} // namespace dfa::native
