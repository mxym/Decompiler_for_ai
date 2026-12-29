#include "native_call_inputs.hpp"
#include "native_stack_calls.hpp"
#include "native_call_predecessors.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"
#include "native_local.hpp"
#include "native_xmm.hpp"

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
    switch (enclosing64(reg)) {
    case ZYDIS_REGISTER_RCX:return 1;
    case ZYDIS_REGISTER_RDX:return 2;
    case ZYDIS_REGISTER_R8:return 4;
    case ZYDIS_REGISTER_R9:return 8;
    default:return 0;
    }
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
struct PeerBody {
    std::vector<FlowInstruction> ops;
    std::vector<U32> labels,linked;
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

bool flags_only(const ZydisDecodedInstruction &ins) {
    return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
         (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
}

// A join before the first assignment may have a different returning
// call on each arm. Inspect each predecessor separately. A branch into
// the assignment group, a cycle or an unaccounted entry invalidates it.
// Never use this proof on exceptional roots or through computed jumps.
using Position=std::vector<FlowInstruction>::const_iterator;
bool prior_reset(const Image &image,const PeerBody &code,Position start,U32 call,bool *setup=nullptr) {
    if (code.dispatch || code.ops.size()>1024) return false;
    unsigned remaining=28,branches=4;
    const auto scan=[&](auto &self,Position pos)->bool {
        while (pos!=code.ops.begin() && remaining) {
            --remaining;
            const auto prev=std::prev(pos);
            const bool falls=prev->ip+prev->length==pos->ip && !prev->stops();
            if (std::binary_search(code.labels.begin(),code.labels.end(),pos->ip)) {
                if (!branches || (falls && pos==start)) return false;
                --branches;
                bool found=false;
                for (auto src=code.ops.begin();src!=code.ops.end();++src) {
                    if (src->target!=pos->ip) continue;
                    // Block order is arbitrary. Follow a later predecessor
                    // too. A cycle without a reset exhausts the branch
                    // budget, and this very call cannot reset its own group.
                    if (src==pos || (src->flow!=Flow::Jump && src->flow!=Flow::Conditional) ||
                        code.transfer(src->ip)) return false;
                    if (src->flow==Flow::Conditional) {
                        ZydisDecodedInstruction branch;
                        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                        if (!intel_decoder().read(image.at(src->ip,true),branch,ops) ||
                            branch.length!=src->length || !flags_only(branch)) return false;
                    }
                    if (!self(self,src)) return false;
                    found=true;
                }
                if (!found) return false;
                if (!falls) return true;
            } else if (!falls) return false;
            pos=prev;
            if (pos->flow==Flow::Call)
                return pos->ip!=call && !pos->no_return &&
                    pos->target!=pos->ip+pos->length && !code.transfer(pos->ip);
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(pos->ip,true),ins,ops) || ins.length!=pos->length ||
                ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
                return false;
            if (pos->flow==Flow::Conditional) {
                if (!flags_only(ins)) return false;
                continue;
            }
            if (pos->flow!=Flow::Next) return false;
            // Empty trials use the same predecessor proof, but even a
            // partial or vector preparation contradicts the empty group.
            if (setup) for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=ops[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto lane=xmm_id(v.reg.value);
                    if (!slot(v.reg.value) && (lane<0 || lane>=4)) continue;
                } else if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.base!=ZYDIS_REGISTER_RSP ||
                           v.mem.disp.value>=40 || v.mem.disp.value+v.size/8<=32) continue;
                *setup=true;
                return false;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP || ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
                ins.mnemonic==ZYDIS_MNEMONIC_CMP) continue;
            if (ins.operand_count_visible!=2) return false;
            const auto &dst=ops[0];
            if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !win64_nonvolatile_gpr(dst.mem.base) ||
                    dst.mem.base==ZYDIS_REGISTER_RBP || dst.mem.index!=ZYDIS_REGISTER_NONE) return false;
                continue;
            }
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(dst.reg.value)<0 ||
                enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP || slot(dst.reg.value)) return false;
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
            case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_AND:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_XOR:
            case ZYDIS_MNEMONIC_OR: break;
            default:return false;
            }
        }
        return false;
    };
    return scan(scan,start);
}

// A store through RBP may be a private local interleaved with the
// outgoing arguments. Verify the frame against the unwind record, then
// require an uninterrupted path from its establishment to this call.
std::optional<Win64PointerFrame> peer_frame(const Image &image,const PeerBody &code,Position call,unsigned end) {
    const auto entry=code.ops.front().ip;
    if (code.dispatch || code.external_cleanups || call-code.ops.begin()>32) return {};
    const auto owner=image.runtime_piece(call->ip);
    if (!owner || owner->begin!=entry || owner->handler_flags) return {};
    const auto frame=checked_pointer_frame(image,entry,owner->end);
    if (!frame || frame->body>call->ip || frame->bias<end) return {};
    for (auto it=code.ops.begin();it!=call;++it) {
        if (it->ip+it->length!=std::next(it)->ip) return {};
        if (it->ip<frame->body) continue;
        if (it->flow!=Flow::Next && it->flow!=Flow::Conditional) return {};
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(it->ip,true),ins,ops) || ins.length!=it->length ||
            ins.address_width!=64 || (it->flow==Flow::Conditional && !flags_only(ins))) return {};
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &v=ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto dst=enclosing64(v.reg.value);
                if (dst==ZYDIS_REGISTER_RBP || dst==ZYDIS_REGISTER_RSP) return {};
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (v.mem.index==ZYDIS_REGISTER_RBP || (v.mem.base==ZYDIS_REGISTER_RBP &&
                 (v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.disp.value+frame->bias<end)))) return {};
        }
    }
    return frame;
}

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
};

// A caller may use the first outgoing slot to preserve a live pointer
// across a call. The identical register must be stored last and loaded
// first, with no alternate entry between. This is only counterevidence
// to an extra slot. It can never supply a position in a proposed layout.
bool first_slot_save(const Image &image,const PeerBody &code,Position call,const WinCallTrial &trial) {
    if (call==code.ops.begin() || call+1==code.ops.end() || call->no_return ||
        code.transfer(call->ip) || call[-1].ip+call[-1].length!=call->ip ||
        call->ip+call->length!=call[1].ip ||
        std::binary_search(code.labels.begin(),code.labels.end(),call->ip) ||
        std::binary_search(code.labels.begin(),code.labels.end(),call[1].ip)) return false;
    ZydisRegister saved=ZYDIS_REGISTER_NONE;
    for (int load=0;load<=1;++load) {
        const auto &op=call[load ? 1 : -1];
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (op.flow!=Flow::Next || !intel_decoder().read(image.at(op.ip,true),ins,ops) ||
            ins.length!=op.length || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 ||
            ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
        const auto &mem=ops[load];
        const auto &reg=ops[1-load];
        if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.size!=64 || mem.mem.base!=ZYDIS_REGISTER_RSP ||
            mem.mem.index!=ZYDIS_REGISTER_NONE || mem.mem.disp.value!=32 ||
            reg.type!=ZYDIS_OPERAND_TYPE_REGISTER || reg.size!=64) return false;
        if (load) return saved==reg.reg.value;
        saved=reg.reg.value;
        const auto pos=slot(saved);
        if (!pos || trial.bits[std::countr_zero(pos)]!=64) return false;
    }
    return false;
}

// A wrapper can leave the whole integer bank unchanged. Require each
// outgoing slot to be a same-width copy of the corresponding incoming
// slot. This is corroboration only for positions the target already
// consumed, never a setter for an unobserved register.
bool forwarded_group(const Image &image,const PeerBody &code,Position call,const WinCallTrial &trial,unsigned slots) {
    if (code.dispatch || call-code.ops.begin()>32 || trial.required || trial.vectors ||
        std::ranges::find(trial.bits,0)!=trial.bits.end()) return false;
    const auto owner=image.runtime_piece(call->ip);
    if (!owner || owner->handler_flags) return false;
    const auto frame=image.fixed_stack_allocation(call->ip);
    if (!frame || frame->begin!=code.ops.front().ip || frame->probe_call || frame->bytes<32+8*slots) return false;
    // Index by physical register to kill aliases on every write. The
    // store must still read the exact slice loaded (e.g. AL vs AH).
    struct Copy {ZydisRegister reg; unsigned mask;};
    std::array<Copy,16> copies{};
    unsigned written=0;
    OriginCache cache;
    for (auto it=code.ops.begin();it!=call;++it) {
        if (it->ip+it->length!=std::next(it)->ip || it->flow!=Flow::Next) return false;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(it->ip,true),ins,ops) || ins.length!=it->length ||
            ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
        // The fixed frame checker limits the prologue instructions.
        // A MOV within that prologue can still replace an input.
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV) {
            if (it->ip<frame->body || ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            return false;
        }
        const auto &dst=ops[0],&src=ops[1];
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto reg=gpr_number(dst.reg.value);
            if (reg<0 || reg==4 || slot(dst.reg.value)) return false;
            copies[reg]={};
            if (it->ip<frame->body || src.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                !frame_slot(src,ins.address_width) || src.mem.base!=ZYDIS_REGISTER_RSP ||
                src.mem.disp.value<std::int64_t(frame->bytes)+40) continue;
            const auto row=static_cast<unsigned>(it-code.ops.begin());
            const StackBlock block{std::span(code.ops).first(row+1)};
            unsigned remaining=StackBlock::single_read_work(row);
            const auto from=stack_origin(image,frame->begin,{&block,1},row,{0,src.size,0},remaining,cache);
            if (!from || from->incoming.empty() || !from->stores.empty() || from->assumes_call_frame) continue;
            const auto offset=from->incoming_address-40;
            if (offset<0 || offset>=8*slots || offset%8) continue;
            if (trial.stack[offset/8]==src.size) copies[reg]={dst.reg.value,1u<<(offset/8)};
        } else {
            if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || !frame_slot(dst,ins.address_width) ||
                dst.mem.base!=ZYDIS_REGISTER_RSP) return false;
            const auto off=dst.mem.disp.value;
            if (it->ip<frame->body || off>=32+8*slots) continue;
            if (off<32 || off%8 || src.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            const auto reg=gpr_number(src.reg.value);
            const auto bit=1u<<((off-32)/8);
            if (reg<0 || copies[reg].reg!=src.reg.value || copies[reg].mask!=bit || (written&bit)) return false;
            written|=bit;
        }
    }
    return written==(1u<<slots)-1 && std::none_of(call,code.ops.end(),[&](const auto &op) {
        return (op.flow==Flow::Jump || op.flow==Flow::Conditional) && op.target==frame->begin;
    });
}

// Count independently prepared stack ranges. Only the nearest writes to
// one RSP epoch count. A store seen on another path, behind a call, or
// through a possibly aliasing address cannot fill a gap in this group.
void stack_group(const Image &image,const PeerBody &code,Position it,const WinCallTrial &trial,PeerEvidence &out) {
    const auto call=it;
    std::optional<Win64PointerFrame> frame;
    bool saw_setcc=false;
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
    for (unsigned steps=0;steps<32 && it!=code.ops.begin() && it->ip>start;++steps) {
        const auto next=it->ip;
        const auto &op=*--it;
        // The last incoming label bounds this scan. On the fallthrough
        // of an ordinary Jcc, earlier setters in the same run still
        // reach the call. A bypass edge would be a later label.
        const bool condition=op.flow==Flow::Conditional && slots;
        if (op.ip+op.length!=next || (op.flow!=Flow::Next && !condition)) break;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(op.ip,true),ins,ops) || ins.length!=op.length ||
            ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
        if (condition) {
            // Do not grow an already complete group across the guard.
            // A value saved for its failure arm can occupy the next slot.
            const auto expected=(1u<<slots)-1;
            if ((written&expected)==expected || !flags_only(ins) || op.target==next) break;
            continue;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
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
            continue;
        }
        if (!ins.operand_count_visible || ins.mnemonic==ZYDIS_MNEMONIC_PUSH ||
            ins.mnemonic==ZYDIS_MNEMONIC_POP || ins.mnemonic==ZYDIS_MNEMONIC_XCHG) break;
        const auto &dst=ops[0];
        if (!(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
            if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP) continue;
            break;
        }
        const bool clear=dst.type==ZYDIS_OPERAND_TYPE_REGISTER && ins.operand_count_visible==2 &&
            (ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].reg.value==dst.reg.value;
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP) break;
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
                    case ZYDIS_MNEMONIC_INC:case ZYDIS_MNEMONIC_DEC:interrupted=true;continue;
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
            if (older) continue;
            // A temporary that supplied a proved stack slot is not
            // another argument of the same ordinal. It cannot stand
            // in for the matching register in the other bank. A later
            // write, if present, was checked before we saw the store.
            if (reg && (reg&stack_gpr&trial.vectors)) {
                if (clear || dst.actions==ZYDIS_OPERAND_ACTION_WRITE) continue;
                break;
            }
            if (id>=0 && id<4 && (stack_xmm&(1u<<id)) && !(trial.vectors&(1u<<id))) {
                const unsigned bit=1u<<id;
                if (trial.required&bit) widths=false;
                needs_integer|=bit;
                if (!(dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    (dst.actions==ZYDIS_OPERAND_ACTION_WRITE || xmm_write(ins,ops,15).zero==15)) continue;
                break;
            }
            // A conditional or read/modify/write destination cannot
            // establish a fresh register. It does not invalidate the
            // other positions already proved closer to the call.
            if (!clear && dst.actions!=ZYDIS_OPERAND_ACTION_WRITE &&
                !(id>=0 && id<4 && (trial.vectors&(1u<<id)))) {
                if ((trial.vectors&reg) || (id>=0 && id<4 && !(trial.vectors&(1u<<id))))
                    widths=false;
                break;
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
                if ((consumed&flag) && !(trial.vectors&flag) && (integer&flag)) continue;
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
            continue;
        }
        const bool fixed=fixed_memory_assignment(ins,ops);
        if ((!fixed && dst.actions!=ZYDIS_OPERAND_ACTION_WRITE) || dst.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            dst.mem.index!=ZYDIS_REGISTER_NONE) break;
        const auto off=dst.mem.disp.value;
        // SETcc writes one byte unconditionally. Check its width like
        // a MOV, but it has no second operand to trace.
        const bool flag=slots && stack_setcc(ins,dst) &&
            dst.mem.base==ZYDIS_REGISTER_RSP && off>=32 && off<group_end && off<stack_end &&
            !(off%8) && (pending || (off==group_end-8 && !(written&~expected_stack)));
        if (ins.operand_count_visible!=2 && !flag) break;
        saw_setcc|=flag;
        if (dst.mem.base!=ZYDIS_REGISTER_RSP) {
            // Only cross a fixed local when the current group cannot yet
            // corroborate the trial. Retain the first extra slot as a veto.
            if (dst.mem.base!=ZYDIS_REGISTER_RBP || !pending || trial.vectors || (written&~expected_stack) ||
                start>code.ops.front().ip || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !dst.size || dst.size>64) break;
            if (!frame) frame=peer_frame(image,code,call,group_end);
            if (!frame || op.ip<frame->body || off+frame->bias<group_end ||
                off+frame->bias+dst.size/8>frame->bytes) break;
            interrupted=true;
            continue;
        }
        if (off<32) break;
        // A disjoint copy can split an integer setup. An extra slot
        // is a veto when the whole longer group is already present.
        // Do not grow an isolated spill into such a group.
        if (off>=group_end && pending && !trial.vectors && written && !older &&
            std::popcount(integer)<2 && (!(written&~expected_stack) || !(written&(written+1))) &&
            (ins.mnemonic==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,ops))) {
            split_integer=true;
            continue;
        }
        if (off>=stack_end) {
            // Spills beyond the entire tracked area do not occupy
            // a scalar register. Do not skip the first extra slot.
            if (!slots && trial.vectors && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                (dst.size==32 || dst.size==64) && !(off%8)) continue;
            if (pending && (!written || trial.vectors) && off>=group_end &&
                (ins.mnemonic==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,ops))) {
                interrupted=true;
                continue;
            }
            break;
        }
        if (off>=group_end) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,ops)) break;
            // An older setup will count only if all four registers match.
            if (pending && trial.vectors && written && std::popcount(integer|vectors)<2) {
                interrupted=true;
                continue;
            }
            // Older scratch registers cannot corroborate the group.
            // Keep scanning for a conflicting store in its next slot.
            if (written) {
                if (std::popcount(integer|vectors)<2) break;
                older=true;
            }
            continue;
        }
        if (off%8 || !frame_slot(dst,ins.address_width) || !dst.size ||
            (!flag && !fixed && ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,ops))) return;
        const auto ordinal=static_cast<unsigned>((off-32)/8);
        if (dst.size>64) {
            // An aligned start and whole slots are required even for
            // unaligned SIMD stores. Nonvolatile saves may look like
            // an argument group and cannot corroborate another caller.
            // A block copy can also initialize a local object beside
            // the arguments. Require independent callee evidence for
            // every position before counting it, even for a veto.
            if (dst.size%64 || ops[1].size!=dst.size || !xmm_store_copy(ins,ops)) return;
            if (off+dst.size/8>stack_end || !trial.stack[ordinal+dst.size/64-1]) {
                widths=false;
                continue;
            }
            const auto id=xmm_id(ops[1].reg.value);
            if (id<0 || (id>=6 && id<=15)) return;
            const auto mask=((1u<<(dst.size/64))-1u)<<ordinal;
            if ((mask&~written) && id<4) stack_xmm|=1u<<id;
            written|=mask;
            continue;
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
    }
    if (trial.vectors && (trial.peers || trial.typed_setup) && !trial.stack[0] && !written) {
        unsigned expected=0;
        for (unsigned i=0;i<trial.bits.size();++i) if (trial.bits[i]) expected|=1u<<i;
        if (widths && vectors==trial.vectors && (integer|vectors)==expected) out.scalar_repeated=true;
        // Another complete group which continues at the next
        // ordinal keeps an open candidate from closing too early.
        if (trial.peers && (vectors&expected)==trial.vectors && (integer&expected)==(expected^trial.vectors) &&
            ((integer|vectors)&(expected+1))) out.scalar_longer=true;
    }
    if (written&addressed) {
        // Retain independent lower slots as possible conflicts.
        written&=(1u<<std::countr_zero(addressed))-1;
        widths=false;
    }
    if (!written || (written&(written+1))) return;
    if (std::popcount(integer|vectors)<2) {
        // Verify only the slots read by the target. An adjacent extra
        // write in this group is a veto, even if it stores a constant.
        if (slots && written>=expected_stack && !integer && !vectors && !needs_integer && widths &&
            start==code.ops.front().ip && forwarded_group(image,code,call,trial,static_cast<unsigned>(slots))) {
            out.stack_seen|=std::bit_floor(written);
            if (written==expected_stack) out.stack_repeated|=std::bit_floor(written);
        }
        return;
    }
    // Even a longer interrupted group must be supported by all four
    // registers. Partial setups can contain unrelated adjacent spills.
    if (split_integer && integer!=15) return;
    const auto highest=std::bit_floor(written);
    out.stack_seen|=highest;
    if (!slots && !trial.vectors && !out.unpaired_stack)
        out.unpaired_stack=trial.bits[3] || (integer&8) || vectors || !first_slot_save(image,code,call,trial);
    // Only a compatible, full-width group can corroborate an
    // otherwise unobserved register. Keep longer groups as vetoes.
    // After unrelated work require independent definitions for all
    // four ordinals. For a mixed bank a short GPR setter in a gap
    // can be part of a split aggregate, not a separate pointer.
    if (interrupted && trial.vectors && !full_required) return;
    if (widths && (!interrupted || integer==(15u^trial.vectors)) &&
        vectors==trial.vectors && !((trial.required|needs_integer)&~integer)) {
        out.stack_repeated|=highest;
        if (!frame && !saw_setcc && written==expected_stack) out.plain_stack=true;
    }
}

void observe(const Image &image,const PeerBody &code,U32 pc,U32 target,PeerGroup &out,unsigned &guarded,
             bool ordinary,const WinCallTrial *trial) {
    auto it=std::lower_bound(code.ops.begin(),code.ops.end(),pc,
        [](const auto &op,U32 at){return op.ip<at;});
    if (it==code.ops.end() || it->ip!=pc || it->length!=5 || it->flow!=Flow::Call ||
        it->target!=target || code.transfer(pc)) return;
    // A separate cleanup funclet cannot bypass the local setup. Keep
    // register-only evidence to a complete mixed four-position group,
    // never an integer reset or a potentially open suffix.
    if (code.external_cleanups &&
        (!trial || (!trial->stack[0] && !(trial->vectors && trial->bits[3])))) return;
    if (trial) {
        if (trial->projected && trial->saved_site==pc) return;
        // A short competing assignment in the original target
        // interval always vetoes an empty trial. Only the caller CFG
        // can supply positive evidence, including a genuine reset.
        if (!*trial) {
            bool setup=false;
            prior_reset(image,code,it,pc,&setup);
            if (setup) out.counts|=2u;
            return;
        }
        if ((trial->holes || trial->projected) && trial->stack[0]) {
            // A longer group from any caller still vetoes this trial.
            // A positive sparse witness must be closed over all
            // branches and agree at the skipped offsets themselves.
            PeerEvidence local;
            stack_group(image,code,it,*trial,local);
            out.stack_seen|=local.stack_seen;
            const auto n=std::ranges::find(trial->stack,0)-trial->stack.begin();
            const auto expected=1u<<(n-1);
            if (!trial->holes && (local.stack_repeated&expected)) {
                out.stack_repeated|=expected;
                out.plain_stack|=local.plain_stack;
                return;
            }
            if (!code.dispatch && !code.external_cleanups && !(out.stack_seen>>n) &&
                confirm_stack_peer(image,code.ops,pc,*trial,out.stack_seen,out.projection)) {
                out.stack_seen|=expected;
                out.stack_repeated|=expected;
            }
            return;
        }
        stack_group(image,code,it,*trial,out);
        // Stack and scalar trials have their own cache and use no
        // integer reset counts.
        if (trial->stack[0] || trial->vectors) return;
    }
    unsigned written=0,wide=0,read=0;
    bool reset=false,conditional=false,dependent=false;
    auto start=pc,first_write=pc;
    auto group=it;
    // A scratch move or comparison may separate a call from the next
    // setup. Look past it for a reset, but don't extend a contiguous
    // group with older writes (e.g. mov rdx,[...]; mov r14,rdx).
    for (unsigned steps=0;it!=code.ops.begin() && steps<12;++steps) {
        const auto &op=*--it;
        if (op.ip+op.length!=start) break;
        if (op.flow==Flow::Call) {
            reset=!op.no_return && op.target!=start && !code.transfer(op.ip);
            break;
        }
        if (op.flow!=Flow::Next && op.flow!=Flow::Conditional) break;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(op.ip,true),ins,ops) || ins.length!=op.length ||
            ins.address_width!=64 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
        if (op.flow==Flow::Conditional) {
            // A flag-only branch can skip this call. Its fallthrough
            // still has the same register definitions. Reject LOOP,
            // XBEGIN and any edge into the setup (labels checked below).
            if (!written || !flags_only(ins)) break;
            conditional=true;
            start=op.ip;
            continue;
        }
        if (ins.operand_count_visible!=2) break;
        const auto &dst=ops[0],&src=ops[1];
        if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP) {
            start=op.ip;
            continue;
        }
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 ||
            gpr_number(dst.reg.value)<0 || enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP) break;
        const auto bit=slot(dst.reg.value);
        const bool clear=ins.mnemonic==ZYDIS_MNEMONIC_XOR && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            dst.reg.value==src.reg.value;
        if (!clear && ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
            ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX &&
            ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) break;
        if (!bit) {
            start=op.ip;
            continue;
        }
        if (written && first_write!=start) break;
        if ((read|written)&bit) return;
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) read|=slot(src.mem.base)|slot(src.mem.index);
        else if (!clear && src.type==ZYDIS_OPERAND_TYPE_REGISTER) read|=slot(src.reg.value);
        // MOV RCX,[RCX] supplies a new pointer but inherits its
        // address. Record the physical slots without crediting an
        // independent reset to this group.
        dependent|=(read&bit)!=0;
        written|=bit;
        if (dst.size==64) wide|=bit;
        first_write=start=op.ip;
        group=it;
    }
    if (!written || (written&(written+1))) return;
    for (auto pos=std::lower_bound(code.labels.begin(),code.labels.end(),start);
         pos!=code.labels.end() && *pos<=pc;++pos) {
        const auto label=*pos;
        if (first_write<label && label<=pc) return;
        if (start<=label && label<=first_write) reset=false;
    }
    const auto count=std::bit_width(written);
    out.counts|=1u<<count;
    if (wide&(1u<<(count-1))) out.wide|=1u<<count;
    if (dependent) return;
    if (reset) (conditional ? guarded : out.fresh)|=1u<<count;
    else if (ordinary && !(guarded&(1u<<count)) && prior_reset(image,code,group,pc)) guarded|=1u<<count;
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

PeerEvidence nearby(const Image &image,U32 target,PeerBodies &bodies,const WinCallTrial *trial,PeerWindow window={}) {
    PeerEvidence result;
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
    // A single function can have dozens of repeated calls. Decode
    // each owner once while retaining a separate limit on site checks.
    const auto expected=trial && trial->stack[0] ? 1u<<(std::find(trial->stack.begin(),
        trial->stack.end(),0)-trial->stack.begin()-1) : 0u;
    const unsigned registers=trial ? integer_group(*trial) : 0u;
    unsigned owners=12,remaining=48,candidates=256,projection_budget=4096;
    // Expensive owners do not displace the existing set of small peers.
    // Each is visited once in this scan. Cache hits cost the same
    // allowance so that the query order cannot change the evidence.
    unsigned extended=6,extra_sites=24,extra_bytes=PeerBodies::extended_bytes;
    unsigned guarded=0,prior=0,repeated=0,prior_stack=0;
    bool prior_scalar=false,prior_plain=false;
    PeerGroup group;
    U32 last=UINT32_MAX;
    PeerBodies::Body listing;
    ExceptionRootScan exceptions(image);
    while (p<limit && candidates && (remaining || extra_sites || (trial && (owners || extended)))) {
        p=static_cast<const std::uint8_t *>(std::memchr(p,0xe8,limit-p));
        if (!p) break;
        const U32 pc=start+static_cast<U32>(p-bytes.data());
        std::int32_t disp;
        std::memcpy(&disp,++p,sizeof(disp));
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
            prior|=group.counts;
            prior_stack|=group.stack_repeated;
            prior_scalar|=group.scalar_repeated;
            prior_plain|=group.plain_stack;
            group={};
            last=owner->begin;
            if (!ordinary) extra_bytes-=length;
            listing=bodies.get(image,*owner,exceptions);
        }
        if (sites) --sites;
        if (trial && !sites) {
            // No further sites in this runtime range can count. Do not
            // let repeated E8 bytes consume the remaining candidate budget.
            p=bytes.data()+std::min<std::size_t>(owner->end-start,bytes.size()-4);
        }
        if (listing) {
            if (listing->local_only && (!trial || !trial->projected || !*trial)) continue;
            // An additional remote window for an empty declaration
            // uses the complete projection for both matches and vetoes.
            if (!window.size || !trial || *trial)
                observe(image,*listing,pc,target,group,guarded,ordinary,trial);
            // The short reverse scan can stop at a join or at a
            // distant definition. A complete forward projection of
            // this owner can still establish one independent setup.
            // A projected empty group can also disprove a prior
            // match. Inspect later submissions even after two owners.
            if (trial && (*trial ? trial->projected : ordinary) && !expected && !listing->dispatch &&
                !listing->external_cleanups && !listing->transfer(pc) && !group.stack_seen &&
                (!*trial || (registers ? !((group.counts|repeated)&registers) :
                              !group.scalar_repeated && !result.scalar_repeated)) &&
                (group.projection || listing->ops.size()<=projection_budget)) {
                if (!group.projection) projection_budget-=static_cast<unsigned>(listing->ops.size());
                const auto proof=confirm_register_peer(image,listing->ops,pc,*trial,group.projection);
                if (proof==RegisterPeer::Group) {
                    if (!*trial) group.counts|=1u;
                    else if (registers) group.counts|=registers;
                    else group.scalar_repeated=true;
                } else if (proof==RegisterPeer::Pointer) result.pointer_owner=last;
                else if (proof==RegisterPeer::Competing) group.counts|=2u;
            }
            result.stack_seen|=group.stack_seen;
            result.unpaired_stack|=group.unpaired_stack;
            // This is part of the trial key for both windows. Charge
            // and inspect the excluded owner just like any other body.
            if (expected && last==trial->excluded_owner) {
                group.stack_repeated=0;
                group.plain_stack=false;
            }
            result.stack_repeated|=prior_stack&group.stack_repeated;
            result.plain_stack|=prior_plain && group.plain_stack;
            if ((group.stack_repeated&expected) || (group.counts&registers) ||
                (!expected && group.scalar_repeated))
                result.matching_owner=last;
            result.scalar_repeated|=prior_scalar && group.scalar_repeated;
            result.scalar_longer|=group.scalar_longer;
            repeated|=prior&group.counts;
            result.counts|=group.counts;
            result.fresh|=group.fresh;
            result.wide|=group.wide;
        }
    }
    // Repeated guarded sites in one caller can all share a private
    // calling convention. Require a matching group in another body.
    result.repeated=repeated;
    result.fresh|=guarded&repeated;
    return result;
}
} // namespace

struct Image::CallPeerCache {
    static constexpr unsigned bits=12;
    std::array<std::atomic<std::uint64_t>,1u<<bits> cells{};
    // The unqualified register summary cannot answer a width- and
    // class-specific stack query, even for the same target.
    struct Detail {U32 target=0; WinCallTrial trial; PeerEvidence result; PeerWindow window;};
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

static PeerEvidence cached_peers(const Image &image,U32 target,const WinCallTrial *trial) {
    if (!target || image.sysv_abi()) return {};
    auto &cache=peer_cache(image);
    const auto index=((target^(target>>12))*2654435761u)>>(32-Image::CallPeerCache::bits);
    auto &word=cache.cells[index];
    if (trial) {
        std::lock_guard lock(cache.mutex);
        const auto &saved=cache.details[index%cache.details.size()];
        if (saved.target==target && saved.trial==*trial) return saved.result;
    } else {
        const auto memo=word.load(std::memory_order_relaxed);
        if ((memo>>32)==target)
            return {{unsigned(memo&31),unsigned((memo>>5)&31),unsigned((memo>>10)&31),unsigned((memo>>15)&31)}};
    }
    auto result=nearby(image,target,cache.bodies,trial);
    if (trial) {
        std::lock_guard lock(cache.mutex);
        cache.details[index%cache.details.size()]={target,*trial,result};
        // The extra owners are specific to this trial. A regular query
        // must get its own evidence regardless of which query ran first.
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
    auto &cache=*image.call_peers;
    const auto key=target^(target>>12)^(window.start/peer_tile);
    const auto index=(key*2654435761u)>>(32-Image::CallPeerCache::remote_bits);
    auto &slot=cache.remote[index];
    const auto merge=[&](const CallPeers &next) {
        const bool distinct=next.matching_owner && result.matching_owner && next.matching_owner!=result.matching_owner;
        result.stack_seen|=next.stack_seen;
        result.unpaired_stack|=next.unpaired_stack;
        result.scalar_longer|=next.scalar_longer;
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
    };
    {
        std::lock_guard lock(cache.mutex);
        if (slot.window==window && slot.target==target && slot.trial==trial) return merge(slot.result);
    }
    const auto next=nearby(image,target,cache.bodies,&trial,window);
    {
        std::lock_guard lock(cache.mutex);
        slot={target,trial,next,window};
    }
    return merge(next);
}
} // namespace dfa::native
