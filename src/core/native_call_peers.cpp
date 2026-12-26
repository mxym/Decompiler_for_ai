#include "native_call_inputs.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"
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
bool closed(const FlowListing &code) {
    if (code.overlapping || !code.partial.empty() || code.resume || code.switch_limited ||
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
    bool dispatch=false,external_cleanups=false;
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
    struct Slot {
        U32 key;
        Body body;
        std::size_t bytes() const {
            if (!body) return 0;
            return sizeof(PeerBody)+sizeof(FlowInstruction)*body->ops.capacity()+
                   sizeof(U32)*(body->labels.capacity()+body->linked.capacity());
        }
    };
    // Interleaved targets revisit the same peer after many other owners.
    // Use the full entry key so a colliding small caller cannot evict a
    // costly control-flow walk. Bound both payload and negative entries.
    static constexpr std::size_t capacity=4096,budget=16u<<20;
    std::list<Slot> recent;
    std::unordered_map<U32,decltype(recent)::iterator> entries;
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
        if (code.ops.empty() || !closed(code)) return {};
        auto out=std::make_shared<PeerBody>();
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
        const auto key=owner.begin;
        {
            std::lock_guard lock(mutex);
            const auto hit=entries.find(key);
            if (hit!=entries.end()) {
                recent.splice(recent.begin(),recent,hit->second);
                return hit->second->body;
            }
        }
        Slot fresh{key,decode(image,owner,exceptions)};
        const auto cost=fresh.bytes();
        if (cost>budget) return fresh.body;
        std::lock_guard lock(mutex);
        const auto [hit,added]=entries.try_emplace(key);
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
bool prior_reset(const Image &image,const PeerBody &code,Position start,U32 call) {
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

// Count independently prepared stack ranges. Only the nearest writes to
// one RSP epoch count. A store seen on another path, behind a call, or
// through a possibly aliasing address cannot fill a gap in this group.
void stack_group(const Image &image,const PeerBody &code,Position it,const WinCallTrial &trial,CallPeers &out) {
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
        if (dst.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.base!=ZYDIS_REGISTER_RSP ||
            dst.mem.index!=ZYDIS_REGISTER_NONE || ins.operand_count_visible!=2) break;
        const auto off=dst.mem.disp.value;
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
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,ops))) return;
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
            else if (trial.stack[ordinal] && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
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
    if (!written || (written&(written+1)) || std::popcount(integer|vectors)<2) return;
    // Even a longer interrupted group must be supported by all four
    // registers. Partial setups can contain unrelated adjacent spills.
    if (split_integer && integer!=15) return;
    const auto highest=std::bit_floor(written);
    out.stack_seen|=highest;
    // Only a compatible, full-width group can corroborate an
    // otherwise unobserved register. Keep longer groups as vetoes.
    // After unrelated work require independent definitions for all
    // four ordinals. For a mixed bank a short GPR setter in a gap
    // can be part of a split aggregate, not a separate pointer.
    if (interrupted && trial.vectors && !full_required) return;
    if (widths && (!interrupted || integer==(15u^trial.vectors)) &&
        vectors==trial.vectors && !((trial.required|needs_integer)&~integer))
        out.stack_repeated|=highest;
}

void observe(const Image &image,const PeerBody &code,U32 pc,U32 target,CallPeers &out,unsigned &guarded,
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
    if (trial.stack[0] || trial.vectors || !trial.bits[0]) return 0;
    return 1u<<(std::find(trial.bits.begin(),trial.bits.end(),0)-trial.bits.begin());
}
CallPeers nearby(const Image &image,U32 target,PeerBodies &bodies,const WinCallTrial *trial,U32 tile=0) {
    CallPeers result;
    const auto anchor=tile ? tile : target;
    const auto *section=image.readonly_section(anchor,1,true);
    if (!section || !(section->characteristics&0x20000000u)) return {};
    const U32 before=tile ? peer_tile/2 : peer_radius,after=tile ? 3*peer_tile/2 : peer_radius;
    const auto start=std::max(section->rva,anchor-std::min(before,anchor));
    auto bytes=image.at(start,true);
    const auto wanted=anchor-start+after;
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
    unsigned owners=12,remaining=48,candidates=256;
    // Expensive owners do not displace the existing set of small peers.
    // Each is visited once in this scan. Cache hits cost the same
    // allowance so that the query order cannot change the evidence.
    unsigned extended=6,extra_sites=24,extra_bytes=24*1024;
    unsigned guarded=0,prior=0,repeated=0,prior_stack=0;
    bool prior_scalar=false;
    CallPeers group;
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
            observe(image,*listing,pc,target,group,guarded,ordinary,trial);
            result.stack_seen|=group.stack_seen;
            result.stack_repeated|=prior_stack&group.stack_repeated;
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
    struct Detail {U32 target=0; WinCallTrial trial; CallPeers result; U32 tile=0;};
    std::array<Detail,512> details{};
    static constexpr unsigned remote_bits=8;
    std::array<Detail,1u<<remote_bits> remote{};
    std::mutex mutex;
    PeerBodies bodies;
};

CallPeers win64_call_peers(const Image &image,U32 target,const WinCallTrial *trial) {
    if (!target || image.sysv_abi()) return {};
    std::call_once(image.peers_once,[&]{image.call_peers=std::make_shared<Image::CallPeerCache>();});
    auto &cache=*image.call_peers;
    const auto index=((target^(target>>12))*2654435761u)>>(32-Image::CallPeerCache::bits);
    auto &word=cache.cells[index];
    if (trial) {
        std::lock_guard lock(cache.mutex);
        const auto &saved=cache.details[index%cache.details.size()];
        if (saved.target==target && saved.trial==*trial) return saved.result;
    } else {
        const auto memo=word.load(std::memory_order_relaxed);
        if ((memo>>32)==target)
            return {unsigned(memo&31),unsigned((memo>>5)&31),unsigned((memo>>10)&31),unsigned((memo>>15)&31)};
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

// A distant caller can be in a different code section or near a cluster
// of related functions. Bound the extra read to its 64 KiB tile plus
// a half tile on each side. Always retain conflicting groups already
// found near the target. A runtime entry can count only once.
CallPeers win64_trial_peers(const Image &image,U32 target,const WinCallTrial &trial,U32 entry) {
    auto result=win64_call_peers(image,target,&trial);
    if (!target || !entry || image.sysv_abi()) return result;
    const unsigned count=static_cast<unsigned>(std::find(trial.stack.begin(),trial.stack.end(),0)-trial.stack.begin());
    const auto registers=integer_group(trial);
    if (count) {
        if (result.supports_stack(count) || (result.stack_seen>>count)) return result;
    } else if (registers) {
        // A longer or incompatible preparation in the original interval
        // is already a veto. Do not search past it for a better fit.
        if ((result.repeated&registers) || result.stack_seen || std::bit_floor(result.counts)>registers ||
            (result.fresh&~registers)) return result;
    } else if (!trial.vectors || result.scalar_repeated || result.scalar_longer || result.stack_seen) return result;
    // Most calls and their immediate neighbors were covered by the
    // target query already. Avoid even the section lookup there.
    const auto distance=std::max(target,entry)-std::min(target,entry);
    if (distance<=peer_radius-peer_tile*3/2 &&
        image.contiguous_code(std::min(target,entry),distance+1)) return result;
    const auto *section=image.readonly_section(entry,1,true);
    if (!section || entry<section->rva) return result;
    const U32 tile=entry-(entry-section->rva)%peer_tile;
    if (!tile) return result;
    const auto start=std::max(section->rva,tile-std::min(tile,peer_tile/2));
    if (start>=target-std::min(target,peer_radius) &&
        std::uint64_t(tile)+peer_tile*3/2<=std::uint64_t(target)+peer_radius &&
        image.contiguous_code(std::min(target,entry),std::size_t(distance)+1)) return result;
    auto &cache=*image.call_peers;
    const auto key=target^(target>>12)^(tile/peer_tile);
    const auto index=(key*2654435761u)>>(32-Image::CallPeerCache::remote_bits);
    auto &slot=cache.remote[index];
    const auto merge=[&](const CallPeers &next) {
        const bool distinct=next.matching_owner && result.matching_owner && next.matching_owner!=result.matching_owner;
        result.stack_seen|=next.stack_seen;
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
        return result;
    };
    {
        std::lock_guard lock(cache.mutex);
        if (slot.tile==tile && slot.target==target && slot.trial==trial) return merge(slot.result);
    }
    const auto next=nearby(image,target,cache.bodies,&trial,tile);
    {
        std::lock_guard lock(cache.mutex);
        slot={target,trial,next,tile};
    }
    return merge(next);
}
} // namespace dfa::native
