#include "native_call_inputs.hpp"
#include "native_exception.hpp"
#include "native_function.hpp"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cstring>
#include <mutex>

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
// A slot may also remember that the graph could not be closed. Both
// decisions are independent of the target and of the query order.
struct PeerBody {
    std::vector<FlowInstruction> ops;
    std::vector<U32> labels,linked;
    bool dispatch=false;
    bool transfer(U32 pc) const {
        return std::binary_search(linked.begin(),linked.end(),pc);
    }
};

struct PeerBodies {
    static constexpr unsigned bits=7;
    using Body=std::shared_ptr<const PeerBody>;
    struct Slot {U32 key=0; Body body;};
    std::array<Slot,1u<<bits> entries{};
    std::mutex mutex;

    static Body decode(const Image &image,const Image::RuntimePiece &owner,ExceptionRootScan &exceptions) {
        ExceptionPaths paths;
        if (owner.handler_flags) {
            if (!owner.win64_unwind) return {};
            paths=exceptions.get(owner,false);
            if (!paths.gnu_roots || !paths.cleanup_only || paths.paths.size()>64) return {};
        }
        auto code=peer_listing(image,{owner.begin,owner.end},paths.paths.empty() ? nullptr : &paths);
        if (code.ops.empty() || !closed(code)) return {};
        auto out=std::make_shared<PeerBody>();
        out->dispatch=!code.switches.empty();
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
        auto &slot=entries[((key^(key>>12))*2654435761u)>>(32-bits)];
        {
            std::lock_guard lock(mutex);
            if (slot.key==key && key) return slot.body;
        }
        auto body=decode(image,owner,exceptions);
        Slot fresh{key,body};
        {
            std::lock_guard lock(mutex);
            std::swap(fresh,slot);
        }
        return body;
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

void observe(const Image &image,const PeerBody &code,U32 pc,U32 target,CallPeers &out,unsigned &guarded,
             bool ordinary) {
    auto it=std::lower_bound(code.ops.begin(),code.ops.end(),pc,
        [](const auto &op,U32 at){return op.ip<at;});
    if (it==code.ops.end() || it->ip!=pc || it->length!=5 || it->flow!=Flow::Call ||
        it->target!=target || code.transfer(pc)) return;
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
CallPeers nearby(const Image &image,U32 target,PeerBodies &bodies) {
    CallPeers result;
    const auto *section=image.readonly_section(target,1,true);
    if (!section || !(section->characteristics&0x20000000u)) return {};
    constexpr U32 radius=256*1024;
    const auto start=std::max(section->rva,target-std::min(radius,target));
    auto bytes=image.at(start,true);
    bytes=bytes.first(std::min<std::size_t>(bytes.size(),target-start+radius));
    if (bytes.size()<5 || !image.contiguous_code(start,bytes.size())) return {};
    const auto *p=bytes.data(),*limit=p+bytes.size()-4;
    // A single function can have dozens of repeated calls. Decode
    // each owner once while retaining a separate limit on site checks.
    unsigned owners=12,remaining=48,candidates=256;
    // Expensive owners do not displace the existing set of small peers.
    // Each is visited once in this scan. Cache hits cost the same
    // allowance so that the query order cannot change the evidence.
    unsigned extended=6,extra_sites=24,extra_bytes=24*1024;
    unsigned guarded=0,prior=0,repeated=0;
    CallPeers group;
    U32 last=UINT32_MAX;
    PeerBodies::Body listing;
    ExceptionRootScan exceptions(image);
    while (p<limit && candidates && (remaining || extra_sites)) {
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
        if (!sites || (!ordinary && owner->begin!=last && length>extra_bytes)) continue;
        if (owner->begin!=last) {
            auto &allowance=ordinary ? owners : extended;
            if (!allowance) {sites=0;continue;}
            if (!image.readonly_section(owner->begin,length,true)) continue;
            --allowance;
            prior|=group.counts;
            group={};
            last=owner->begin;
            if (!ordinary) extra_bytes-=length;
            listing=bodies.get(image,*owner,exceptions);
        }
        --sites;
        if (listing) {
            observe(image,*listing,pc,target,group,guarded,ordinary);
            repeated|=prior&group.counts;
            result.counts|=group.counts;
            result.fresh|=group.fresh;
            result.wide|=group.wide;
        }
    }
    // Repeated guarded sites in one caller can all share a private
    // calling convention. Require a matching group in another body.
    result.fresh|=guarded&repeated;
    return result;
}
} // namespace

struct Image::CallPeerCache {
    static constexpr unsigned bits=12;
    std::array<std::atomic<std::uint64_t>,1u<<bits> cells{};
    PeerBodies bodies;
};

CallPeers win64_call_peers(const Image &image,U32 target) {
    if (!target || image.sysv_abi()) return {};
    std::call_once(image.peers_once,[&]{image.call_peers=std::make_shared<Image::CallPeerCache>();});
    auto &word=image.call_peers->cells[((target^(target>>12))*2654435761u)>>(32-Image::CallPeerCache::bits)];
    const auto memo=word.load(std::memory_order_relaxed);
    if ((memo>>32)==target)
        return {unsigned(memo&31),unsigned((memo>>5)&31),unsigned((memo>>10)&31)};
    const auto result=nearby(image,target,image.call_peers->bodies);
    word.store((std::uint64_t(target)<<32)|result.counts|(result.fresh<<5)|(result.wide<<10),
               std::memory_order_relaxed);
    return result;
}
} // namespace dfa::native
