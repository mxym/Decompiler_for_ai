#include "native_call_inputs.hpp"
#include "native_function.hpp"

#include <algorithm>
#include <atomic>
#include <bit>
#include <cstring>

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

void observe(const Image &image,const FlowListing &code,U32 pc,U32 target,CallPeers &out,unsigned &guarded) {
    if (code.overlapping || !code.partial.empty() || code.resume || !code.switches.empty() ||
        !code.jumps.empty() || !code.call_entries.empty()) return;
    auto it=std::lower_bound(code.ops.begin(),code.ops.end(),pc,
        [](const auto &op,U32 at){return op.ip<at;});
    if (it==code.ops.end() || it->ip!=pc || it->length!=5 || it->flow!=Flow::Call ||
        it->target!=target || code.transfers.contains(pc)) return;
    unsigned written=0,wide=0,read=0;
    bool reset=false,conditional=false;
    auto start=pc,first_write=pc;
    // A scratch move or comparison may separate a call from the next
    // setup. Look past it for a reset, but don't extend a contiguous
    // group with older writes (e.g. mov rdx,[...]; mov r14,rdx).
    for (unsigned steps=0;it!=code.ops.begin() && steps<12;++steps) {
        const auto &op=*--it;
        if (op.ip+op.length!=start) break;
        if (op.flow==Flow::Call) {
            reset=!op.no_return && op.target!=start && !code.transfers.contains(op.ip);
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
            if (!written || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
                  (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) break;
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
        written|=bit;
        if (dst.size==64) wide|=bit;
        first_write=start=op.ip;
    }
    if (!written || (written&(written+1))) return;
    for (const auto label:code.labels) {
        if (first_write<label && label<=pc) return;
        if (start<=label && label<=first_write) reset=false;
    }
    const auto count=std::bit_width(written);
    out.counts|=1u<<count;
    if (reset) (conditional ? guarded : out.fresh)|=1u<<count;
    if (wide&(1u<<(count-1))) out.wide|=1u<<count;
}

// Sample a bounded neighborhood only for ambiguous outer calls. Raw E8
// matches select small runtime functions for the existing flow decoder.
// Neither a byte match nor a previous interactive query is evidence.
CallPeers nearby(const Image &image,U32 target) {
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
    unsigned owners=12,remaining=48;
    unsigned guarded=0,prior=0,repeated=0;
    CallPeers group;
    U32 last=0;
    const FlowListing *listing=nullptr;
    std::optional<FlowSession> flow;
    while (p<limit && remaining) {
        p=static_cast<const std::uint8_t *>(std::memchr(p,0xe8,limit-p));
        if (!p) break;
        const U32 pc=start+static_cast<U32>(p-bytes.data());
        std::int32_t disp;
        std::memcpy(&disp,++p,sizeof(disp));
        if (std::int64_t(pc)+5+disp!=target || !disp) continue;
        const auto owner=image.runtime_piece(pc);
        if (!owner || owner->entry==target || owner->entry!=owner->begin || owner->entry_end!=owner->end ||
            owner->handler_flags || owner->end-owner->begin>4096 || owner->end-pc<5 ||
            !image.readonly_section(owner->begin,owner->end-owner->begin,true)) continue;
        --remaining;
        if (owner->begin!=last || !flow) {
            if (!owners) break;
            --owners;
            prior|=group.counts;
            group={};
            if (!flow) flow.emplace(image,GpuMode::Off);
            last=owner->begin;
            listing=flow->body_listing({owner->begin,owner->end},true);
        }
        if (listing) {
            observe(image,*listing,pc,target,group,guarded);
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
};

CallPeers win64_call_peers(const Image &image,U32 target) {
    if (!target || image.sysv_abi()) return {};
    std::call_once(image.peers_once,[&]{image.call_peers=std::make_shared<Image::CallPeerCache>();});
    auto &word=image.call_peers->cells[((target^(target>>12))*2654435761u)>>(32-Image::CallPeerCache::bits)];
    const auto memo=word.load(std::memory_order_relaxed);
    if ((memo>>32)==target)
        return {unsigned(memo&31),unsigned((memo>>5)&31),unsigned((memo>>10)&31)};
    const auto result=nearby(image,target);
    word.store((std::uint64_t(target)<<32)|result.counts|(result.fresh<<5)|(result.wide<<10),
               std::memory_order_relaxed);
    return result;
}
} // namespace dfa::native
