#include "native_decode.hpp"
#include "native_elf.hpp"
#include "native_exception.hpp"
#include "native_image.hpp"
#include "native_function.hpp"
#include "native_noreturn.hpp"
#include "native_pe_runtime.hpp"
#include "native_pdata.hpp"
#include "native_xmm.hpp"
#include <array>
#include <bit>
#include <cstring>
#include <set>
#include <vector>

namespace dfa::native {
namespace {
template<class T> T integer(const std::uint8_t *p) {
    T value;
    std::memcpy(&value,p,sizeof(value));
    return value;
}

bool identifier_character(unsigned char c) {
    return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') ||
           c=='.' || c=='_' || c=='-' || c=='+' || c=='@' || c=='?' || c=='$';
}

std::string_view identifier(std::span<const std::uint8_t> bytes,std::size_t limit=256) {
    const auto bounded = bytes.first(std::min(bytes.size(),limit+1));
    for (std::size_t i=0; i<bounded.size(); ++i) {
        const auto c=bounded[i];
        if (!c) return {reinterpret_cast<const char *>(bytes.data()),i};
        if (!identifier_character(c)) break;
    }
    return {};
}

// Require a terminated descriptor table and terminated, file-backed thunk
// arrays. Ambiguous overlapping slots retain their original memory operand.
std::vector<Image::ImportRange> read_import_ranges(const Image &image, PeDirectoryInfo dir, bool delayed) {
    if (!dir.present) return {};
    const unsigned stride = delayed ? 32 : 20;
    auto descriptors=image.at(dir.rva);
    descriptors=descriptors.first(std::min<std::size_t>(dir.size,descriptors.size()));
    std::vector<Image::ImportRange> ranges;
    std::size_t budget=262144;
    while (descriptors.size()>=stride && ranges.size()<4096) {
        const auto *row=descriptors.data();
        if (std::all_of(row,row+stride,[](auto v){return v==0;})) return ranges;
        if (delayed && integer<std::uint32_t>(row)!=1) return {};
        const auto name=integer<std::uint32_t>(row+(delayed ? 4 : 12));
        const auto iat=integer<std::uint32_t>(row+(delayed ? 12 : 16));
        auto lookup=integer<std::uint32_t>(row+(delayed ? 16 : 0));
        if (!lookup && !delayed) lookup=iat;
        if (!lookup) return {};
        // Keep all structurally valid slots in the overlap check, including
        // modules whose names cannot be represented as a query token.
        if (!iat || !name || image.at(name).empty()) return {};
        const auto thunks=image.at(lookup), slots=image.at(iat);
        const auto limit=std::min({budget, thunks.size()/8, slots.size()/8});
        std::uint32_t n=0;
        while (n<limit && integer<std::uint64_t>(thunks.data()+8*n)) ++n;
        if (n==limit) return {};
        ranges.push_back({iat,lookup,name,n,delayed});
        budget-=n+1;
        descriptors=descriptors.subspan(stride);
    }
    return {};
}
std::vector<Image::ImportRange> import_ranges(const Image &image) {
    auto ranges = read_import_ranges(image,image.import_directory,false);
    auto delay = read_import_ranges(image,image.xref_dirs.delay_imports,true);
    ranges.insert(ranges.end(),delay.begin(),delay.end());
    std::sort(ranges.begin(),ranges.end(),[](auto a,auto b){return a.first<b.first;});
    for (std::size_t i=1;i<ranges.size();++i)
        if (std::uint64_t(ranges[i-1].first)+8ull*ranges[i-1].count>ranges[i].first) return {};
    return ranges;
}
std::size_t next_runtime(const RuntimeTable &table,std::uint32_t rva,
                         std::pair<std::uint32_t,std::uint32_t> *window=nullptr) {
    std::size_t lo=0, hi=table.size()/12;
    while (lo < hi) {
        const auto mid = lo + (hi-lo)/2;
        const auto begin=integer<std::uint32_t>(table.row(mid));
        if (begin<=rva) {
            lo=mid+1;
            if (window) window->first=std::max(window->first,begin);
        } else {
            hi=mid;
            if (window) window->second=std::min(window->second,begin);
        }
    }
    return lo;
}

struct RuntimeRow {
    std::uint32_t begin, end, unwind;
    bool operator==(const RuntimeRow &) const = default;
};
static_assert(sizeof(RuntimeRow) == 12);

struct UnwindInfo {
    bool valid = false;
    std::optional<RuntimeRow> parent;
    std::uint32_t handler = 0;
    std::uint32_t data = 0;
    unsigned flags = 0;
};
UnwindInfo unwind_info(const Image &image, const RuntimeRow &row) {
    if (!row.unwind || (row.unwind & 3)) return {};
    const auto bytes = image.at(row.unwind);
    if (bytes.size() < 4 || (bytes[0] & 7) != 1) return {};
    const auto flags = bytes[0] >> 3;
    const unsigned tail = 4 + 2 * ((unsigned(bytes[2]) + 1) & ~1u);
    if (flags <= 3) {
        if (bytes.size() < tail + (flags ? 4 : 0)) return {};
        return {true, {}, flags ? integer<std::uint32_t>(bytes.data()+tail) : 0,flags ? row.unwind+tail+4 : 0,static_cast<unsigned>(flags)};
    }
    if (flags != 4 || bytes.size() < tail + sizeof(RuntimeRow)) return {};
    return {true, integer<RuntimeRow>(bytes.data() + tail)};
}

struct FixedLayout {
    RuntimeRow row;
    unsigned prologue,alloc_end,bytes,first_save;
};
enum class FrameCheck { Ordinary, Standalone, Cleanup, Cold, Primary, Probe, Outgoing };

std::optional<unsigned> save_position(const std::uint8_t *entry,unsigned op,unsigned &i,unsigned count) {
    const bool wide=op==5 || op==9;
    i+=wide ? 2 : 1;
    if (i>count) return {};
    return wide ? integer<std::uint32_t>(entry+2) : integer<std::uint16_t>(entry+2)*(op>=8 ? 16u : 8u);
}
// Read the allocation operand after UWOP_ALLOC_SMALL or UWOP_ALLOC_LARGE.
// i is already past the operation itself.
unsigned unwind_allocation(const std::uint8_t *entry,unsigned op,unsigned arg,unsigned &i,unsigned count) {
    if (op==2) return 8*(arg+1);
    if (op!=1 || arg>1 || i+1+arg>count) return 0;
    i+=1+arg;
    return arg ? integer<std::uint32_t>(entry+2) : 8u*integer<std::uint16_t>(entry+2);
}

// Only an inexpensive candidate key. The decoded PUSH order, XMM
// locations, allocation instruction and both records still have to
// agree byte for byte before any code path is followed.
struct FrameKey {
    unsigned depth=0,gpr=0,xmm=0;
    bool operator==(const FrameKey &) const =default;
};
std::optional<FrameKey> frame_key(std::span<const std::uint8_t> info) {
    const auto count=info[2];
    if (count>3*19 || info.size()<4u+2u*count) return {};
    FrameKey key;
    bool allocated=false;
    for (unsigned i=0;i<count;) {
        const auto *item=info.data()+4+2*i++;
        const unsigned op=item[1]&15,arg=item[1]>>4;
        if (!op) {
            key.depth+=8;
            key.gpr|=1u<<arg;
        } else if (op==4 || op==5 || op==8 || op==9) {
            i+=1+(op&1);
            if (i>count) return {};
            (op>=8 ? key.xmm : key.gpr)|=1u<<arg;
        } else {
            const auto n=unwind_allocation(item,op,arg,i,count);
            if (!n || allocated || n>UINT32_MAX-8u*count) return {};
            allocated=true;
            key.depth+=n;
        }
    }
    if (!allocated || (key.depth&15)!=8) return {};
    return key;
}

unsigned immediate_frame_bytes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    if ((ins.mnemonic!=ZYDIS_MNEMONIC_SUB && ins.mnemonic!=ZYDIS_MNEMONIC_ADD) ||
        v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].reg.value!=ZYDIS_REGISTER_RSP ||
        v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    const auto n=ins.mnemonic==ZYDIS_MNEMONIC_SUB ? v[1].imm.value.u : 0-v[1].imm.value.u;
    return n<=INT32_MAX ? static_cast<unsigned>(n) : 0;
}

// Keep PUSH identity and instruction boundaries even when the caller
// only asks for fixed stack space. Matching the allocated byte count
// alone would let damaged unwind data certify outgoing arguments.
struct PushOffsets {
    std::array<std::uint8_t,16> end{};
    unsigned remaining=0;
    struct Save {unsigned offset,bytes;};
    std::vector<Save> saves;
};

std::optional<FixedLayout> fixed_layout(const Image &image,std::uint32_t site,std::span<const Image::FrameOp> proof,
                                        FrameCheck check=FrameCheck::Ordinary,PushOffsets *pushes=nullptr) {
    const bool standalone=check==FrameCheck::Standalone;
    const bool outgoing=check==FrameCheck::Outgoing;
    const bool cold=check==FrameCheck::Cold;
    using Op=Image::FrameOp;
    const bool pushes_only=check==FrameCheck::Primary &&
        std::ranges::all_of(proof,[](const auto &op) {return op.kind==Op::Push;});
    const RuntimeTable table(image);
    const auto next=next_runtime(table,site);
    if (!next) return {};
    auto row_at=[&](std::size_t i) {return integer<RuntimeRow>(table.row(i));};
    const auto row=row_at(next-1);
    if (row.begin>site || site>=row.end || row.end>image.pe.image_size || !row.unwind || (row.unwind&3) ||
        (next>=2 && row_at(next-2).end>row.begin) || (next<table.size()/12 && row_at(next).begin<row.end)) return {};
    const auto info=image.at(row.unwind);
    // Dynamic, chained and machine frames require a different coordinate system.
    const bool empty=pushes_only && proof.empty();
    // An explicit MOV/LEA establishes the frame register. The bias
    // and any subsequent XMM spills must also agree with the record.
    if (info.size()<4) return {};
    const auto frame=std::ranges::find(proof,Op::SetFrame,&Op::kind);
    const bool rbp=frame!=proof.end();
    const auto bias=rbp ? frame->value : 0u;
    if (rbp && ((!outgoing && check!=FrameCheck::Ordinary && check!=FrameCheck::Cleanup) ||
                bias>240 || (bias&15) || (bias && !outgoing && info[1]!=proof.back().end))) return {};
    if ((info[0]&7)!=1 || (info[0]>>3)>3 || info[3]!=(rbp ? 5+bias : 0) ||
        (!info[1])!=(cold || empty) ||
        (empty && (site!=row.begin || info[0]!=1 || info[2])) ||
        !unwind_info(image,row).valid) return {};
    if (proof.empty()) {
        if (cold || (check!=FrameCheck::Probe && site-row.begin<info[1]) || (standalone && info[0]!=1)) return {};
    } else {
        if (row.begin!=site || info[1]>row.end-row.begin || proof.size()>19u+rbp) return {};
        const bool handler=(info[0]>>3)!=0;
        if (!outgoing && handler!=(check==FrameCheck::Cleanup || cold)) return {};
    }
    // A Win64 prologue saves at most eight integer and ten vector registers
    // and makes one allocation. For outgoing space we match only changes
    // of the stack base and cap the available area at the first save.
    // All other proofs still match each decoded operation exactly once.
    unsigned used=0,sub=0;
    for (const auto &op:proof) if (op.kind==Op::Allocate) sub=op.end;
    const auto match=[&](Op::Kind kind,unsigned end,unsigned reg,unsigned value) {
        if (proof.empty()) return true;
        for (unsigned i=0;i<proof.size();++i) {
            const auto &p=proof[i];
            if ((used&(1u<<i)) || kind!=p.kind || reg!=p.reg || value!=p.value) continue;
            // MSVC records saves to incoming home slots before the pushes
            // at the offset where SUB establishes the final stack pointer.
            if (p.end!=end && !(kind==Op::Save && end==sub && p.end<sub)) continue;
            used|=1u<<i;
            return true;
        }
        return false;
    };
    unsigned alloc_end=0,bytes=0,previous=info[1]+1,first_save=UINT32_MAX;
    bool previous_save=false;
    for (unsigned i=0;i<info[2];) {
        const auto *entry=info.data()+4+2*i++;
        const unsigned end=entry[0], op=entry[1]&15, arg=entry[1]>>4;
        // Save records can share the end of SUB in an MSVC prologue.
        // Exception exits and allocation probes only need the size,
        // never stack coordinates derived from a coalesced record.
        const bool save=op==4 || op==5 || op==8 || op==9;
        const bool coalesced=(standalone || check==FrameCheck::Probe) && previous_save && (save || op==1 || op==2);
        if ((!end)!=cold || end>previous || (end==previous && proof.empty() && !coalesced)) return {};
        previous=end;
        previous_save=save;
        if (op==3) { // SET_FPREG
            if (!rbp || arg || !match(Op::SetFrame,end,5,bias)) return {};
            continue;
        }
        if (op==0) { // PUSH_NONVOL
            if (!match(Op::Push,end,arg,0)) return {};
            if (pushes) {
                if (!end || pushes->end[arg]) return {};
                pushes->end[arg]=static_cast<std::uint8_t>(end);
                ++pushes->remaining;
            }
            continue;
        }
        if (save) { // SAVE_NONVOL or SAVE_XMM128
            const auto slot=save_position(entry,op,i,info[2]);
            if (!slot) return {};
            first_save=std::min(first_save,*slot);
            if (pushes) pushes->saves.push_back({*slot,op>=8 ? 16u : 8u});
            if (!outgoing && !match(op>=8 ? Op::SaveXmm : Op::Save,end,arg,*slot)) return {};
            continue;
        }
        if (bytes) return {};
        bytes=unwind_allocation(entry,op,arg,i,info[2]);
        if (!bytes || (bytes&7) || !match(Op::Allocate,end,0,bytes)) return {};
        alloc_end=end;
    }
    // A frame pointer established after the pushes may anchor
    // per-call allocations with no fixed outgoing space at all.
    const bool anchored=outgoing && rbp && !bias && frame==proof.end()-1;
    if ((!bytes && !pushes_only && !anchored) || used!=(1u<<proof.size())-1) return {};
    return FixedLayout{row,info[1],alloc_end,bytes,first_save};
}
} // namespace

// For a caller with a complete local setup we only need the fixed
// space below the first nonvolatile save. A contiguous chained record
// may describe delayed saves, but must never change RSP or its owner.
static bool chained_saves(const Image &image,const FixedLayout &head,std::uint32_t end,
                          unsigned &space) {
    if (head.row.end==end) return true;
    if (head.row.end>end) return false;
    const RuntimeTable table(image);
    auto index=next_runtime(table,head.row.begin);
    std::array<RuntimeRow,32> ancestors;
    ancestors[0]=head.row;
    const auto frame=image.at(head.row.unwind)[3];
    unsigned n=1;
    while (ancestors[n-1].end<end) {
        if (n==ancestors.size() || index>=table.size()/12) return false;
        const auto row=integer<RuntimeRow>(table.row(index++));
        if (row.begin!=ancestors[n-1].end || row.begin>=row.end || row.end>end) return false;
        const auto parent=unwind_info(image,row).parent;
        if (!parent || std::find(ancestors.begin(),ancestors.begin()+n,*parent)==ancestors.begin()+n) return false;
        const auto info=image.at(row.unwind);
        if (info[3]!=frame || info[1]>row.end-row.begin) return false;
        unsigned previous=info[1];
        for (unsigned i=0;i<info[2];) {
            const auto *record=info.data()+4+2*i++;
            const unsigned op=record[1]&15;
            if (record[0]>previous || (op!=4 && op!=5 && op!=8 && op!=9)) return false;
            previous=record[0];
            const auto slot=save_position(record,op,i,info[2]);
            if (!slot) return false;
            space=std::min(space,*slot);
        }
        ancestors[n++]=row;
    }
    return index>=table.size()/12 || integer<RuntimeRow>(table.row(index)).begin>=end;
}

// Separate from the local-variable and epilogue proofs. A register saved
// in an incoming home slot, or a nonzero frame bias, need not change the
// outgoing RSP. Check the physical changes once for all calls in this body.
static Image::StackAllocation outgoing_space(const Image &image,std::uint32_t begin,
                                            std::uint32_t end,const FunctionCode *code) {
    if (begin>=end || image.sysv_abi() || !image.contiguous_code(begin,end-begin)) return {};
    using Op=Image::FrameOp;
    std::array<Op,10> proof; // eight nonvolatile pushes, allocation, frame register
    unsigned count=0,saved=0,size=0,requested=0;
    bool established=false,probed=false;
    std::uint32_t probe_call=0;
    FunctionOp raw;
    auto at=code ? code->ops.begin() : decltype(code->ops.begin()){};
    auto next=begin;
    while (next<end) {
        const auto ip=next;
        const FunctionOp *decoded=&raw;
        if (code) {
            if (at==code->ops.end()) break;
            if (at->first!=ip) return {};
            decoded=&at->second;
            ++at;
        } else if (!intel_decoder().read(image.at(ip,true),raw.ins,raw.ops)) return {};
        const auto &op=*decoded;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (ip>=end || ins.length>end-ip || op.remote_label || op.indirect_entry ||
            (ip!=begin && (op.non_branch_entry || (!size && op.incoming)))) return {};
        const auto off=ip-begin+ins.length;
        next=ip+ins.length;
        if (!size) {
            if (off>255 || count>=proof.size() ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
            if (m==ZYDIS_MNEMONIC_PUSH && !probed && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.size==64 && win64_nonvolatile_gpr(dst.reg.value)) {
                const unsigned reg=gpr_number(dst.reg.value);
                if (saved&(1u<<reg)) return {};
                saved|=1u<<reg;
                proof[count++]={Op::Push,off,reg,0};
            } else if (m==ZYDIS_MNEMONIC_MOV && !probed && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       dst.reg.value==ZYDIS_REGISTER_RBP && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       src.reg.value==ZYDIS_REGISTER_RSP && (saved&(1u<<5)) && !established) {
                proof[count++]={Op::SetFrame,off,5,0};
                established=true;
            } else if (!probed && !requested && m==ZYDIS_MNEMONIC_MOV &&
                       dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       (dst.reg.value==ZYDIS_REGISTER_EAX || dst.reg.value==ZYDIS_REGISTER_RAX) &&
                       src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u>=4096 && src.imm.value.u<=INT32_MAX) {
                requested=static_cast<unsigned>(src.imm.value.u);
            } else if (requested && !probed && m==ZYDIS_MNEMONIC_CALL &&
                       ins.length==5 && ins.raw.imm[0].is_relative) {
                const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                if (target<=0 || target>UINT32_MAX || (target>=begin && target<end) ||
                    (code && (!op.direct || *op.direct!=target || op.destination)) ||
                    !verified_probe_body(image,static_cast<std::uint32_t>(target))) return {};
                probe_call=ip;
                probed=true;
            } else if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) &&
                       dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==ZYDIS_REGISTER_RSP) {
                if (probed && m==ZYDIS_MNEMONIC_SUB && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    src.reg.value==ZYDIS_REGISTER_RAX) size=requested;
                else if (!requested) size=immediate_frame_bytes(ins,op.ops);
                if (size<32 || (size+8*std::popcount(saved))%16!=8) return {};
                proof[count++]={Op::Allocate,off,0,size};
            } else {
                if (requested) return {};
                if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
                // MSVC may home inputs, or set up an address relative
                // to the old RSP. Neither is itself a stack adjustment.
                if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && !xmm_store_copy(ins,op.ops)) return {};
                if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY && (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    enclosing64(dst.reg.value)==ZYDIS_REGISTER_RSP)) return {};
            }
            continue;
        }
        if (count<proof.size() && !established &&
            (saved&(1u<<5)) && m==ZYDIS_MNEMONIC_LEA && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            dst.reg.value==ZYDIS_REGISTER_RBP && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE && ins.address_width==64 &&
            src.mem.disp.value>0 && src.mem.disp.value<=240 && src.mem.disp.value<=size &&
            !(src.mem.disp.value&15) && !op.incoming) {
            // The outgoing-size check does not verify XMM save
            // addresses relative to a biased frame. Address users
            // need the stronger checked_pointer_frame proof.
            if (!code) return {};
            proof[count++]={Op::SetFrame,off,5,static_cast<unsigned>(src.mem.disp.value)};
        }
        break;
    }
    if (!size) return {};
    const auto layout=fixed_layout(image,begin,std::span(proof).first(count),FrameCheck::Outgoing);
    if (!layout) return {};
    auto limit=layout->first_save;
    if (!chained_saves(image,*layout,end,limit)) return {};
    return {begin,begin+layout->alloc_end,end,layout->bytes,code ? 0u : probe_call,limit};
}

Image::StackAllocation outgoing_prefix(const Image &image,std::uint32_t begin,std::uint32_t end) {
    const auto fixed=outgoing_space(image,begin,end,nullptr);
    if (fixed.bytes || begin>=end || image.sysv_abi()) return fixed;

    // A dynamic frame can consist solely of nonvolatile pushes,
    // optional alignment space and MOV RBP,RSP. Verify every
    // operation against unwind data. The anchor itself provides
    // zero outgoing bytes: later SUBs establish individual areas.
    using Op=Image::FrameOp;
    std::array<Op,10> proof;
    unsigned saved=0,count=0,bytes=0;
    FunctionOp step;
    for (auto ip=begin;ip<end && count<proof.size();) {
        const auto &ins=step.ins;
        if (!intel_decoder().read(image.at(ip,true),step.ins,step.ops) ||
            !ins.length || ins.length>end-ip || ins.address_width!=64 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
        ip+=ins.length;
        const auto off=ip-begin;
        if (off>255) return {};
        if (ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 || ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        const auto &a=step.ops[0],&b=step.ops[1];
        if (!ins.operand_count_visible || a.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.size!=64) return {};
        if (!bytes && ins.mnemonic==ZYDIS_MNEMONIC_PUSH && win64_nonvolatile_gpr(a.reg.value)) {
            const unsigned id=gpr_number(a.reg.value);
            if (saved&(1u<<id)) return {};
            saved|=1u<<id;
            proof[count++]={Op::Push,off,id,0};
        } else if (!bytes && ins.mnemonic==ZYDIS_MNEMONIC_PUSH && a.reg.value==ZYDIS_REGISTER_RAX) {
            bytes=8;
            proof[count++]={Op::Allocate,off,0,bytes};
        } else if (!bytes && (bytes=immediate_frame_bytes(ins,step.ops))!=0) {
            proof[count++]={Op::Allocate,off,0,bytes};
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && a.reg.value==ZYDIS_REGISTER_RBP &&
                   b.type==ZYDIS_OPERAND_TYPE_REGISTER && b.reg.value==ZYDIS_REGISTER_RSP &&
                   (saved&(1u<<5)) && (bytes+8u*std::popcount(saved))%16==8) {
            proof[count++]={Op::SetFrame,off,5,0};
            const auto checked=fixed_layout(image,begin,std::span(proof).first(count),FrameCheck::Outgoing);
            if (!checked || checked->row.end!=end || checked->prologue!=off ||
                checked->first_save!=UINT32_MAX || !image.contiguous_code(begin,off)) return {};
            return {begin,ip,end,bytes,0,0};
        } else return {};
    }
    return {};
}

Image::StackAllocation verified_outgoing_space(const Image &image,const FunctionCode &code) {
    if (!code.bound || code.ops.empty() || code.ops.size()>8192 || code.windowed || code.inferred ||
        code.fragment || code.overlap || code.resume_rva || code.apx || !code.partial.empty() ||
        !code.jumps.empty() || (!code.switches.empty() && !code.switch_edges_closed)) return {};
    return outgoing_space(image,code.ops.begin()->first,*code.bound,&code);
}

bool throw_leaves_frame(const Image &image,std::uint32_t begin,std::uint32_t end) {
    if (begin>=end || image.pe.exception.size%12 || RuntimeTable(image).size()!=image.pe.exception.size) return false;
    const auto frame=fixed_layout(image,end-1,{},FrameCheck::Standalone);
    if (!frame || frame->row.begin!=begin || frame->row.end!=end || !image.contiguous_code(begin,end-begin)) return false;
    // Shrink-wrapped saves can extend the prologue across a branch or a
    // call. Verify the frame allocation itself at an instruction boundary.
    auto code=image.at(begin,true);
    if (code.size()<end-begin) return false;
    code=code.first(frame->alloc_end);
    while (!code.empty()) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(code,ins,ops)) return false;
        code=code.subspan(ins.length);
        if (code.empty())
            return immediate_frame_bytes(ins,ops)==frame->bytes;
        if (ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) return false;
    }
    return false;
}

bool Image::matches_frame(std::uint32_t begin,std::uint32_t end,std::span<const FrameOp> proof) const {
    if (proof.empty()) return false;
    const auto layout=fixed_layout(*this,begin,proof);
    return layout && layout->row.end==end && contiguous_code(begin,layout->prologue);
}

bool Image::matches_primary_frame(std::uint32_t begin,std::uint32_t body,std::span<const FrameOp> proof) const {
    if (body<begin || (begin==body)!=proof.empty()) return false;
    const auto layout=fixed_layout(*this,begin,proof,FrameCheck::Primary);
    return layout && layout->prologue==body-begin && (!layout->bytes || layout->alloc_end==layout->prologue) &&
        (!layout->prologue || contiguous_code(begin,layout->prologue));
}

bool Image::matches_cleanup_frame(std::uint32_t begin,std::uint32_t end,std::span<const FrameOp> proof) const {
    if (proof.empty()) return false;
    const auto layout=fixed_layout(*this,begin,proof,FrameCheck::Cleanup);
    return layout && layout->row.end==end && contiguous_code(begin,layout->prologue);
}

namespace {
struct FrameSaves {
    using FrameOp=Image::FrameOp;
    std::array<FrameOp,19> proof;
    unsigned count=0,pushed=0,xmm=0;

    bool decode(const Image &image,const Image::StackAllocation &frame,bool strict);
};
bool FrameSaves::decode(const Image &image,const Image::StackAllocation &frame,bool strict) {
    if (frame.bytes>UINT32_MAX-64) return false;
    unsigned used=0;
    bool allocated=false;
    for (auto ip=frame.begin;ip<frame.body;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip,true),ins,v) || ins.length>frame.body-ip) return false;
        ip+=ins.length;
        const auto end=ip-frame.begin;
        if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const unsigned id=ZydisRegisterGetId(v[0].reg.value);
            if (allocated || id>=16 || (used&(1u<<id)) || count>=8) return false;
            used|=1u<<id;
            proof[count++]={FrameOp::Push,end,id,0};
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_ADD) {
            if (allocated) return false;
            allocated=true;
            pushed=count;
            proof[count++]={FrameOp::Allocate,end,0,frame.bytes};
        } else if (xmm_store_copy(ins,v)) {
            // XMM saves after SUB keep their offset in the split
            // record. Verify unique registers and disjoint slots,
            // as well as the memory operand checked by the prologue.
            if (!allocated || count==proof.size()) return false;
            const auto id=unsigned(v[1].reg.value-ZYDIS_REGISTER_XMM0);
            const auto slot=static_cast<unsigned>(v[0].mem.disp.value);
            if (id<6 || id>15 || (xmm&(1u<<id)) || (slot&15) || frame.bytes<16 ||
                slot>frame.bytes-16) return false;
            for (auto i=pushed+1;i<count;++i) if (proof[i].value==slot) return false;
            xmm|=1u<<id;
            proof[count++]={FrameOp::SaveXmm,end,id,slot};
        } else if (allocated || (strict && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64 &&
                                 ins.mnemonic!=ZYDIS_MNEMONIC_NOP)) return false;
    }
    const auto depth=frame.bytes+8*pushed;
    return allocated && depth%16==8;
}

struct FrameChain {
    std::set<std::uint32_t> entries;
    bool private_writes=true,recursive=false;
};

// An unwind record describes how to unwind, not how a normal exit was
// compiled. Require matching reloads at each RET or jump out of the
// range. No branch may enter partway through a restore sequence. A
// direct tail with a distinct frame is checked in turn, with the same
// work account. Unsupported stack changes cannot protect a scalar.
bool vector_exits(const Image &image,const Image::StackAllocation &frame,const FrameSaves &saves,
                  unsigned &work,std::uint32_t &tail,unsigned &mask,FrameChain &chain) {
    const auto n=frame.end-frame.body;
    if (!n || n>std::uint64_t(work)*ZYDIS_MAX_INSTRUCTION_LENGTH) return false;
    std::vector<std::uint8_t> marks(n);
    bool released=false,terminal=false;
    unsigned restored=0,left=saves.pushed;
    for (auto ip=frame.body;ip<frame.end;) {
        if (!work) return false;
        --work;
        FunctionOp op;
        const auto &ins=op.ins;
        if (!intel_decoder().read(image.at(ip,true),op.ins,op.ops) ||
            !ins.length || ins.length>frame.end-ip || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR ||
            ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) return false;
        const auto end=ip+ins.length;
        const auto &a=op.ops[0],&b=op.ops[1];
        const auto m=ins.mnemonic;
        const auto flow=op.as_flow(ip,image.pe.subsystem).flow;
        const auto mark=ip-frame.body;
        const auto here=ip;
        ip=end;
        if (!restored && !released) marks[mark]|=1u;
        terminal=false;
        if (released && left) {
            if (m!=ZYDIS_MNEMONIC_POP || ins.operand_width!=64 ||
                a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                unsigned(gpr_number(a.reg.value))!=saves.proof[--left].reg) return false;
            continue;
        }
        if (flow==Flow::Jump || flow==Flow::Conditional || flow==Flow::Stop) {
            if (flow!=Flow::Stop) {
                if (!ins.raw.imm[0].is_relative) return false;
                const auto dst=std::int64_t(end)+ins.raw.imm[0].value.s;
                if (dst>=frame.body && dst<frame.end) {
                    if (restored || released) return false;
                    marks[dst-frame.body]|=2u;
                    continue;
                }
                if (flow!=Flow::Jump || dst<=0 || dst>=image.pe.image_size || (tail && tail!=dst)) return false;
                tail=static_cast<std::uint32_t>(dst);
            } else if (m!=ZYDIS_MNEMONIC_RET || ins.operand_count_visible ||
                       ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return false;
            if (!released) return false;
            released=false;
            left=saves.pushed;
            restored=0;
            terminal=true;
            continue;
        }
        if (released || flow==Flow::IndirectJump) return false;
        if (m==ZYDIS_MNEMONIC_ADD && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            a.reg.value==ZYDIS_REGISTER_RSP && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            b.imm.value.s==frame.bytes) {
            if (restored!=saves.xmm) return false;
            released=true;
            continue;
        }
        if (xmm_full_copy(ins) && xmm_load_copy(ins,op.ops) && a.size==128 && b.size==128 &&
            frame_slot(b,ins.address_width) &&
            b.mem.base==ZYDIS_REGISTER_RSP && a.reg.value>=ZYDIS_REGISTER_XMM6 &&
            a.reg.value<=ZYDIS_REGISTER_XMM15) {
            const auto id=unsigned(a.reg.value-ZYDIS_REGISTER_XMM0);
            const auto match=std::find_if(saves.proof.begin()+saves.pushed+1,saves.proof.begin()+saves.count,
                [&](const auto &s) {return s.reg==id && b.mem.disp.value==s.value;});
            if (match!=saves.proof.begin()+saves.count) {
                restored|=1u<<id;
                continue;
            }
        }
        if (restored) {
            if (ins.operand_count_visible==2 && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ((xmm_full_copy(ins) && a.reg.value==ZYDIS_REGISTER_XMM0) ||
                 (m==ZYDIS_MNEMONIC_MOV && gpr_number(a.reg.value)==0))) continue;
            return false;
        }
        if (flow==Flow::Call) {
            if (frame.outgoing()<32 || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            // A recursive edge pushes a new return address. Induct
            // on finite normal returns only, keeping the intersection
            // of masks for the whole tail chain. Each activation must
            // write only below its incoming frame and in its homes.
            if (ins.mnemonic==ZYDIS_MNEMONIC_CALL && ins.operand_width==64 &&
                ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s) {
                const auto target=std::int64_t(end)+ins.raw.imm[0].value.s;
                if (target>0 && target<=UINT32_MAX &&
                    chain.entries.contains(static_cast<std::uint32_t>(target))) {
                    chain.recursive=true;
                    continue;
                }
            }
            // An unchecked callee could write above its four homes
            // into a saved slot. Check every nested stack footprint,
            // including calls reached on just one branch.
            const auto kept=win64_private_call_mask(image,here,work);
            if (!kept) return false;
            mask&=(kept>>16)|saves.xmm;
            continue;
        }
        if (!win64_frame_data(ins)) return false;
        if (m==ZYDIS_MNEMONIC_VZEROALL) mask&=saves.xmm;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,here,op,all);
        if (!operands.data()) return false;
        for (const auto &operand:operands) {
            if (operand.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (gpr_number(operand.reg.value)==4) return false;
                const auto reg=xmm_id(operand.reg.value);
                if (reg>=6 && reg<16 && (operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    mask&=~(1u<<reg)|saves.xmm;
                continue;
            }
            if (operand.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            const auto write=operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
            if (gpr_number(operand.mem.base)!=4) {
                if (write && saves.xmm) return false;
                if (write) chain.private_writes=false;
                continue;
            }
            if (!frame_slot(operand,ins.address_width) || operand.mem.disp.value<0 ||
                (write && (!operand.size || (operand.size&7) ||
                 (m!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.ops)))) ||
                std::uint64_t(operand.mem.disp.value)+(operand.size+7u)/8>frame.outgoing()) return false;
        }
    }
    return terminal && std::ranges::find(marks,2)==marks.end();
}
} // namespace

unsigned win64_restored_scalars(const Image &image,std::uint32_t target,unsigned &work) {
    if (!target || image.sysv_abi()) return 0;
    unsigned mask=0xffc0;
    FrameChain chain;
    while (mask && target) {
        if (!work) return 0;
        --work;
        if (!chain.entries.insert(target).second) return 0;
        const auto fn=image.runtime_piece(target);
        if (!fn || !fn->win64_unwind || fn->entry!=target || fn->begin!=target ||
            fn->end!=fn->entry_end || fn->handler_flags || image.go_code(target) ||
            !image.readonly_section(target,fn->end-target,true) ||
            !image.loader_unchanged(target,fn->end-target)) return 0;
        const auto frame=image.fixed_stack_allocation(fn->end-1);
        if (!frame || frame->begin!=target || frame->end!=fn->end || frame->probe_call ||
            (frame->first_save!=UINT32_MAX && frame->first_save>=frame->bytes) || frame->body-target>work)
            return 0;
        work-=frame->body-target;
        FrameSaves saves;
        if (!saves.decode(image,*frame,true) ||
            !image.matches_frame(target,fn->end,std::span(saves.proof).first(saves.count))) return 0;
        target=0;
        if (!vector_exits(image,*frame,saves,work,target,mask,chain) ||
            (chain.recursive && !chain.private_writes)) return 0;
    }
    return mask;
}

// A split Win64 cold range can start in an already established frame.
// Its offset-zero unwind records describe saved slots instead of PUSHes.
// Compare that layout to both the primary instructions and their records.
bool Image::matches_cold_frame(std::uint32_t site,const RuntimePiece &cold) const {
    if (!cold.win64_unwind || !cold.handler || !cold.handler_data || cold.entry!=cold.begin ||
        cold.entry_end!=cold.end || at(cold.handler,true).empty()) return false;
    const auto owner=runtime_piece(site);
    if (!owner || owner->entry!=owner->begin || owner->entry_end!=owner->end ||
        owner->handler!=cold.handler || owner->handler_flags!=cold.handler_flags || !owner->handler_data ||
        (cold.begin<owner->end && owner->begin<cold.end)) return false;
    const auto frame=fixed_stack_allocation(site);
    FrameSaves saves;
    if (!frame || frame->begin!=owner->begin || frame->end!=owner->end || !saves.decode(*this,*frame,false))
        return false;
    auto &[proof,count,pushed,xmm]=saves;
    const auto depth=frame->bytes+8*pushed;
    const auto ops=std::span(proof).first(count);
    if (!matches_cleanup_frame(owner->begin,owner->end,ops)) return false;
    for (unsigned i=0;i<pushed;++i)
        proof[i]={FrameOp::Save,0,proof[i].reg,depth-8*(i+1)};
    proof[pushed]={FrameOp::Allocate,0,0,depth};
    for (unsigned i=pushed+1;i<count;++i) proof[i].end=0;
    const auto layout=fixed_layout(*this,cold.begin,ops,FrameCheck::Cold);
    return layout && layout->row.end==cold.end && (pushed || xmm || inherited_landing(*this,*owner,cold));
}

// A bounded lookup for a fixed Win64 frame when the caller's entry lies
// outside the local history. Corroborate its allocation against the actual
// prologue. Saved registers above the allocation are excluded from the span.
std::optional<Image::StackAllocation> Image::fixed_stack_allocation(std::uint32_t call,bool at_probe) const {
    PushOffsets pushes;
    const auto layout=fixed_layout(*this,call,{},at_probe ? FrameCheck::Probe : FrameCheck::Ordinary,&pushes);
    if (!layout) {
        // A nonzero frame register needs the concrete saves, allocation,
        // SET_FPREG and any vector spills checked against the unwind row.
        // Accept only the one probe actually decoded in that prologue.
        if (!at_probe || !call || sysv_abi()) return {};
        const auto owner=runtime_piece(call);
        if (!owner || !owner->win64_unwind || owner->begin!=owner->entry || call-owner->begin>=255) return {};
        const auto frame=checked_pointer_frame(*this,owner->begin,owner->end);
        if (!frame || frame->probe_call!=call) return {};
        return StackAllocation{owner->begin,frame->body,owner->end,frame->bytes,call};
    }
    const auto &[row,prologue,alloc_end,bytes,first_save]=*layout;
    const auto raw=at(row.begin,true);
    if (raw.size()<prologue || !contiguous_code(row.begin,prologue)) return {};
    const auto code=raw.first(prologue);
    bool matched=false,loaded_size=false,probed=false,saved_rbp=false;
    unsigned written=0,pushed=0;
    const auto saved_bytes=8*pushes.remaining;
    StackAllocation frame{row.begin,row.begin+prologue,row.end,bytes,0,first_save,0,saved_bytes};
    const auto protect=[&](std::int64_t at,unsigned size) {
        frame.saved_home|=StackAllocation::home_bytes(at,at+size);
        if (at<0 && at+size>frame.stack_pointer()) {
            const auto slot=std::max<std::int64_t>(0,at-frame.stack_pointer());
            frame.first_save=std::min(frame.first_save,static_cast<unsigned>(slot));
        }
    };
    for (const auto &save:pushes.saves) protect(frame.stack_pointer()+save.offset,save.bytes);
    std::uint32_t probe_call=0;
    for (unsigned off=0;off<code.size();) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(code.subspan(off),ins,ops)) return {};
        off+=ins.length;
        const bool probe=loaded_size && ins.meta.category==ZYDIS_CATEGORY_CALL &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s!=0;
        if (off==alloc_end) {
            if (immediate_frame_bytes(ins,ops)!=bytes &&
                !(probed && ins.mnemonic==ZYDIS_MNEMONIC_SUB &&
                  ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ZYDIS_REGISTER_RSP &&
                  ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].reg.value==ZYDIS_REGISTER_RAX)) return {};
            matched=true;
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
            if (ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto id=gpr_number(ops[0].reg.value);
                if (id==4) return {};
                // Include partial aliases such as BH. Other admitted GPR
                // writes are to RAX or follow an already matched PUSH RBP.
                if (id>=0) written|=1u<<id;
            } else if (ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[0].size==64 &&
                       frame_slot(ops[0],ins.address_width) && ops[0].mem.base==ZYDIS_REGISTER_RSP &&
                       ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && win64_nonvolatile_gpr(ops[1].reg.value)) {
                // A visible spill is a restriction even if a damaged
                // record omits it or describes a different byte range.
                const auto sp=matched ? frame.stack_pointer() : 8*std::int64_t(pushes.remaining)-saved_bytes;
                protect(sp+ops[0].mem.disp.value,8);
            }
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            if (ins.operand_width!=64 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || !win64_nonvolatile_gpr(ops[0].reg.value)) return {};
            const auto id=gpr_number(ops[0].reg.value);
            if (matched || id>=pushes.end.size() || pushes.end[id]!=off) return {};
            --pushes.remaining;
            if (!(written&(1u<<id))) pushed|=1u<<id;
            saved_rbp|=ops[0].reg.value==ZYDIS_REGISTER_RBP;
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
            // The compiler can establish a biased base before the
            // allocation. Only the verified allocation establishes the size.
            if (!saved_rbp || ins.address_width!=64 || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) ||
                ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].reg.value!=ZYDIS_REGISTER_RBP ||
                ops[1].mem.base!=ZYDIS_REGISTER_RSP || ops[1].mem.index!=ZYDIS_REGISTER_NONE) return {};
            const auto base=ops[1].mem.disp.value+(matched ? 0 : std::int64_t(bytes));
            if (base<0 || base>bytes) return {};
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_XOR) {
            // A register-only cookie calculation may be in the prologue.
            if (!matched || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].reg.value!=ZYDIS_REGISTER_RAX ||
                ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[1].reg.value!=ZYDIS_REGISTER_RSP) return {};
        } else if (xmm_store_copy(ins,ops)) {
            const auto &dst=ops[0];
            if (!matched || dst.size!=128 || !frame_slot(dst,ins.address_width) || dst.mem.base!=ZYDIS_REGISTER_RSP ||
                ops[1].reg.value<ZYDIS_REGISTER_XMM6 || ops[1].reg.value>ZYDIS_REGISTER_XMM15 ||
                dst.mem.disp.value<0 || std::uint64_t(dst.mem.disp.value)+16>bytes) return {};
            protect(frame.stack_pointer()+dst.mem.disp.value,16);
        } else if (!probe && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64 && ins.mnemonic!=ZYDIS_MNEMONIC_NOP) return {};
        // GCC can interleave the size load with saves of nonvolatile
        // registers. The PUSH form validated above leaves RAX untouched.
        if (ins.mnemonic!=ZYDIS_MNEMONIC_PUSH)
            loaded_size=ins.mnemonic==ZYDIS_MNEMONIC_MOV && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (ops[0].reg.value==ZYDIS_REGISTER_EAX || ops[0].reg.value==ZYDIS_REGISTER_RAX) &&
                ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[1].imm.value.u==bytes;
        if (probed && off!=alloc_end) return {};
        if (probe) probe_call=row.begin+off-ins.length;
        probed=probe;
    }
    if (!matched || pushes.remaining || probed || (at_probe && (!probe_call || probe_call!=call))) return {};
    frame.probe_call=probe_call;
    frame.pushed=pushed;
    return frame;
}

RuntimeTable::Metadata RuntimeTable::metadata(std::uint32_t begin,std::uint32_t end,std::uint32_t unwind) const {
    if (!begin || begin>=end || end>image.pe.image_size) return {};
    const auto info=unwind_info(image,{begin,end,unwind});
    if (info.parent) return {true,{}};
    if (!info.handler || !info.data) return {};
    const auto header=image.at(info.data);
    if (header.size()<4 || image.at(begin,true).empty()) return {};
    return {false,Image::RuntimePiece{begin,end,begin,end,info.handler,info.data,info.flags,true}};
}

// Some Win64 GCC functions place multiple, separately entered pads
// in one cold unwind record. Inspect a bounded neighborhood of the
// directory only for an actual synthetic prologue. A shape match
// narrows the search, it cannot establish an incoming edge by itself.
std::vector<Image::RuntimePiece> Image::split_frames(const RuntimePiece &cold) const {
    if (!cold.win64_unwind || cold.entry!=cold.begin || cold.entry_end!=cold.end ||
        !cold.handler_data || !cold.handler || cold.end<=cold.begin) return {};
    const RuntimeTable table(*this);
    const auto pos=next_runtime(table,cold.begin);
    if (!pos) return {};
    const auto row=integer<RuntimeRow>(table.row(pos-1));
    if (row.begin!=cold.begin || row.end!=cold.end) return {};
    const auto info=at(row.unwind);
    if (info.size()<4 || info[1] || !info[2] || info[3]) return {};
    const auto key=frame_key(info);
    if (!key) return {};
    // Probe at most 64 KiB of directory rows. Bias the window away
    // from either end when the split bodies form a contiguous suffix.
    constexpr auto rows=(64u<<10)/sizeof(RuntimeRow);
    const auto count=table.size()/sizeof(RuntimeRow);
    const auto first=count<=rows || pos<=rows/2 ? 0 : std::min(count-rows,pos-rows/2);
    const auto last=std::min(count,first+rows);
    std::vector<RuntimePiece> frames;
    unsigned work=256;
    for (auto i=first;i<last;++i) {
        const auto peer=integer<RuntimeRow>(table.row(i));
        if (peer.begin>=peer.end || (peer.begin<cold.end && peer.end>cold.begin)) continue;
        const auto header=at(peer.unwind);
        if (header.size()<4 || header[0]!=info[0] || !header[1] || header[3] || frame_key(header)!=key) continue;
        const auto owner=table.metadata(peer.begin,peer.end,peer.unwind).handler;
        if (!owner || owner->handler!=cold.handler) continue;
        if (!work--) return {};
        if (!matches_cold_frame(peer.end-1,cold)) continue;
        frames.push_back(*owner);
    }
    return frames;
}

std::size_t RuntimeTable::after(std::uint32_t rva) const {
    return next_runtime(*this,rva);
}

RuntimeTable::Metadata RuntimeTable::metadata_at(std::size_t i) const {
    if (i>=count()) return {};
    const auto entry=integer<RuntimeRow>(row(i));
    return metadata(entry.begin,entry.end,entry.unwind);
}

// Bound a forward check of the gap after a verified unwind row.
std::optional<std::uint32_t> Image::preceding_runtime_end(std::uint32_t rva) const {
    const RuntimeTable table(*this);
    const auto next=next_runtime(table,rva);
    if (!next) return {};
    const auto row=integer<RuntimeRow>(table.row(next-1));
    if (row.begin>=row.end || row.end>rva) return {};
    const auto piece=runtime_piece(row.end-1);
    if (!piece || piece->end!=row.end) return {};
    // A validated chain is reported as one contiguous range. Its
    // last physical row has the same end but a later start.
    if (piece->begin!=row.begin && (!piece->win64_unwind || piece->entry!=piece->begin ||
        piece->begin>row.begin || piece->entry_end!=row.end)) return {};
    return row.end;
}

// A backward walk asks whether each instruction starts a new function.
// Cache only the interior of a simple PE row. Intersect every comparison
// along the lookup so even a non-monotone table takes exactly the same
// search path. A chained row can have another owner, a gap can hold Go
// entries, and a symbol-backed image uses its own lookup.
bool Image::runtime_start(std::uint32_t rva,std::pair<std::uint32_t,std::uint32_t> &interior) const {
    if (rva>=interior.first && rva<interior.second) return false;
    if (!symbols) {
        const RuntimeTable table(*this);
        std::pair<std::uint32_t,std::uint32_t> window{0,UINT32_MAX};
        const auto pos=next_runtime(table,rva,&window);
        if (pos) {
            const auto row=integer<RuntimeRow>(table.row(pos-1));
            if (row.begin<=rva && rva<row.end && !unwind_info(*this,row).parent) {
                interior={std::max(window.first,row.begin+1),std::min(window.second,row.end)};
                return rva==row.begin && row.end<=pe.image_size && !at(row.begin,true).empty();
            }
        }
    }
    const auto piece=runtime_piece(rva);
    return piece && piece->begin==rva;
}

std::optional<Image::RuntimePiece> Image::runtime_piece(std::uint32_t rva) const {
    if (symbols) {
        auto range=symbols->load(*this).function(rva);
        if (symbols->large_frames) range=merged_elf_range(*this,rva,range);
        if (!range) return {};
        const auto [begin,end]=*range;
        // A sectionless GNU image may give a whole PLT bank a single
        // FDE. Its first GOT trampoline does not own the following ones.
        if (is_elf() && symbols->sections.empty() && !import_thunk_name(*this,begin).empty()) return {};
        return RuntimePiece{begin,end,begin,end};
    }
    // A Go leaf is often absent from .pdata. Only use a validated Go
    // range in a gap. Native unwind rows keep their handlers and chains.
    const auto go_piece=[&]() -> std::optional<RuntimePiece> {
        if (!coff || !coff->has_go_section) return {};
        const auto range=coff->load(*this).function(rva);
        if (!range) return {};
        const auto [begin,end]=*range;
        return RuntimePiece{begin,end,begin,end};
    };
    const RuntimeTable table(*this);
    const auto lo=next_runtime(table,rva);
    if (!lo) return go_piece();
    auto row_at = [&](std::size_t i) { return integer<RuntimeRow>(table.row(i)); };
    const auto selected = row_at(lo - 1);
    if (selected.begin>rva || rva>=selected.end) return go_piece();
    if (selected.end>pe.image_size || at(selected.begin,true).empty()) return {};
    const RuntimePiece single{selected.begin, selected.end, selected.begin, selected.end};
    // Resolve chained UNWIND_INFO without building a global unwind index.
    // The copied row may lie on either side of the child in RVA order.
    // Validate the full triple, disjoint extents and a terminating owner chain.
    const auto count = table.size() / 12;
    if (!selected.unwind) return single;
    auto root_of = [&](std::size_t index, UnwindInfo *owner = nullptr) -> std::optional<std::size_t> {
        std::array<std::size_t,32> ancestors;
        auto row = row_at(index);
        for (unsigned n=0; n<ancestors.size(); ++n) {
            const auto info = unwind_info(*this,row);
            if (!info.valid) return {};
            if (!info.parent) {
                if (owner) *owner=info;
                return index;
            }
            const auto &parent = *info.parent;
            if (parent.begin>=parent.end || parent.end>pe.image_size ||
                (parent.begin<row.end && row.begin<parent.end) || at(parent.begin,true).empty()) return {};
            ancestors[n]=index;
            const auto pos=next_runtime(table,parent.begin);
            if (!pos || row_at(pos-1)!=parent || (pos>1 && row_at(pos-2).begin==parent.begin)) return {};
            index=pos-1;
            if (std::find(ancestors.begin(),ancestors.begin()+n+1,index)!=ancestors.begin()+n+1) return {};
            row=parent;
        }
        return {};
    };
    UnwindInfo owner;
    const auto root = root_of(lo-1,&owner);
    if (!root) return single;
    const auto first = *root;
    const auto primary = row_at(first);
    auto end = primary.end;
    const auto mapped = at(primary.begin, true).size();
    for (auto i = first + 1; i < count; ++i) {
        const auto child = row_at(i);
        if (child.begin != end || child.end <= end || child.end - primary.begin > mapped) break;
        const auto parent = unwind_info(*this, child).parent;
        if (!parent || (*parent != primary && root_of(i)!=root)) break;
        end = child.end;
    }
    // Never absorb an intervening unrelated function or raw section gap.
    if (rva >= primary.begin && rva < end) return RuntimePiece{primary.begin,end,primary.begin,end,owner.handler,owner.data,owner.flags,true};
    return RuntimePiece{primary.begin,end,selected.begin,selected.end,owner.handler,owner.data,owner.flags,true};
}

const Image::GuardSlots &Image::guard_slots() const {
    if (xref_dirs.load_config.present) std::call_once(guard_once,[&] {
        const auto &dir=xref_dirs.load_config;
        const auto bytes=at(dir.rva);
        if (dir.size<4 || bytes.size()<4) return;
        const auto length=std::min<std::size_t>({dir.size,bytes.size(),integer<std::uint32_t>(bytes.data())});
        const auto slot=[&](unsigned offset) -> std::uint32_t {
            if (length<offset+8) return 0;
            const auto va=integer<std::uint64_t>(bytes.data()+offset);
            return va ? from_va(va).value_or(0) : 0;
        };
        guards.check=slot(112);
        guards.dispatch=slot(120);
    });
    return guards;
}

const std::vector<std::uint32_t> &Image::executable_exports() const {
    if (symbols) return symbols->load(*this).entries();
    if (!xref_dirs.exports.present && coff && coff->has_go_section) return coff->load(*this).entries();
    // Leaf functions need no unwind row. Their exported entries still bound
    // an inferred body, including aliases and ordinal-only functions.
    std::call_once(export_entries_once,[&] {
        const auto dir=xref_dirs.exports;
        const auto header=at(dir.rva);
        if (!dir.present || dir.size<40 || header.size()<40) return;
        const auto count=integer<std::uint32_t>(header.data()+20);
        const auto addresses=at(integer<std::uint32_t>(header.data()+28));
        if (count>addresses.size()/4) return;
        for (std::uint32_t i=0;i<count;++i) {
            const auto rva=integer<std::uint32_t>(addresses.data()+4ull*i);
            if (rva && !(rva>=dir.rva && rva-dir.rva<dir.size) && !at(rva,true).empty())
                export_entries.push_back(rva);
        }
        std::sort(export_entries.begin(),export_entries.end());
        export_entries.erase(std::unique(export_entries.begin(),export_entries.end()),export_entries.end());
    });
    return export_entries;
}

std::size_t Image::inferred_length(std::uint32_t start,std::size_t limit) const {
    auto shorten=[&](std::uint32_t boundary) {
        if (boundary>start) limit=std::min<std::size_t>(limit,boundary-start);
    };
    shorten(pe.entry_rva);
    const RuntimeTable table(*this);
    const auto next=next_runtime(table,start);
    if (next<table.size()/12) {
        const auto *row=table.row(next);
        const auto begin=integer<std::uint32_t>(row), end=integer<std::uint32_t>(row+4);
        if (begin<end && end<=pe.image_size && !at(begin,true).empty()) shorten(begin);
    }
    const auto &exports=executable_exports();
    const auto it=std::upper_bound(exports.begin(),exports.end(),start);
    if (it!=exports.end()) shorten(*it);
    if (symbols && symbols->large_frames)
        if (const auto next=next_elf_frame(*this,start)) shorten(*next);
    if (coff && coff->has_go_section && xref_dirs.exports.present) {
        const auto &entries=coff->load(*this).entries();
        const auto next=std::upper_bound(entries.begin(),entries.end(),start);
        if (next!=entries.end()) shorten(*next);
    }
    return limit;
}

std::optional<std::uint32_t> Image::preceding_export(std::uint32_t target) const {
    const auto &exports=executable_exports();
    const auto it=std::upper_bound(exports.begin(),exports.end(),target);
    if (it==exports.begin()) return {};
    const auto start=*std::prev(it), delta=target-start;
    if (delta>=65536 || delta>=at(start,true).size() || (delta && runtime_piece(start)) || !contiguous_code(start,delta+1) ||
        inferred_length(start,delta+1)<=delta) return {};
    return start;
}

std::optional<std::pair<std::uint32_t,std::uint32_t>> Image::export_window(std::uint32_t ip) const {
    if (symbols || !xref_dirs.exports.present) return {};
    const auto start=preceding_export(ip);
    if (!start || runtime_piece(*start) || go_code(*start)) return {};
    const auto size=inferred_length(*start,std::min<std::size_t>(at(*start,true).size(),65536));
    if (ip-*start>=size || !readonly_section(*start,size,true) || !contiguous_code(*start,size)) return {};
    return std::pair{*start,*start+static_cast<std::uint32_t>(size)};
}

std::optional<std::uint32_t> Image::export_rva(std::string_view name) const {
    if (symbols) return symbols->load(*this).resolve(name);
    const auto dir = xref_dirs.exports;
    if (!dir.present || dir.size < 40 || name.empty()) return {};
    const auto header = at(dir.rva);
    if (header.size() < 40) return {};
    const auto word = [&](unsigned field){ return integer<std::uint32_t>(header.data() + field); };
    const auto count = word(24), functions = word(20);
    const auto names = at(word(32)), ordinals = at(word(36)), addresses = at(word(28));
    if (count > names.size()/4 || count > ordinals.size()/2 || functions > addresses.size()/4) return {};
    // The PE name table is lexically sorted. Touch only the search path,
    // even when opening a single export of a very large DLL.
    const auto name_at = [&](std::uint32_t i) {
        const auto bytes = at(integer<std::uint32_t>(names.data() + 4ull*i));
        if (bytes.empty()) return std::string_view{};
        const auto bound = std::min<std::size_t>(bytes.size(), 4096);
        const auto end = static_cast<const std::uint8_t *>(std::memchr(bytes.data(), 0, bound));
        return end ? std::string_view(reinterpret_cast<const char *>(bytes.data()), end - bytes.data()) : std::string_view{};
    };
    std::uint32_t lo = 0, hi = count;
    while (lo < hi) {
        const auto mid = lo + (hi-lo)/2;
        if (name_at(mid) < name) lo = mid+1;
        else hi = mid;
    }
    if (lo == count || name_at(lo) != name || (lo+1 < count && name_at(lo+1) == name)) return {};
    const auto index = integer<std::uint16_t>(ordinals.data()+2ull*lo);
    if (index >= functions) return {};
    const auto rva = integer<std::uint32_t>(addresses.data()+4ull*index);
    if (!rva || rva>=pe.image_size || (rva>=dir.rva && rva-dir.rva<dir.size)) return {};
    if (!at(rva).empty()) return rva;
    // Exported zero-initialized storage has an address and incoming references
    // even when the loader supplies every byte at runtime.
    for (const auto &s : pe.sections) {
        if (rva>=s.rva && rva-s.rva>=s.raw_size && rva-s.rva<s.vsize) return rva;
    }
    return {};
}

std::span<const std::pair<std::uint32_t,std::uint32_t>> Image::export_aliases(std::uint32_t target) const {
    const auto dir=xref_dirs.exports;
    if (!dir.present || dir.size<40) return {};
    // Only address and name RVAs are indexed. Read the spelling on a hit;
    // other calls in a stripped binary do not touch the export strings.
    std::call_once(export_names_once,[&] {
        const auto header=at(dir.rva);
        if (header.size()<40) return;
        const auto field=[&](unsigned n){return integer<std::uint32_t>(header.data()+n);};
        const auto count=field(24),functions=field(20);
        const auto names=at(field(32)),ordinals=at(field(36)),addresses=at(field(28));
        if (count>131072 || count>names.size()/4 || count>ordinals.size()/2 || functions>addresses.size()/4) return;
        names_by_rva.reserve(count);
        for (unsigned i=0;i<count;++i) {
            const auto ordinal=integer<std::uint16_t>(ordinals.data()+2ull*i);
            if (ordinal>=functions) continue;
            const auto rva=integer<std::uint32_t>(addresses.data()+4ull*ordinal);
            if (rva && rva<pe.image_size && !(rva>=dir.rva && rva-dir.rva<dir.size))
                names_by_rva.emplace_back(rva,integer<std::uint32_t>(names.data()+4ull*i));
        }
        std::sort(names_by_rva.begin(),names_by_rva.end());
    });
    const auto it=std::lower_bound(names_by_rva.begin(),names_by_rva.end(),std::pair{target,0u});
    auto end=it;
    while (end!=names_by_rva.end() && end->first==target) ++end;
    return std::span(it,end);
}

std::string Image::data_operand(std::uint32_t target) const {
    // An address embedded in an expression must round-trip in a query. Keep
    // symbol spelling separate from generated locals and arithmetic operators.
    const auto raw=[&]{return "image+0x"+hex_rva(target);};
    if (project) if (auto name=project->label(target);!name.empty()) {
        if (name.starts_with("name:")) name.remove_prefix(5);
        return "&name:"+std::string(name);
    }
    std::string_view name;
    if (symbols) name=symbols->load(*this).label(target);
    else {
        const auto aliases=export_aliases(target);
        if (aliases.size()!=1) return raw();
        name=identifier(at(aliases.front().second));
    }
    if (name.empty() || name.size()>64 ||
        name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.")!=name.npos ||
        export_rva(name)!=target) return raw();
    return (symbols ? "&sym:" : "&export:")+std::string(name);
}

std::string Image::export_label(std::uint32_t target,std::size_t limit) const {
    std::string_view name;
    if (symbols) {
        if (at(target,true).empty()) return {};
        name=symbols->load(*this).label(target);
        if (name.size()>limit || (!std::all_of(name.begin(),name.end(),identifier_character) &&
            !(go_code(target) && NativeSymbols::go_name(name)))) return {};
    } else {
        const auto aliases=export_aliases(target);
        if (aliases.size()!=1 || at(target,true).empty()) return {};
        name=identifier(at(aliases.front().second));
    }
    if (name.empty() || name.size()>limit || export_rva(name)!=target) return {};
    // Names such as "face", "entry" or "sub_1000" also parse as addresses.
    const bool reserved=name=="entry" || name=="-" || name=="L" || name.starts_with('@') || number(name) || name.starts_with("sub_") || name.starts_with("fn_") ||
                        (name.starts_with('L') && number(name.substr(1)));
    return (reserved ? (symbols ? "sym:" : "export:") : "")+std::string(name);
}

bool Image::vectorcall_entry(std::uint32_t target) const {
    for (const auto &[rva,name_rva]:export_aliases(target)) {
        const auto name=identifier(at(name_rva));
        if (name.empty()) continue;
        const auto suffix=name.rfind("@@");
        bool vectorcall=suffix!=name.npos && suffix+2<name.size() &&
            name.find_first_not_of("0123456789",suffix+2)==name.npos;
        // MSVC C++ free/static functions encode the convention after the
        // function class. An instance method first encodes its this qualifiers.
        if (!vectorcall && name.front()=='?') {
            for (auto pos=name.find("@@"); pos!=name.npos; pos=name.find("@@",pos+2)) {
                auto kind=name.substr(pos+2);
                if (kind.size()<3) continue;
                const auto cls=kind.front();
                kind.remove_prefix(1);
                if (cls=='Y' || cls=='C' || cls=='K' || cls=='S') vectorcall=kind.front()=='Q';
                else if (std::string_view("AEIMQU").find(cls)!=kind.npos) {
                    const auto qual=kind.find_first_not_of("EFI"); // pointer qualifiers on this
                    if (qual!=kind.npos && qual+1<kind.size() && kind[qual]>='A' && kind[qual]<='D')
                        vectorcall=kind[qual+1]=='Q';
                }
                if (vectorcall) break;
            }
        }
        if (vectorcall) return true;
    }
    return false;
}

namespace {
std::string_view import_symbol(const Image &image, std::uint64_t thunk, std::array<char, 8> &ordinal,
                               bool compact=false) {
    if (thunk & (UINT64_C(1) << 63)) {
        if (thunk & UINT64_C(0x7fffffffffff0000)) return {};
        ordinal[0] = '#';
        const auto end = std::to_chars(ordinal.data() + 1, ordinal.data() + ordinal.size(), thunk & 0xffff).ptr;
        return {ordinal.data(), static_cast<std::size_t>(end - ordinal.data())};
    }
    if (!thunk || thunk > UINT32_MAX) return {};
    const auto record = image.at(static_cast<std::uint32_t>(thunk));
    if (record.size()<3) return {};
    // A long MSVC signature can still have a short, explicit path. The
    // larger input window is never copied verbatim into the output.
    return identifier(record.subspan(2),compact && (record[2]=='?' || record[2]=='_') ? 1024 : 256);
}

enum class ImportView { Raw, Slot, Thunk, Exit, Contract };
std::string slot_label(const Image &image,std::uint32_t slot,ImportView view,bool repeated) {
    const bool compact=view==ImportView::Slot || view==ImportView::Thunk;
    const bool ordinary=view==ImportView::Exit || view==ImportView::Contract;
    if (ordinary && (image.symbols || image.guard_slots().overlaps(slot))) return {};
    if (view==ImportView::Contract && !image.readonly_section(slot,8)) return {};
    std::string_view module,name;
    std::array<char,8> ordinal;
    if (image.symbols) {
        name=image.symbols->slot_name(image,slot);
        if (name.empty() || name.size()>(compact ? 1024u : 96u) ||
            !std::all_of(name.begin(),name.end(),identifier_character)) return {};
    } else {
        if (!image.has_imports()) return {};
        std::call_once(image.import_once,[&] { image.imports.emplace(import_ranges(image)); });
        const auto &ranges=*image.imports;
        const auto end=std::upper_bound(ranges.begin(),ranges.end(),slot,
                                        [](auto value,const auto &r){return value<r.first;});
        if (end==ranges.begin()) return {};
        const auto &range=*std::prev(end);
        if (ordinary && range.delayed) return {};
        const auto delta=slot-range.first;
        if (delta%8 || delta/8>=range.count) return {};
        const auto item=integer<std::uint64_t>(image.at(range.lookup+delta).data());
        module=identifier(image.at(range.name));
        if (module.empty()) return {};
        name=import_symbol(image,item,ordinal,compact);
        if (name.empty()) return {};
    }
    // Exit checks only consume a boolean. Avoid formatting a full module
    // name for each import in the whole-image scan.
    if (view==ImportView::Exit) return "1";
    if (compact && (name.starts_with('?') || name.starts_with("_Z") || name.starts_with("__Z"))) {
        auto label=compact_cpp_symbol(image,name,repeated);
        if (!label.empty() && label.size()<=96) {
            std::string out=image.symbols ? "got:" : "";
            // A direct thunk already carries its executable RVA. For
            // indirect calls keep the slot to distinguish overloads.
            if (view==ImportView::Slot) out+="+0x"+hex_rva(slot)+" -> ";
            if (!module.empty() && !repeated) out.append(module).push_back('!');
            return out+label;
        }
    }
    if (name.size()>(image.symbols ? 96u : 256u)) return {};
    if (image.symbols) return "got:"+std::string(name);
    if (view==ImportView::Thunk && repeated && name.front()!='#') return std::string(name);
    return std::string(module)+"!"+std::string(name);
}
} // namespace

std::string exit_import_label(const Image &image,std::uint32_t slot) {
    return slot_label(image,slot,ImportView::Thunk,true);
}

std::string Image::import_slot_name(std::uint32_t slot) const {
    return slot_label(*this,slot,ImportView::Raw,false);
}

std::span<const Image::ImportRange> Image::pe_import_ranges() const {
    if (symbols || !has_imports()) return {};
    std::call_once(import_once,[&] { imports.emplace(import_ranges(*this)); });
    return *imports;
}

std::optional<std::uint32_t> Image::import_slot(std::string_view qualified) const {
    const auto bang = qualified.find('!');
    if (!has_imports() || !bang || bang == qualified.npos || bang + 1 == qualified.size()) return {};
    const auto module = qualified.substr(0, bang), name = qualified.substr(bang + 1);
    std::call_once(import_once, [&] { imports.emplace(import_ranges(*this)); });
    std::optional<std::uint32_t> found;
    std::array<char, 8> ordinal;
    const auto fold=[](char c) { return (c>='A' && c<='Z') ? char(c+'a'-'A') : c; };
    for (const auto &range : *imports) {
        const auto dll=identifier(at(range.name));
        if (dll.size()!=module.size() || !std::equal(dll.begin(),dll.end(),module.begin(),
            [&](char a,char b){return fold(a)==fold(b);})) continue;
        const auto lookup = at(range.lookup);
        for (std::uint32_t i = 0; i < range.count; ++i) {
            if (import_symbol(*this, integer<std::uint64_t>(lookup.data() + 8ull * i), ordinal) != name) continue;
            if (found) return {};
            found = range.first + 8 * i;
        }
    }
    return found;
}

const NoReturnImports &Image::nonreturning_imports() const {
    std::call_once(exits_once,[&] {
        exit_slots.proofs=std::make_unique<NoReturnImports::Proofs>();
        if (is_elf()) return elf_exit_slots(*this,exit_slots);
        if (!import_directory.present) return;
        std::call_once(import_once,[&] { imports.emplace(import_ranges(*this)); });
        for (const auto &range : *imports) {
            if (range.delayed) continue;
            std::string dll(identifier(at(range.name)));
            for (char &c : dll) if (c>='A' && c<='Z') c=static_cast<char>(c+'a'-'A');
            const bool ucrt=dll=="ucrtbase.dll" || dll=="ucrtbased.dll" ||
                dll=="api-ms-win-crt-runtime-l1-1-0.dll";
            const bool crt=ucrt || dll=="msvcrt.dll" ||
                (dll.starts_with("api-ms-win-crt-runtime-l1-") && dll.ends_with(".dll"));
            const bool win=dll=="kernel32.dll" || dll=="kernelbase.dll";
            const bool rtl=dll=="ntdll.dll";
            const auto runtime=pe_runtime(dll);
            const bool ssp=dll=="libssp-0.dll";
            const bool vc=pe_vcruntime(dll);
            const bool sjlj=crt || vc || dll=="api-ms-win-crt-private-l1-1-0.dll";
            const bool raise=win || dll=="api-ms-win-core-errorhandling-l1-1-0.dll";
            const bool stl=dll=="msvcp140.dll" || dll=="msvcp140d.dll";
            if (!sjlj && !raise && !rtl && runtime==PeRuntime::Other && !ssp && !stl) continue;
            const auto lookup=at(range.lookup);
            for (std::uint32_t i=0;i<range.count;++i) {
                const auto item=integer<std::uint64_t>(lookup.data()+8ull*i);
                if (!item || item>UINT32_MAX) continue;
                const auto record=at(static_cast<std::uint32_t>(item));
                if (record.size()<3) continue;
                const auto name=identifier(record.subspan(2));
                if ((crt && (name=="exit" || name=="_exit" || name=="_Exit" || name=="abort" || name=="quick_exit" ||
                             name=="_invoke_watson" || name=="_invalid_parameter_noinfo_noreturn")) ||
                    (ucrt && name=="terminate") ||
                    (ssp && name=="__stack_chk_fail") ||
                    pe_cxx_terminates(runtime,name) ||
                    (win && (name=="ExitProcess" || name=="ExitThread")) ||
                    (rtl && (name=="RtlExitUserProcess" || name=="RtlExitUserThread")))
                    exit_slots.exits.push_back(range.first+8*i);
                else if (raise && name=="RaiseException")
                    exit_slots.raises.push_back(range.first+8*i);
                else if (sjlj && (name=="setjmp" || name=="_setjmp" || name=="_setjmpex" ||
                                  name=="__intrinsic_setjmp" || name=="__intrinsic_setjmpex"))
                    exit_slots.setjmps.push_back(range.first+8*i);
                else if ((sjlj && (name=="longjmp" || name=="_longjmp")) ||
                         (pe_cxx_abi(runtime) && (name=="__cxa_throw" || name=="__cxa_rethrow")) ||
                         (runtime==PeRuntime::Libstdcpp && !libstdcpp_throw_abi(name).empty()) ||
                         (pe_unwinder(runtime) && name=="_Unwind_Resume") ||
                         ((vc || dll=="msvcrt.dll") && name=="_CxxThrowException") ||
                         (stl && (name=="?_Xbad_alloc@std@@YAXXZ" || name=="?_Xbad_function_call@std@@YAXXZ" ||
                                  name=="?_Xinvalid_argument@std@@YAXPEBD@Z" || name=="?_Xlength_error@std@@YAXPEBD@Z" ||
                                  name=="?_Xout_of_range@std@@YAXPEBD@Z" || name=="?_Xoverflow_error@std@@YAXPEBD@Z" ||
                                  name=="?_Xruntime_error@std@@YAXPEBD@Z")))
                    exit_slots.unwinds.push_back(range.first+8*i);
            }
        }
        std::sort(exit_slots.exits.begin(),exit_slots.exits.end());
        std::sort(exit_slots.unwinds.begin(),exit_slots.unwinds.end());
        std::sort(exit_slots.raises.begin(),exit_slots.raises.end());
        std::sort(exit_slots.setjmps.begin(),exit_slots.setjmps.end());
    });
    return exit_slots;
}

static std::string target_label(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                const ZydisDecodedOperand &operand,ImportView view,bool repeated) {
    if ((ins.mnemonic!=ZYDIS_MNEMONIC_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_JMP) ||
        operand.type!=ZYDIS_OPERAND_TYPE_MEMORY || operand.size!=64 || operand.mem.base!=ZYDIS_REGISTER_RIP ||
        operand.mem.segment==ZYDIS_REGISTER_FS || operand.mem.segment==ZYDIS_REGISTER_GS ||
        operand.mem.index!=ZYDIS_REGISTER_NONE) return {};
    ZyanU64 va;
    if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins,&operand,image.pe.image_base+ip,&va))) return {};
    const auto slot=image.from_va(va);
    return slot ? slot_label(image,*slot,view,repeated) : std::string{};
}

std::string import_target(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                          const ZydisDecodedOperand &operand,bool compact,bool repeated) {
    return target_label(image,ip,ins,operand,compact ? ImportView::Slot : ImportView::Raw,repeated);
}

static std::string thunk_label(const Image &image,std::uint32_t ip,ImportView view,bool repeated) {
    if (!image.has_imports()) return {};
    const auto entry=ip;
    auto bytes=image.at(ip,true);
    if (bytes.size()>=4 && !std::memcmp(bytes.data(),"\xf3\x0f\x1e\xfa",4)) {
        ip+=4;
        bytes=image.at(ip,true);
    }
    if (bytes.empty() || (bytes[0]!=0xff && bytes[0]!=0xf2 && bytes[0]!=0x3e && (bytes[0]&0xf0)!=0x40)) return {};
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(bytes,ins,ops) || ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible!=1) return {};
    if (view==ImportView::Contract && (!image.readonly_section(entry,ip-entry+ins.length,true) ||
        !image.loader_unchanged(entry,ip-entry+ins.length))) return {};
    return target_label(image,ip,ins,ops[0],view,repeated);
}

std::string import_thunk_name(const Image &image,std::uint32_t ip,bool compact,bool repeated) {
    return thunk_label(image,ip,compact ? ImportView::Thunk : ImportView::Raw,repeated);
}

bool ordinary_import_slot(const Image &image,std::uint32_t slot) {
    return image.import_directory.present && image.readonly_section(slot,8) &&
           !slot_label(image,slot,ImportView::Exit,false).empty();
}

bool ordinary_import_transfer(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                              const ZydisDecodedOperand &operand) {
    return image.import_directory.present &&
           !target_label(image,ip,ins,operand,ImportView::Exit,false).empty();
}

bool ordinary_import_thunk(const Image &image,std::uint32_t target) {
    return image.import_directory.present && !thunk_label(image,target,ImportView::Exit,false).empty();
}

std::string ordinary_import_target_name(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                        const ZydisDecodedOperand &operand) {
    if (!image.import_directory.present) return {};
    if (!image.readonly_section(ip,ins.length,true) || !image.loader_unchanged(ip,ins.length)) return {};
    return target_label(image,ip,ins,operand,ImportView::Contract,false);
}

std::string ordinary_import_thunk_name(const Image &image,std::uint32_t target) {
    if (!image.import_directory.present) return {};
    return thunk_label(image,target,ImportView::Contract,false);
}
bool Image::loader_unchanged(std::uint32_t slot,unsigned width) const {
    if (is_elf()) return elf_unrelocated(*this,slot,width);
    const auto &directory=xref_dirs.iat;
    if (directory.present && std::uint64_t(slot)<std::uint64_t(directory.rva)+directory.size &&
        std::uint64_t(slot)+width>directory.rva) return false;
    const auto &security=guard_slots();
    for (auto address:{security.check,security.dispatch})
        if (address && std::uint64_t(slot)<std::uint64_t(address)+8 &&
            std::uint64_t(address)<std::uint64_t(slot)+width) return false;
    if (!import_directory.rva && !import_directory.size &&
        !xref_dirs.delay_imports.rva && !xref_dirs.delay_imports.size) return true;
    std::call_once(loader_once,[&] {
        auto import_slots=[&](const PeDirectoryInfo &dir, bool delay, std::size_t &budget) {
            if (!dir.rva && !dir.size) return true;
            auto bytes = at(dir.rva);
            bytes = bytes.first(std::min<std::size_t>(dir.size, bytes.size()));
            const unsigned stride = delay ? 32 : 20;
            for (; bytes.size() >= stride && loader_slots.size() < 8192; bytes = bytes.subspan(stride)) {
                const auto *p = bytes.data();
                if (std::all_of(p, p + stride, [](auto b) { return b == 0; })) return true;
                if (delay && integer<std::uint32_t>(p) != 1) return false;
                const auto iat = integer<std::uint32_t>(p + (delay ? 12 : 16));
                const auto names = integer<std::uint32_t>(p + (delay ? 16 : 0));
                if (!iat) return false;
                const auto thunks = at(names ? names : iat);
                const auto bound = std::min(budget, thunks.size() / 8);
                std::size_t n = 0;
                while (n < bound && integer<std::uint64_t>(thunks.data() + n * 8)) ++n;
                if (n == bound) return false;
                budget -= n + 1;
                loader_slots.push_back({iat, iat + (n + 1) * UINT64_C(8)});
            }
            return false;
        };
        std::size_t budget = 262144;
        if (!import_slots(import_directory, false, budget) ||
            !import_slots(xref_dirs.delay_imports, true, budget)) return;
        std::sort(loader_slots.begin(),loader_slots.end(),[](auto a,auto b){return a.begin<b.begin;});
        for (std::size_t i=1;i<loader_slots.size();++i)
            if (loader_slots[i-1].end>loader_slots[i].begin) return;
        loader_valid=true;
    });
    if (!loader_valid) return false;
    const auto it=std::lower_bound(loader_slots.begin(),loader_slots.end(),slot,
                                   [](const auto &r,auto begin){return r.end<=begin;});
    return it==loader_slots.end() || std::uint64_t(slot)+width<=it->begin;
}

} // namespace dfa::native
