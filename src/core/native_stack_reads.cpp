#include "native_abi_frame.hpp"
#include "native_abi_inputs.hpp"
#include "native_abi_body.hpp"
#include "native_abi_scalar.hpp"
#include "native_liveness.hpp"
#include "native_known_query.hpp"
#include "native_stack_reads.hpp"
#include "native_stack_calls.hpp"
#include "native_switch.hpp"
#include "native_stack_mask.hpp"
#include "native_stack_scalars.hpp"
#include "native_winapi.hpp"
#include "native_call_path.hpp"
#include "native_entry_reads.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include "native_local.hpp"
#include "native_noreturn.hpp"
#include "native_pe_runtime.hpp"
#include "native_register_ssa.hpp"
#include "native_xref_decode.hpp"
#include "native_conditions.hpp"
#include <cstring>
#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <map>
#include <vector>

namespace dfa::native {
void WinImportRegisters::merge(const WinImportRegisters &other) {
    for (auto bits=live;bits;bits&=bits-1) {
        const auto id=std::countr_zero(bits);
        if (slots[id]!=other.slots[id]) {
            live&=~(1u<<id);
            slots[id]=0;
        }
    }
}
void WinImportRegisters::call(bool fixed) {
    if (!live) return;
    // Only an established ordinary call can preserve a nonvolatile
    // register here. No import survives an unknown provider or ABI.
    const auto clear=fixed ? live&win64_abi.volatile_gpr : live;
    for (auto bits=clear;bits;bits&=bits-1) slots[std::countr_zero(bits)]=0;
    live&=~clear;
}
void WinImportRegisters::step(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                              const ZydisDecodedOperand *v) {
    const bool move=ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
        v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==64 && v[1].size==64 &&
        v[0].actions==ZYDIS_OPERAND_ACTION_WRITE && v[1].actions==ZYDIS_OPERAND_ACTION_READ;
    if (!live && !move) return;
    const auto dest=move ? gpr_number(v[0].reg.value) : -1;
    std::uint32_t slot=0;
    if (dest>=0 && dest!=4) {
        if (v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto from=gpr_number(v[1].reg.value);
            if (from>=0) slot=slots[from];
        } else if (v[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 &&
                   v[1].mem.base==ZYDIS_REGISTER_RIP && v[1].mem.index==ZYDIS_REGISTER_NONE &&
                   !(ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) &&
                   image.import_directory.present && !image.sysv_abi()) {
            const auto address=std::int64_t(ip)+ins.length+v[1].mem.disp.value;
            if (address>0 && address<=UINT32_MAX &&
                ordinary_import_slot(image,static_cast<std::uint32_t>(address)) &&
                image.readonly_section(ip,ins.length,true) && image.loader_unchanged(ip,ins.length))
                slot=static_cast<std::uint32_t>(address);
        }
    }
    // Invalidate partial, conditional and implicit writes as well as
    // full assignments. XCHG and address arithmetic do not relay slots.
    for (unsigned i=0;live && i<ins.operand_count;++i) {
        if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto id=gpr_number(v[i].reg.value);
        if (id<0) continue;
        slots[id]=0;
        live&=~(1u<<id);
    }
    if (slot) {
        slots[dest]=slot;
        live|=1u<<dest;
    }
}
std::string WinImportRegisters::name(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                      const ZydisDecodedOperand &target) const {
    if (!live || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible!=1 ||
        target.type!=ZYDIS_OPERAND_TYPE_REGISTER || target.size!=64 ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return {};
    const auto id=gpr_number(target.reg.value);
    if (id<0 || !slots[id] || !image.readonly_section(ip,ins.length,true) ||
        !image.loader_unchanged(ip,ins.length)) return {};
    return image.import_slot_name(slots[id]);
}

// A small, immutable description of the incoming bytes still
// present at direct calls. Each row belongs to the child's physical
// ordinal, each column to the original input. No caller address,
// literal, guessed count or pointer to a temporary CFG is retained.
struct WinReadLinks {
    using Integers=std::array<std::array<std::uint8_t,4>,4>;
    struct Edge {
        std::uint32_t target=0;
        // A single fall-through site for a possible XMM0 return.
        // Several sites cannot corroborate each other's result.
        std::uint32_t next=0;
        std::uint8_t possible=0;
        std::uint8_t fragmented=0;
        // Every transfer of XMM0 to this child also submits the
        // address of a private local at the first integer ordinal.
        bool private_first=true;
        // At least one intact register path, independently of the
        // all-predecessor masks below. Never use it for absence.
        bool intact_copy=false;
        Integers integer{};
        std::array<std::uint8_t,4> whole{15,15,15,15},low{15,15,15,15};
        std::array<std::array<std::uint16_t,4>,4> vector{};
        std::array<std::uint32_t,4> scalar_slots{};
        // Outgoing stack positions with an intact incoming GPR on
        // at least one path. This is positive evidence only.
        std::array<std::uint16_t,4> integer_slots{};
        // A literal format belongs to one call, never to the
        // callee. Conflicting sites cannot share that evidence.
        std::uint32_t first_word_site=0;
        std::array<std::uint16_t,4> addressed{};
        // An incoming dword held in a nonvolatile register while
        // this ordinal carries the address of a pristine stack input.
        std::array<std::uint16_t,4> resubmitted{};
        std::uint32_t address_site=0;
        bool ordered(unsigned i,unsigned mask) const {
            const auto &v=vector[i];
            return mask==1 || (mask==3 && !(fragmented&(1u<<i)) &&
                   !(v[0]&0xeeeeu) && 2u*v[0]==v[1]);
        }
        unsigned scalar_origin(unsigned i,unsigned mask) const {
            const auto low=vector[i][0];
            if (!(low&0x1111u) || !std::has_single_bit(low) || !ordered(i,mask)) return 4;
            return std::countr_zero(low)/4;
        }
    };
    std::uint32_t owner=0;
    // Only whole XMM0 transfers, including an independent memory
    // load and a store to the current frame. No scalar use or tail.
    bool frame_vector=false;
    // Nonzero only for the explicitly checked physical input.
    std::uint8_t relay=0,stack_relays=0;
    std::vector<Edge> edges;
};

static unsigned format_read(const Image &,std::uint32_t,unsigned,const FunctionCFG &,
                            std::uint32_t,std::uint32_t,unsigned &,bool);

namespace {
using Byte=std::uint8_t;
using U32=std::uint32_t;
using Operand=ZydisDecodedOperand;
using Ins=ZydisDecodedInstruction;

constexpr int none=INT_MIN,unknown=INT_MIN+1;
constexpr int span=1<<25;
constexpr int base_slot=win64_abi.entry_stack();
constexpr int end_slot=base_slot+8*static_cast<int>(WinStackWidths{}.size());
// At a table join the value can be a private address on one
// edge and unrelated to this frame on another. It cannot denote
// an incoming slot. Address arithmetic must still lose precision.
constexpr int private_mix=INT_MIN+2;

int plus(int value,std::int64_t displacement) {
    if (value==none || value==unknown) return value;
    if (value==private_mix) return unknown;
    if (displacement < -span || displacement>span || value+displacement < -span || value+displacement>span)
        return unknown;
    return value+static_cast<int>(displacement);
}

// A word or a dword move may just transport the live low byte.
// Keep the source slots of each register lane until an actual use.
// Unlike entry liveness this is a may-set: any use on any arm has
// to fit in the caller's submission. AH is distinct from AL.
struct Copies {
    static_assert(WinStackWidths{}.size()<=16);
    static constexpr Byte lane[]={1,2,12,240};
    // Bits 0..15 track stack slots, bits 16..19 incoming GPRs.
    // The same copy, merge and partial-kill rules apply to both.
    std::array<U32,4> source{};
    // Unlike the per-byte union this is a must fact. Only an intact
    // register move can transport the original full pointer, and
    // every predecessor must agree on the same ordinal.
    Byte full=0,low=0,saved_in=0;
    // Track one complete path for the selected ordinal (normally RCX).
    // Captured refers to one intact, aligned dword/qword load. A
    // partial kill, conditional overwrite or disagreeing predecessor
    // cannot be combined with a surviving half from another path.
    bool intact_copy:1=false,captured:1=false;
    bool operator==(const Copies &) const = default;
    void join(const Copies &other) {
        captured&=other.captured && source==other.source;
        for (unsigned i=0;i<source.size();++i) source[i]|=other.source[i];
        full&=other.full;
        intact_copy|=other.intact_copy;
        low&=other.low;
        if (!low || saved_in!=other.saved_in) saved_in=0;
    }
    void kill(unsigned mask) {
        if (mask) {full=0;intact_copy=false;}
        if (mask&15) low=saved_in=0;
        for (unsigned i=0;i<source.size();++i) if ((lane[i]&mask) && source[i]) {
            captured=false;
            source[i]=0;
        }
    }
    void load(unsigned slot,unsigned mask,bool original=false) {
        captured=original && slot<16 && (mask==15 || mask==255);
        full=low=saved_in=0;
        intact_copy=false;
        for (unsigned i=0;i<source.size();++i)
            if (lane[i]&mask) source[i]=1u<<slot;
    }
    void consume(WinEntryReads &reads,unsigned mask,bool direct=true,bool local=false) const {
        if (captured && direct && local && (source.front()&65535u)) {
            const Byte whole=source.back() ? 255 : 15;
            if ((mask&whole)==whole) reads.local_stack[std::countr_zero(source.front())]|=whole;
        }
        for (unsigned i=0;i<source.size();++i) {
            if (!(lane[i]&mask)) continue;
            for (auto m=source[i]&65535u;m;m&=m-1)
                reads.needed[std::countr_zero(m)]|=lane[i];
            if (direct) for (auto m=source[i]>>16;m;m&=m-1)
                reads.demanded[std::countr_zero(m)]|=static_cast<Byte>(lane[i]&mask);
        }
    }
};

// TEST and AND with an immediate cannot expose the masked-out bits,
// even through their flags. Treat all other arithmetic at its actual
// width. A mask in a high lane alone is not a low argument.
unsigned tested_bytes(const Ins &ins,const Operand *v) {
    if (ins.operand_count_visible!=2 || v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_TEST && ins.mnemonic!=ZYDIS_MNEMONIC_AND)) return 255;
    const auto bits=v[1].imm.value.u;
    unsigned mask=0;
    for (unsigned i=0;i<8;++i)
        if ((bits>>(8*i))&255u) mask|=1u<<i;
    return mask;
}

// The generic input walk is intentionally concerned with many other
// properties (returns, helpers, alias escape and typing). This smaller
// projection needs only a witness of the original bytes reaching a
// machine read. An address computation alone cannot be that witness.
// Sixteen incoming dwords, four in each possible Win64 vector
// argument. Preserve their exact source coordinates across copies,
// masks, shuffles and register changes. A MOVAPS alone supplies no
// evidence that the upper elements are part of the parameter.
struct VectorOrigins {
    using Row=std::array<std::uint16_t,4>;
    std::array<Row,16> regs{};
    // A possible read survives a join by union. It cannot on its
    // own prove a low-lane copy into a spill or a stack submission.
    // Keep each dword whose provenance differs across predecessors.
    std::array<Byte,16> mixed{};
    // Each return alternative is an original register (low four
    // bits), a scalar load or computation, or an unknown value.
    // Merge by union. Unknown and mixed precisions survive joins.
    enum : Byte { Single=16,Double=32,Arithmetic=64,Unknown=128 };
    std::array<Byte,16> kinds{};
    bool operator==(const VectorOrigins &) const = default;

    void start(bool classify) {
        if (classify) {
            kinds.fill(Unknown);
            for (unsigned i=0;i<4;++i) kinds[i]=static_cast<Byte>(1u<<i);
        }
        for (unsigned i=0;i<4;++i)
            for (unsigned k=0;k<4;++k)
                regs[i][k]=static_cast<std::uint16_t>(1u<<(4*i+k));
    }
    void join(const VectorOrigins &other) {
        if (kinds[0]) for (unsigned i=0;i<kinds.size();++i) kinds[i]|=other.kinds[i];
        for (unsigned i=0;i<regs.size();++i) {
            mixed[i]|=other.mixed[i];
            for (unsigned k=0;k<4;++k) {
                if (regs[i][k]!=other.regs[i][k]) mixed[i]|=static_cast<Byte>(1u<<k);
                regs[i][k]|=other.regs[i][k];
            }
        }
    }
    unsigned pending_saves() const {
        unsigned pending=0;
        for (unsigned i=6;i<regs.size();++i)
            if (read(regs[i],15) || (kinds[i] && kinds[i]!=Unknown)) pending|=1u<<i;
        return pending;
    }
    void call(unsigned saved) {
        const bool classify=kinds[0]!=0;
        for (unsigned i=0;i<regs.size();++i) if (!(saved&(1u<<i))) {
            regs[i]={};
            mixed[i]=0;
            if (classify) kinds[i]=Unknown;
        }
    }

    static unsigned read(const Row &r,unsigned mask) {
        unsigned lanes=0;
        for (auto k=mask&15;k;k&=k-1) lanes|=r[std::countr_zero(k)];
        return lanes;
    }
    static void use(WinEntryReads &out,unsigned sources,unsigned precision) {
        for (unsigned i=0;sources;++i,sources>>=4) {
            const auto lanes=static_cast<Byte>(sources&15);
            out.consumed[i]|=lanes;
            if ((precision==32 && lanes==1) || (precision==64 && lanes==3))
                out.numeric[i]|=static_cast<Byte>(precision/32);
        }
    }
    void use_operand(WinEntryReads &out,unsigned id,unsigned lanes,unsigned precision) const {
        // Two different operands can carry different halves of
        // one input register. Only an ordered pair at one numeric
        // source establishes a scalar double.
        const auto &r=regs[id];
        if (precision==64 && (lanes!=3 || (mixed[id]&3) || (r[0]&0xeeeeu) ||
            2u*r[0]!=r[1])) precision=0;
        if (precision==32 && lanes!=1) precision=0;
        use(out,read(r,lanes),precision);
    }
    unsigned scalar_origin(unsigned id,unsigned width) const {
        if (mixed[id]&(width==64 ? 3u : 1u)) return 0;
        const auto &r=regs[id];
        const unsigned from=r[0];
        if (!std::has_single_bit(from) || !(from&0x1111u) ||
            (width==64 && r[1]!=2u*from)) return 0;
        return from;
    }

    Byte result_kind(const Ins &ins,const Operand *v) const {
        if (ZydisRegisterGetClass(v[0].reg.value)!=ZYDIS_REGCLASS_XMM ||
            (v[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return Unknown;
        if (ins.operand_count_visible==2 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].size==128 && v[1].size==128 && xmm_full_copy(ins)) {
            const auto from=xmm_id(v[1].reg.value);
            if (from>=0 && from<16) return kinds[from];
        }
        const auto bits=xmm_scalar_result_bits(ins);
        if (!bits || (v[0].size!=128 && v[0].size!=bits) ||
            !xmm_argument_write(ins,xmm_write(ins,v,bits==32 ? 1u : 3u),bits,true))
            return Unknown;
        const auto width=bits==32 ? Single : Double;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_VMOVSS:
        case ZYDIS_MNEMONIC_MOVSD: case ZYDIS_MNEMONIC_VMOVSD:
            return xmm_load_copy(ins,v) ? width : Unknown;
        default: return static_cast<Byte>(width|Arithmetic);
        }
    }

    void step(WinEntryReads &out,const Ins &ins,const Operand *v) {
        const auto n=ins.operand_count_visible;
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) {
            call(0);
            return;
        }
        if (kinds[0]) {
            for (unsigned i=n ? 1 : 0;i<ins.operand_count;++i) {
                if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (const auto x=xmm_id(v[i].reg.value);x>=0 && x<16) kinds[x]=Unknown;
            }
        }
        if (!n) return;
        const auto dst=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ? xmm_id(v[0].reg.value) : -1;
        const bool write=dst>=0 && dst<16;
        if (write && kinds[0]) kinds[dst]=result_kind(ins,v);
        bool active=false;
        for (unsigned i=0;i<n;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
            const auto x=xmm_id(v[i].reg.value);
            if (x>=0 && x<16 && read(regs[x],15)) {active=true;break;}
        }
        if (!active) {
            if (write) {
                // A legacy scalar write can leave the upper lanes
                // intact even when the destination is write-only.
                auto &old=regs[dst];
                if (read(old,15)) {
                    const auto effect=xmm_write(ins,v,15);
                    if (effect.known && !effect.masked) {
                        mixed[dst]&=static_cast<Byte>(~effect.affected);
                        for (unsigned k=0;k<4;++k)
                            if (effect.affected&(1u<<k)) old[k]=0;
                    } else {
                        use(out,read(old,15),0);
                        old={};
                        mixed[dst]=0;
                    }
                }
            }
            return;
        }
        const auto precision=xmm_numeric_source_bits(ins);
        const auto all=write ? xmm_write(ins,v,15) : XmmWrite{};
        if (!write || !all.known || all.masked || ins.avx.vector_length>128) {
            for (unsigned i=0;i<n;++i) {
                const auto &a=v[i];
                if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
                const auto x=xmm_id(a.reg.value);
                if (x<0 || x>=16) continue;
                const auto mask=write ? 15u : xmm_use_lanes(ins,v,x);
                use_operand(out,x,mask,write ? 0 : precision);
            }
            if (write) { regs[dst]={}; mixed[dst]=0; }
            return;
        }
        const auto m=ins.mnemonic;
        const bool copy=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
            m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
            xmm_lane_transfer(ins,v,0,0).has_value();
        const auto result=xmm_scalar_result_bits(ins);
        Row row=regs[dst];
        auto uncertain=mixed[dst];
        std::array<unsigned,ZYDIS_MAX_OPERAND_COUNT_VISIBLE> consumed{};
        for (unsigned lane=0;lane<4;++lane) {
            const auto bit=1u<<lane;
            if (!(all.affected&bit)) continue;
            const auto one=xmm_write(ins,v,bit);
            unsigned inputs=0;
            const bool transfer=copy || (result && lane>=result/32);
            uncertain&=static_cast<Byte>(~bit);
            for (unsigned i=0;i<n;++i) {
                if (!one.inputs[i] || v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto x=xmm_id(v[i].reg.value);
                if (x<0 || x>=16) continue;
                inputs|=read(regs[x],one.inputs[i]);
                if (!transfer) consumed[i]|=one.inputs[i];
                else if (mixed[x]&one.inputs[i]) uncertain|=static_cast<Byte>(bit);
            }
            // VEX scalar forms copy the unused upper lanes from
            // a different operand, without computing on those lanes.
            row[lane]=transfer ? static_cast<std::uint16_t>(inputs) : 0;
        }
        for (unsigned i=0;i<n;++i) if (consumed[i])
            use_operand(out,xmm_id(v[i].reg.value),consumed[i],precision);
        mixed[dst]=uncertain;
        regs[dst]=row;
    }
};

struct Entry {
    std::optional<U32> repetitions;
    bool clear_direction=true;
    EntryReads::Live live;
    WinVectorInputs extra_xmm=WinVectorInputs::entry();
    VectorOrigins lanes;
    WinStackWidths bytes{};
    std::array<Copies,16> copies{};
    std::array<int,16> relative{};
    // Only a requested byte-extent proof materializes pointer spills.
    using Spills=std::vector<std::pair<int,int>>;
    Spills pointers;
    // A private nonvolatile save is a protected word, not a
    // transfer of its pointer to the next call.
    Spills pushed;
    unsigned changed=0;
    bool excludes_spills(int first,int end,unsigned &work) const {
        for (const auto &[slot,value]:pointers) {
            if (!work) return false;
            --work;
            if (first<slot+8 && end>slot) return false;
        }
        return true;
    }
    unsigned pending_results=0;
    // Exact entry pointers staged in volatile scratch registers.
    // A low nibble is a candidate before a direct call. The upper
    // nibble is a value proven unchanged by that one physical leaf.
    // Neither proves an argument until we see a real dereference.
    static constexpr int scratch_ids[]={0,10,11};
    std::array<Byte,3> staged_pointer{};
    // These bits mean the entry bytes have been killed on every
    // predecessor, not that we still know the stored values. Escapes
    // and clobbers cannot resurrect an incoming home-space read.
    U32 home=0;
    // Actual writes since the last CALL, relative to current RSP.
    // A frame large enough to hold the bytes does not supply them.
    StackMask outgoing;
    int fill_first=0,fill_end=0;  // repeated local initialization, never a submission
    // A whole incoming low lane copied to an outgoing stack position.
    // One plus the slot index, with the upper 16 indices for doubles.
    std::array<Byte,4> scalar_submission{},integer_submission{};
    StackScalars::Local stack_values;
    void reset_outgoing() {
        outgoing={};
        fill_first=fill_end=0;
        scalar_submission={};
        integer_submission={};
    }
    std::array<Copies,4> saved{};
    std::array<Byte,4> saved_alias{};
    std::array<Byte,4> restored{};
    // Before the first call a compiler can save an incoming register
    // in its private frame instead of its home. Keep one exact copy
    // per source, only until a possible alias, a clobber or a release.
    struct FrameCopy {
        int pos=none;
        Byte mask=0;
        bool operator==(const FrameCopy &) const = default;
    };
    std::array<FrameCopy,4> frame{};
    // Low scalar lanes saved into one exact home or private cell.
    // A MOVSS/MOVSD spill is not evidence of arithmetic precision.
    std::array<FrameCopy,4> scalar_saves{};
    bool frame_exposed=false;
    void expose_frame() {
        frame={};
        for (auto &copy:scalar_saves) if (copy.pos<0) copy={};
        frame_exposed=true;
    }
    void release_frame() {
        reset_outgoing();
        for (auto &copy:frame) if (copy.pos<relative[4]) copy={};
        for (auto &copy:scalar_saves) if (copy.pos<relative[4]) copy={};
    }
    void invalidate_saves() {
        saved={};
        saved_alias={};
        scalar_saves={};
    }
    int scratch=none;
    Byte scratch_live=0;
    U32 allocation=0; // valid only for the SUB just after a checked probe
    unsigned scalar=0; // definitely narrow or independent of a result pointer
    Byte accumulator=0;
    unsigned allocator=0; // exact copies of an allocator return
    WinImportRegisters imports;
    std::array<Byte,16> result_alias{};
    Byte modified=0,prior_contents=0;
    unsigned intact=(1u<<1)|(1u<<2)|(1u<<8)|(1u<<9);
    unsigned image_loads=0;
    // A definite transport requires agreement on every predecessor.
    // A real dereference can instead be witnessed by one unchanged
    // path from the entry. Never use this bit to authorize a relay.
    bool original_first=true;
    void invalidate(unsigned mask=UINT32_MAX) {
        intact&=~mask;
        if (mask&(1u<<EntryReads::win[0])) original_first=false;
    }
    bool pristine=true;
    // Actual whole stores of each unmodified register into its
    // own home, relative to this entry (including a direct tail).
    Byte homed=0;
    // A path without an intervening CALL or possible stack write
    // can witness a use. Only pristine can authorize a definite copy.
    // Keep the same stack selector through successive dispatches.
    // An earlier explicit test of that input can exclude an arm.
    unsigned table_inputs=0,table_regs=0;
    // A local REP can destroy saved copies without touching any
    // incoming byte. This extra check belongs to the index retry.
    enum : Byte { Private=1,Other=2,Split=4 };
    Byte writes=0;
    void uncertain_write(bool local=false) {
        pristine=false;
        homed=0;
        table_inputs=table_regs=0;
        if (!local && writes) writes=Other;
    }
    void test_input(unsigned slots) {
        if (slots&table_inputs) {
            table_inputs&=~slots;
            table_regs=0;
        }
    }
    // Existential path facts. A witness must keep the receiver test
    // and the absence of a result definition on the very same path.
    enum : Byte { Clean=1,Tested=2 };
    Byte receiver_exit=0;
    U32 address_call=0,return_call=0;
    bool escaped=false,nonhome_escape=false,before_self=true;
    bool initialized_home(int pos) const {
        return pos>=8 && pos<base_slot && !(pos%8) && ((home>>(pos-8))&255)==255;
    }
    void capture(int pos) {
        if (pos!=unknown && pos<8) return;
        escaped=true;
        nonhome_escape|=pos==unknown || pos>=base_slot;
    }
    bool operator==(const Entry &) const = default;

    void track(const Ins &ins,const Operand *v) {
        if (const auto f=ins.cpu_flags) {
            if ((f->modified|f->set_1|f->undefined)&ZYDIS_CPUFLAG_DF) clear_direction=false;
            else if (f->set_0&ZYDIS_CPUFLAG_DF) clear_direction=true;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(v[i].reg.value)!=1 ||
                !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto literal=direct_gpr_literal(ins,v);
            if (!i && literal && *literal<=UINT32_MAX) repetitions=static_cast<U32>(*literal);
            else repetitions.reset();
        }
    }

    static int merged_address(int a,int b,bool partition) {
        if (a==b) return a;
        return partition && a<0 && b<0 && a!=unknown && b!=unknown ? private_mix : unknown;
    }
    void join(const Entry &other,Byte &unverified,bool partition) {
        if (repetitions!=other.repetitions) repetitions.reset();
        clear_direction&=other.clear_direction;
        live.merge(other.live);
        extra_xmm.join(other.extra_xmm);
        lanes.join(other.lanes);
        for (unsigned i=0;i<staged_pointer.size();++i)
            staged_pointer[i]&=other.staged_pointer[i];
        for (unsigned i=0;i<bytes.size();++i) bytes[i]|=other.bytes[i];
        for (unsigned i=0;i<relative.size();++i)
            relative[i]=merged_address(relative[i],other.relative[i],partition && i!=4);
        for (unsigned i=0;i<result_alias.size();++i) {
            unverified|=static_cast<Byte>(result_alias[i]^other.result_alias[i]);
            result_alias[i]&=other.result_alias[i];
            copies[i].join(other.copies[i]);
        }
        modified&=other.modified;
        prior_contents|=other.prior_contents;
        intact&=other.intact;
        image_loads&=other.image_loads;
        original_first|=other.original_first;
        pristine&=other.pristine;
        pending_results|=other.pending_results;
        changed|=other.changed;
        table_inputs|=other.table_inputs;
        table_regs|=other.table_regs;
        writes|=other.writes;
        receiver_exit|=other.receiver_exit;
        if (address_call!=other.address_call) address_call=0;
        if (return_call!=other.return_call) return_call=0;
        home&=other.home;
        homed&=other.homed;
        outgoing&=other.outgoing;
        fill_first=std::max(fill_first,other.fill_first);
        fill_end=std::min(fill_end,other.fill_end);
        stack_values.intersect(other.stack_values);
        for (unsigned i=0;i<scalar_submission.size();++i)
            if (scalar_submission[i]!=other.scalar_submission[i]) scalar_submission[i]=0;
        for (unsigned i=0;i<integer_submission.size();++i)
            if (integer_submission[i]!=other.integer_submission[i]) integer_submission[i]=0;
        for (unsigned i=0;i<saved.size();++i) {
            saved[i].join(other.saved[i]);
            unverified|=static_cast<Byte>(saved_alias[i]^other.saved_alias[i]);
            saved_alias[i]&=other.saved_alias[i];
            restored[i]&=other.restored[i];
            if (frame[i]!=other.frame[i]) frame[i]={};
            if (scalar_saves[i]!=other.scalar_saves[i]) scalar_saves[i]={};
        }
        if (other.frame_exposed || relative[4]==unknown) expose_frame();
        if (scratch!=other.scratch && other.scratch_live)
            scratch=scratch_live ? unknown : other.scratch;
        scratch_live|=other.scratch_live;
        if (allocation!=other.allocation) allocation=0;
        scalar&=other.scalar;
        accumulator&=other.accumulator;
        allocator&=other.allocator;
        imports.merge(other.imports);
        escaped|=other.escaped;
        nonhome_escape|=other.nonhome_escape;
        before_self|=other.before_self;
    }
    int address(const Ins &ins,const Operand &v) const {
        const auto &m=v.mem;
        if (m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS) return none;
        const auto id=gpr_number(m.base);
        const auto index=gpr_number(m.index);
        if (index>=0 && relative[index]!=none) {
            if (m.base==ZYDIS_REGISTER_NONE && m.scale==1 && ins.address_width==64)
                return plus(relative[index],m.disp.value);
            return unknown;
        }
        if (id<0 || relative[id]==none) return none;
        if (m.index!=ZYDIS_REGISTER_NONE || ins.address_width!=64) return unknown;
        return plus(relative[id],m.disp.value);
    }
    Byte through() const {
        unsigned pending=0;
        for (unsigned i=0;i<4;++i) {
            for (auto origin:copies[EntryReads::win[i]].source) pending|=origin>>16;
            for (auto origin:lanes.regs[i]) {
                for (unsigned j=0;origin;++j,origin>>=4)
                    if (origin&15) pending|=16u<<j;
            }
        }
        return static_cast<Byte>(pending);
    }
    void call(bool trusted,bool allocates,unsigned preserved,bool followed,bool private_path) {
        image_loads=0;
        reset_outgoing();
        stack_values={};
        imports.call(trusted);
        repetitions.reset();
        clear_direction&=trusted;
        if (private_path) {
            // The checked import has no stack inputs and never
            // received a frame address on this path.
            for (auto &copy:frame)
                if (copy.pos<relative[4]+int(win64_abi.shadow)) copy={};
            scalar_saves={};
        } else expose_frame();
        invalidate();
        uncertain_write();
        restored={};
        if (trusted) address_call=0;
        if (address_call) for (auto m=win64_abi.preserved_gpr();m;m&=m-1) {
            const auto id=std::countr_zero(m);
            if (copies[id].low) copies[id].saved_in=static_cast<Byte>(id+1);
        }
        constexpr unsigned clobber=win64_abi.volatile_gpr;
        for (auto m=clobber;m;m&=m-1) {
            const auto i=std::countr_zero(m);
            if (!followed && i!=0 && i!=10 && i!=11) capture(relative[i]);
            relative[i]=none;
            result_alias[i]=0;
            copies[i]={};
        }
        if (escaped || relative[4]>-base_slot || relative[4]==unknown) {
            bytes={};
            invalidate_saves();
        }
        live={};
        extra_xmm={};
        lanes.call(preserved);
        scalar&=~clobber;
        accumulator=0;
        allocator=(trusted ? allocator&~clobber : 0u)|unsigned(allocates);
    }
};

std::optional<U32> audit_end(const Image &image,U32 target,bool &plain) {
    const auto piece=image.runtime_piece(target);
    if (!piece || !piece->win64_unwind || piece->entry!=target || piece->begin!=target ||
        piece->end!=piece->entry_end || piece->end<=target) return {};
    // Work is charged on decoded instructions. A branch into a
    // distant epilogue need not walk all the bytes in between.
    const auto size=std::min<U32>(piece->end-target,65536);
    if (!image.readonly_section(target,size,true) || !image.contiguous_code(target,size) ||
        !image.loader_unchanged(target,size)) return {};
    plain=target+size==piece->end && !piece->handler_flags && !piece->handler && !piece->handler_data;
    return target+size;
}

// Temporary below the return address. Keep this out of ordinary
// CFG joins: on a known path each byte read corresponds to a
// particular surviving write. Partial overwrites drop the copy.
struct PrivateCopies {
    struct Spill {
        int start=0,end=0;
        Copies bytes;
    };
    std::array<Spill,12> slots{};
    void visit(WinEntryReads &out,const Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos) {
        const auto &v=ops[op];
        if (pos>=0 || pos==unknown || pos==none || !v.size || (v.size&7)) return;
        const auto end=pos+int(v.size/8);
        if (end>0) return;
        const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
        const bool load=(v.actions&ZYDIS_OPERAND_ACTION_READ) && (op || !fixed_memory_assignment(ins,ops));
        Spill *open=nullptr;
        for (auto &slot:slots) {
            if (slot.start<slot.end && pos<slot.end && end>slot.start) {
                if (load && pos>=slot.start && end<=slot.end) {
                    const auto bytes=(1u<<unsigned(end-slot.start))-(1u<<unsigned(pos-slot.start));
                    slot.bytes.consume(out,bytes);
                }
                if (write) slot={};
            }
            if (!open && slot.start==slot.end) open=&slot;
        }
        if (!open || op || v.size>64 || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 ||
            ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || fixed_width::byte_shift(ops[1].reg.value)) return;
        const auto from=gpr_number(ops[1].reg.value);
        if (from>=0) *open={pos,end,s.copies[from]};
    }
};

// Transfer validation is shared by caller and callee projections.
// A name alone, an entry point, a local jump within the caller or an
// image where the loader slot can be overwritten is insufficient.
std::string ordinary_call(const Image &image,U32 ip,const Ins &ins,const Operand *v,
                          U32 first=0,U32 end=0) {
    if (!image.import_directory.present || image.sysv_abi() || ins.operand_count_visible!=1 ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
    if (v[0].type==ZYDIS_OPERAND_TYPE_MEMORY)
        return ordinary_import_target_name(image,ip,ins,v[0]);
    if (v[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !v[0].imm.is_relative) return {};
    const auto dest=std::int64_t(ip)+ins.length+v[0].imm.value.s;
    if (dest<=0 || dest>UINT32_MAX || (dest>=first && dest<end)) return {};
    const auto target=static_cast<U32>(dest);
    auto name=ordinary_import_thunk_name(image,target);
    if (name.empty() || (image.has_entry() && target==image.pe.entry_rva) ||
        image.go_code(target)) return {};
    if (!end) {
        const auto owner=image.runtime_piece(ip);
        if (!owner || (target>=owner->begin && target<owner->end)) return {};
    }
    return name;
}

struct EntryCheck {
    enum class Kind { Relay, Helper, Leaf, Direct, Operand, Frame } kind;
    // A frame projection uses byte limits instead of carrier masks.
    unsigned mask=0;
    struct Frames {
        struct Window {
            U32 target;
            int limit;
            unsigned parent=0;
            Entry::Spills pointers;
            decltype(Entry::relative) registers{};
            unsigned observed=0;
            int outer=0;
            bool separated=false;
            U32 site=0;
            bool operator==(const Window &) const = default;
        };
        std::vector<Window> pending;
        unsigned current=0;
        bool conditional=false;
        int caller_first=0,caller_end=0;
        unsigned required=0;
        const WinFrameInputs *inputs=nullptr;
        IntegerInputs actual;
        std::vector<IntegerInputs::Load> floats;
        // A subscript can cross a direct CALL only when the child
        // audit pays for its preservation.
        std::map<U32,unsigned> obligations;
        // The va_list and format are separate facts. Do not publish
        // a call-specific string or width as part of a function summary.
        struct List {
            unsigned slot;
            Byte format=0;
            bool wide=false;
            bool supplied=false; // wrapper receives an existing va_list
            bool inspect(const Image &,U32,unsigned &);
            bool relay(const Image &,const Entry &,U32,unsigned &);
            bool submitted(const Entry &s,std::string_view linkage,unsigned &work) {
                const auto split=linkage.find('!');
                const int home=int(8+8*slot);
                if (split==linkage.npos) return false;
                if (!supplied && (slot==4 ? s.bytes[0]!=255 :
                    (!s.initialized_home(home) || s.saved[slot].full!=(1u<<slot)))) return false;
                const auto module=linkage.substr(0,split),symbol=linkage.substr(split+1);
                const bool ucrt=pe_module_is(module,"ucrtbase.dll") || pe_module_is(module,"ucrtbased.dll") ||
                    pe_module_is(module,"api-ms-win-crt-stdio-l1-1-0.dll");
                if (!ucrt && !pe_module_is(module,"msvcrt.dll")) return false;
                // One-based declaration positions in the CRT headers.
                unsigned spec=0,args=0;
                if (symbol=="vprintf" || symbol=="vwprintf") {spec=1;args=2;}
                else if (symbol=="vfprintf" || symbol=="vfwprintf" || symbol=="vsprintf") {spec=2;args=3;}
                else if (symbol=="vsnprintf" || symbol=="_vsnprintf" || symbol=="_vsnwprintf" ||
                         symbol=="vsprintf_s" || symbol=="vswprintf_s") {spec=3;args=4;}
                else if (ucrt && (symbol=="__stdio_common_vfprintf" || symbol=="__stdio_common_vfprintf_s" ||
                                  symbol=="__stdio_common_vfwprintf" || symbol=="__stdio_common_vfwprintf_s")) {
                    spec=3;args=5;
                } else if (ucrt && (symbol=="__stdio_common_vsprintf" || symbol=="__stdio_common_vsprintf_s" ||
                                    symbol=="__stdio_common_vswprintf" || symbol=="__stdio_common_vswprintf_s")) {
                    spec=4;args=6;
                } else return false;
                if (supplied) {
                    if (args<=4 ? s.copies[EntryReads::win[args-1]].full!=(1u<<slot) :
                        s.integer_submission[slot]!=args-4) return false;
                } else if (args<=4) {
                    if (s.relative[EntryReads::win[args-1]]!=home) return false;
                } else {
                    const int address=s.relative[4]+int(win64_abi.caller_stack(args-5));
                    if (address+8>0) return false;
                    bool found=false;
                    for (const auto &[at,value]:s.pointers) {
                        if (!work) return false;
                        --work;
                        if (at==address && value==home) {found=true;break;}
                    }
                    if (!found) return false;
                }
                const auto input=s.copies[EntryReads::win[spec-1]].full;
                if (!std::has_single_bit(input) || unsigned(std::countr_zero(input))>=slot) return false;
                format=input;
                wide=symbol.find('w')!=symbol.npos;
                return true;
            }
        } *list=nullptr;
        Window &active() { return pending[current]; }
        unsigned inherited() const { return current ? pending[pending[current].parent].observed : 0; }

        // Outgoing register and spill addresses can come back through
        // a child. A returned alias used by the caller cannot be assumed
        // to point outside its frame. A full overwrite ends that demand.
        static constexpr unsigned memory=1u<<16;
        // A later load of ordinary data does not consume the address
        // kept in a different word. Only require preservation of the
        // saved pointer if some continuation can still observe it.
        static constexpr unsigned spills=1u<<17;
        void observe(Entry &s,const MicroOp &op) {
            const auto regs=op.gprs();
            const auto reads=op.ins->meta.category==ZYDIS_CATEGORY_CALL ? s.pending_results :
                (regs.read|(op.memory().reads ? memory : 0));
            active().observed|=s.pending_results&reads;
            for (auto m=regs.written&s.pending_results;m;m&=m-1) {
                const auto id=std::countr_zero(m);
                if (op.gpr(id).replaced==UINT64_MAX) s.pending_results&=~(1u<<id);
            }
        }
        bool returns(const Entry &s) {
            if (!s.pushed.empty() || (s.changed&required)) return false;
            for (auto m=inherited()&~(memory|spills);m;m&=m-1) {
                const auto id=std::countr_zero(m);
                const auto expected=win64_abi.preserved_gpr()&(1u<<id) ? active().registers[id] : none;
                if (expected==unknown || s.relative[id]!=expected) return false;
            }
            return true;
        }

        // Only a child can tail out under a frame convention. A root
        // callback reuses the very bytes whose extent is in dispute.
        bool nested() const { return current && !list; }
        bool callback(const Entry &s,unsigned &work) {
            if (!nested() || s.relative[4] || s.escaped || s.nonhome_escape || !returns(s)) return false;
            for (auto reg:EntryReads::win) if (s.relative[reg]!=none) return false;
            // A verified nonvolatile save above the shadow words
            // belongs to its original frame. Other spills might be
            // additional arguments to the callback.
            for (const auto &[cell,value]:s.pointers) {
                if (!work) return false;
                --work;
                if (cell>=8 && cell<active().limit && (value!=none || cell<base_slot)) return false;
            }
            conditional=true;
            return true;
        }

        // An inherited pointer stays in its original allocation. A
        // direct RSP access never gets to use a more distant limit.
        bool covers(int origin,int pos,unsigned bytes,unsigned &work) const {
            int offset=0;
            for (auto i=current;;i=pending[i].parent) {
                const int end=offset+pending[i].limit;
                if (origin<8) return pos+int(bytes)<=end;
                if (origin<end) {
                    if (origin<offset+8 || pos<offset+8 || pos+int(bytes)>end) return false;
                    if (i) return true;
                    // The outer activation doesn't own its caller's
                    // argument area. Only the initialized home word
                    // used to form this address was actually witnessed.
                    const auto home=offset+((origin-offset)&~7);
                    return home<offset+base_slot && pos>=home && pos+int(bytes)<=home+8;
                }
                // A supplied pointer can name a separate caller
                // object. It cannot expand direct RSP access, cross
                // the saved words or be rebased to another activation.
                if (!i) return origin>=offset+caller_first && origin<offset+caller_end &&
                    pos>=offset+caller_first && pos+int(bytes)<=offset+caller_end &&
                    (!inputs || inputs->object_bytes(pos-offset-8,bytes));
                if (!work) return false;
                --work;
                offset=end;
            }
        }

        // Rebase both the location of a spill and the pointer it holds.
        // The child starts one word below the caller's current RSP.
        bool submit(const Image &image,Entry &s,U32 target,unsigned &work,U32 site) {
            const int sp=s.relative[4];
            if (sp<-span+8 || !win64_abi.call_frame(sp) || s.nonhome_escape) return false;
            const int delta=8-sp;
            // Only an outgoing word or a local spill can be read
            // directly by the next child. An incoming slot requires
            // an explicit caller alias, checked by covers().
            if (s.pending_results&memory) for (const auto &[slot,value]:s.pointers) {
                if (!work) return false;
                --work;
                if (slot<active().outer+base_slot) active().observed|=spills;
            }
            // A complete suffix of homed incoming registers forms a
            // local Win64 cursor. It is distinct from a pointer passed
            // to this activation. Do not accept uninitialized homes,
            // a forwarded address, or a gap in the saved bank.
            const auto local_only=[&](int pos) {
                if (pos==none) return true;
                // A newly formed private local must exclude every
                // outgoing pointer and protected cell. A forwarded
                // pointer rebased from its caller is never negative.
                if (pos>=sp+int(win64_abi.shadow) && pos<0) {
                    if (!s.excludes_spills(pos,0,work)) return false;
                    for (const auto &[cell,reg]:s.pushed)
                        if (pos>=cell && pos<cell+8) return false;
                    return true;
                }
                if (!s.initialized_home(pos)) return false;
                for (unsigned n=unsigned(pos-8)/8;n<4;++n) {
                    if (!(s.homed&(1u<<n)) || !s.initialized_home(8+8*int(n))) return false;
                }
                return true;
            };
            // The immediate child and every transfer of a borrowed
            // address are walked. Beyond a fresh verified frame the
            // Win64 convention separates local storage and home words
            // from older allocations. Tails have no such boundary.
            if (nested() && target!=UINT32_MAX && !s.escaped &&
                std::ranges::all_of(EntryReads::win,[&](int r){return local_only(s.relative[r]);}) &&
                std::ranges::all_of(s.pointers,[&](auto p) {
                    if (!work) return false;
                    --work;
                    return p.first>=0 || (p.first>=sp && local_only(p.second));
                }) && abi_at(image,target).id==AbiId::Win64) {
                if (const auto extent=image.runtime_piece(target);
                    extent && extent->entry==target && extent->begin==target && extent->end==extent->entry_end &&
                    !extent->handler_flags && !extent->handler && !extent->handler_data) {
                    AbiBudget cost{work};
                    const bool allocated=win64_allocated_frame(image,target,extent->end,cost);
                    work=cost.remaining;
                    if (allocated) {
                        conditional=true;
                        return true;
                    }
                }
            }
            if (target==UINT32_MAX) {
                for (auto id:EntryReads::win) if (s.relative[id]!=none) return false;
                // The new activation receives the current outgoing
                // area, never an inherited pointer merely stored above
                // our own return address. Keep that ABI condition visible.
                if (s.pointers.empty()) return true;
                conditional=true;
                return s.excludes_spills(sp,0,work);
            }
            auto &child=pending.emplace_back(Window{target,delta,current});
            child.outer=active().outer+delta;
            if (child.outer>span) return false;
            child.site=site;
            // Incoming caller objects are disjoint from every
            // callee's private frame. A pointer to a local or an
            // indeterminate alias does not enjoy this separation.
            const auto local=[&](int pos) {return pos!=none && pos<active().outer+caller_first;};
            child.separated=true;
            for (unsigned r=0;r<s.relative.size();++r)
                if (r!=4 && local(s.relative[r])) child.separated=false;
            child.registers=s.relative;
            for (auto &pos:child.registers) pos=plus(pos,delta);
            child.registers[4]=0;
            s.pending_results=win64_abi.volatile_gpr|win64_abi.preserved_gpr()|memory;
            for (auto [pos,id]:s.pushed) {
                if (!work || pos<sp+int(win64_abi.shadow)) return false;
                --work;
                child.pointers.emplace_back(pos+delta,none);
            }
            for (auto &[slot,value]:s.pointers) {
                if (!work || slot<sp || slot>span-8) return false;
                if (slot<0 && local(value)) child.separated=false;
                --work;
                const int cell=plus(slot,delta);
                if (value==none && slot<sp+int(win64_abi.shadow)) return false;
                if (cell==unknown) return false;
                child.pointers.emplace_back(cell,plus(value,delta));
                // A private spill is available after this call only
                // if every child preserves it. The parent walk records
                // subsequent reads before the child is inspected.
                if (slot<sp+int(win64_abi.shadow)) value=unknown;
            }
            if (!s.pushed.empty()) std::ranges::sort(child.pointers);
            // A loop or a join can submit the same boundary on each
            // visit. Canonicalize only outstanding equations of this
            // parent, before any child is solved. Every submission,
            // comparison and the shared walk debit the same query.
            for (auto n=pending.size()-1;n>current+1;) {
                const auto &prior=pending[--n];
                if (prior.parent!=current) break;
                if (!work) return false;
                --work;
                if (prior.site!=site || prior.target!=target) continue;
                if (work<=child.pointers.size()) {work=0;return false;}
                work-=unsigned(child.pointers.size());
                if (prior==child) {
                    pending.pop_back();
                    break;
                }
            }
            return true;
        }

        bool access(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos,
                    bool read,bool write,int &loaded,unsigned &work) {
            const auto &v=ops[op];
            const auto m=ins.mnemonic;
            if (pos!=none) {
                const auto id=gpr_number(v.mem.base==ZYDIS_REGISTER_NONE ? v.mem.index : v.mem.base);
                if (pos==unknown || pos<s.relative[4] || !v.size || v.size%8 ||
                    (pos<8 && pos+int(v.size/8)>0) ||
                    !covers(id<0 ? none : s.relative[id],pos,v.size/8,work) ||
                    m==ZYDIS_MNEMONIC_BT || m==ZYDIS_MNEMONIC_BTC ||
                    m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTS) return false;
            }

            // Carry only whole GPR copies. An overlapping store poisons
            // the address until it is independently replaced in full.
            const bool move=op<2 && m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2;
            const int id=move && ops[1-op].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                gpr_number(ops[1-op].reg.value) : -1;
            const int source=write && id>=0 ? s.relative[id] : none;
            bool saved=false;
            for (const auto &[slot,reg]:s.pushed) {
                if (!work) return false;
                --work;
                if (pos!=none && pos<slot+8 && pos+int(v.size/8)>slot) return false;
                if (pos==none && write) conditional=true;
            }
            for (auto &[slot,value]:s.pointers) {
                if (!work) return false;
                --work;
                if (pos!=none && (pos>=slot+8 || pos+int(v.size/8)<=slot)) continue;
                if (value==none) {
                    if (pos!=none) return false;
                    if (write) conditional=true;
                    continue;
                }
                if (read && pos!=none && (s.pending_results&memory)) active().observed|=spills;
                if (write && slot>=8 && value!=unknown && (inherited()&spills)) {
                    // A private copy of an incoming object address,
                    // or an older activation's private word, cannot be
                    // targeted by an unrelated external store unless a
                    // pointer to the frame has escaped. Explicit stores
                    // that overlap the word still veto restoration.
                    if (pos!=none || slot+8>active().outer || s.escaped || s.nonhome_escape ||
                        !active().separated ||
                        (slot<active().limit+8 && value<active().outer+caller_first)) return false;
                    conditional=true;
                }
                if (pos==none) {
                    if (write) value=unknown;
                } else {
                    if (read) {
                        if (slot!=pos || v.size!=64) return false;
                        if (!write && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST)) continue;
                        if (value==unknown || op!=1 || id<0) return false;
                        loaded=value;
                    }
                    if (write) {
                        if (source!=none && slot==pos &&
                            (v.size==64 || (v.size==32 && value==source))) {
                            value=source;
                            saved=true;
                        } else value=unknown;
                    }
                }
            }
            if (source!=none && pos>=8 && (inherited()&memory)) return false;
            if (!saved && source!=none) {
                if (pos==none || pos<s.relative[4] || v.size!=64 || source==unknown) return false;
                const auto at=std::ranges::lower_bound(s.pointers,pos,{},&Entry::Spills::value_type::first);
                s.pointers.emplace(at,pos,source);
            }
            return true;
        }
    } *frames=nullptr;
    void cross(const Image &,Entry &,U32 target,unsigned &work) const;
};

// The input domain is independent of instruction discovery. Each visit
// consumes the ordinary and conditional transfers of one frozen block.
struct EntryFlow {
    const Image &image;
    U32 first,end;
    unsigned &work;
    const FunctionCode *owner=nullptr;
    WinEntryReads reads{};
    bool private_path=false;
    Byte private_sources=0;
    EntryReads registers{false};
    AbiBody::Ptr local;
    // Each verified tail retains its graph only for this inspection.
    // The same table reached from two branches pays for both transfers
    // but occupies one place in the original per-root table allowance.
    struct Tables {
        static constexpr unsigned limit=4;
        unsigned left=limit;
        std::vector<AbiBody::Ptr> tails;
    };
    Tables *tables=nullptr;
    enum Visit : Byte { Unseen, Visited, Imported, Indexed };
    std::vector<Visit> seen;
    std::span<const Visit> previous;
    std::vector<Byte> aliases;
    unsigned unseen=0,level=0,visits=0;
    unsigned selected=FunctionCFG::absent;
    bool stopped=false;
    std::vector<IntegerDemand> indices;
    std::vector<IndexWindow> windows;
    std::vector<unsigned> pruned;
    unsigned consumers=0,unresolved=0;
    bool entry_write=false;
    WinCallPath *path=nullptr;
    EntryCheck *check=nullptr;
    bool direct_first() const {return check && check->kind==EntryCheck::Kind::Direct;}
    EntryCheck::Frames *bounds() const { return check ? check->frames : nullptr; }
    bool local_address(const Entry &s,int pos,bool formed=false) {
        if (pos==none || pos==unknown || s.relative[4]<-span || pos<s.relative[4]) return false;
        if (pos>=0) {
            // A stack va_arg starts just after the four homes. This
            // authorizes the address only. covers() still forbids
            // loads or stores outside the wrapper's own home area.
            if (pos==base_slot && bounds()->list && bounds()->list->slot==4 &&
                s.bytes[0]==255) return true;
            // A fresh incoming home address requires a complete
            // preceding write. A received address was checked at its source.
            if (pos<8 || (formed && !s.initialized_home(pos)) ||
                !bounds()->covers(pos,pos,1,work)) return false;
        }
        bounds()->conditional=true;
        return true;
    }
    bool derived(const Entry &s,int origin,int pos) {
        return local_address(s,pos,origin<8) && (origin<8 || bounds()->covers(origin,pos,1,work));
    }
    bool selected_relay() const {
        return check && (check->kind==EntryCheck::Kind::Relay || check->kind==EntryCheck::Kind::Operand);
    }
    unsigned relay_position() const {return selected_relay() ? std::countr_zero(check->mask) : 0;}
    PrivateCopies *private_copies=nullptr;
    std::shared_ptr<WinReadLinks> links;
    unsigned link_limit=1+work/16;
    std::optional<WinEntryReads> prefix;
    // Direct, block-local uses of an incoming stack word as a pointer.
    // No per-edge state: never pair a load and a use from different arms.
    struct {
        int reg=-1;
        unsigned slot=0,wanted=0,seen=0,verified=0,block=FunctionCFG::absent;
        std::array<unsigned,16> formed{};
        bool written=false;
        void split() { reg=-1; seen=0; formed={}; }
    } pointer;
    bool late_index=false,padded_import=false,base_status=false,unframed=false;
    bool table_tail=false,terminal_pad=false,fixed_tables=false;
    bool possible_input_read=false;
    std::map<unsigned,Entry> deferred;
    std::map<U32,int> recursive;
    bool recursive_conflict=false,other_transfer=false,first_address=false;
    bool vector_load=false,frame_store=false,other_vector=false;
    Byte untouched=255;
    bool entry_prefix=true;
    U32 return_entry=0;
    Byte echo_position=0;
    DirectLeafCache leaves;
    StackScalars stack_scalars;
    // At a loop header a previously complete submission can be
    // invalidated by the next predecessor. Keep the current state
    // per instruction until its component has converged.
    struct Submission {
        U32 target=0;
        std::array<Byte,4> slots{};
    };
    std::map<U32,Submission> submissions;

    // Inspect each distinct instruction on its first transfer.
    // Never assume that volatile registers
    // survive an ABI call. A recursive edge is checked separately.
    void inspect_bank(const Ins &ins,const Operand *v,const Entry &s) {
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR ||
            cat==ZYDIS_CATEGORY_UNCOND_BR) {
            entry_prefix=false;
            if (!ins.raw.imm[0].is_relative) untouched=0;
        } else if (cat!=ZYDIS_CATEGORY_RET && ins.mnemonic!=ZYDIS_MNEMONIC_PUSH &&
                   ins.mnemonic!=ZYDIS_MNEMONIC_POP && !win64_frame_data(ins)) {
            untouched=0;
            return;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) untouched&=15;
        // This first mention is reached before any use or write to
        // the source. Require an actual qword store, never an echo
        // through RAX, a home save or a partial register transport.
        if (entry_prefix && ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            v[0].type==ZYDIS_OPERAND_TYPE_MEMORY && v[0].size==64 &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==64 &&
            ins.address_width==64 && v[0].mem.index==ZYDIS_REGISTER_NONE &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
            const auto from=gpr_number(v[1].reg.value);
            const auto base=gpr_number(v[0].mem.base);
            if (base>=0 && from>=0 && s.copies[base].full && s.copies[from].full &&
                s.copies[base].full!=s.copies[from].full && s.relative[base]==none) {
                for (unsigned i=0;i<4;++i)
                    if (from==int(EntryReads::win[i]) && (untouched&(1u<<i)))
                        reads.stored_inputs|=static_cast<Byte>(1u<<i);
            }
        }
        const auto mention=[&](ZydisRegister reg) {
            if (reg==ZYDIS_REGISTER_NONE) return;
            if (const auto i=win64_abi.ordinal(gpr_number(reg));i>=0)
                untouched&=static_cast<Byte>(~(1u<<i));
            const auto vector=xmm_id(reg);
            if (vector>=0 && vector<4) untouched&=static_cast<Byte>(~(16u<<vector));
        };
        for (unsigned i=0;i<ins.operand_count;++i) {
            if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER) mention(v[i].reg.value);
            if (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                mention(v[i].mem.base);
                mention(v[i].mem.index);
            }
        }
    }

    unsigned preserve_inputs(Entry &s,U32 ip,const Ins &ins,bool ordinary,bool trusted) {
        Byte active=0;
        for (auto source:s.staged_pointer) active|=source;
        const auto sp=s.relative[4];
        // Proof of a low-lane relay across a direct call must cover
        // actual writes as well as the nominal nonvolatile set. An
        // explicit VZEROALL or a broken save defeats it. Share the
        // charged leaf walk with the integer pointer inspection.
        const auto vectors=ordinary ? s.lanes.pending_saves() : 0u;
        unsigned kept=0;
        if (((active&15u) || vectors) && ordinary && work>=DirectLeafCache::max_work && !s.escaped &&
            sp!=unknown && sp!=none && win64_abi.call_frame(sp) && ins.length==5 &&
            ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
            if (dest>0 && dest<image.pe.image_size && (dest<first || dest>=end)) {
                kept=leaves.lookup(image,ip,ins,work);
                if (vectors&~(kept>>16)) {
                    const auto budget=std::min(work,win64_helper_limit);
                    auto left=budget;
                    kept|=win64_restored_scalars(image,static_cast<U32>(dest),left)<<16;
                    work-=budget-left;
                }
            }
        }
        for (unsigned i=0;i<s.staged_pointer.size();++i) {
            auto &origin=s.staged_pointer[i];
            origin=(kept&(1u<<Entry::scratch_ids[i])) ? static_cast<Byte>(origin<<4) : 0;
        }
        return trusted ? 0xffc0u : vectors&(kept>>16);
    }

    // A verified fixed-width import only receives its own argument
    // bank. Residual volatile registers cannot turn an independent
    // wrapper into a forwarding call. Track real forwarded lanes even
    // when earlier instructions have permuted the bank.
    bool imported(const Entry &s,const Ins &ins,const Operand *v,U32 next,WinImportResult &result) {
        if (ins.operand_count_visible!=1) return false;
        const bool tail=ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR;
        const auto sp=s.relative[4];
        if (s.escaped || sp==unknown || sp==none || (tail ? sp!=0 : !win64_abi.call_frame(sp)))
            return false;
        const auto name=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER ?
            s.imports.name(image,next-ins.length,ins,v[0]) : ordinary_call(image,next-ins.length,ins,v,first,end);
        // A tail shares this function's incoming area. Ordinary calls
        // can use only slots wholly below its saved return address.
        const auto capacity=tail ? 0u : (static_cast<unsigned>(-sp)-win64_abi.shadow)/AbiDescriptor::word;
        const auto in=[&]() -> CallInputs {
            if (!name.empty()) {
                auto in=fixed_win64_import_inputs(name,&result,capacity);
                if (!tail && !in.resolved) in=win64_header_inputs(name,capacity);
                return in;
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                v[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !v[0].imm.is_relative) return {};
            const auto dest=std::int64_t(next)+v[0].imm.value.s;
            if (dest<=0 || dest>UINT32_MAX || (dest>=first && dest<end)) return {};
            return guarded_win64_inputs(image,static_cast<U32>(dest),result);
        }();
        if (!in.resolved || in.count>4 || in.unresolved || in.required || in.alternatives) return false;
        if (private_path && (name.empty() || in.stack[0])) return false;
        if (in.stack[0] && (StackMask::arguments(in.stack)&~s.outgoing)) return false;
        // Never treat an arbitrary integer return (for example
        // memcpy's destination) as independent of a result buffer.
        if (tail && result!=WinImportResult::Allocation && result!=WinImportResult::Scalar) return false;
        for (unsigned i=0;i<in.count;++i) {
            const auto bits=in.bits[i];
            if (in.vectors&(1u<<i)) {
                const auto mask=bits==32 ? 1u : 3u;
                const auto &row=s.lanes.regs[i];
                const auto sources=VectorOrigins::read(row,mask);
                const bool ordered=mask==1 || (!(row[0]&0xeeeeu) && 2u*row[0]==row[1]);
                VectorOrigins::use(reads,sources,ordered ? bits : 0);
            } else {
                const auto id=EntryReads::win[i];
                const auto mask=EntryReads::bytes(ZYDIS_REGISTER_NONE,bits);
                s.copies[id].consume(reads,mask);
                reads.gpr[i]|=static_cast<Byte>(s.live[id]&mask);
            }
        }
        return true;
    }

    void forward(Entry &s,const Ins &ins,U32 next) {
        // A second transfer can submit the value saved around a
        // by-address call. Require the same physical position and
        // every one of its low bytes, including at CFG joins.
        const auto previous=std::exchange(s.address_call,0u);
        if (previous && links && work && !ins.raw.imm[0].is_relative &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && win64_abi.call_frame(s.relative[4])) {
            --work;
            auto &edges=links->edges;
            const auto it=std::ranges::lower_bound(edges,previous,{},&WinReadLinks::Edge::target);
            if (it!=edges.end() && it->target==previous) for (unsigned i=0;i<4;++i) {
                const auto &copy=s.copies[EntryReads::win[i]];
                if (it->addressed[i] && copy.low==(1u<<i) && copy.saved_in)
                    it->resubmitted[i]|=static_cast<std::uint16_t>(1u<<(copy.saved_in-1));
            }
        }
        auto pending=s.through();
        const bool submitted=s.scalar_submission!=std::array<Byte,4>{};
        if (!submissions.empty()) {
            const auto old=submissions.find(next);
            if (old!=submissions.end()) {
                for (unsigned i=0;i<4;++i)
                    if (old->second.slots[i] && old->second.slots[i]!=s.scalar_submission[i])
                        reads.untraced|=static_cast<Byte>(16u<<i);
                old->second.slots={};
            }
        }
        for (unsigned i=0;i<4;++i)
            if (s.scalar_submission[i]) pending|=static_cast<Byte>(16u<<i);
        std::array<std::uint16_t,4> addressed{};
        if (s.pristine && !s.escaped && !((s.relative[4]+8)%16)) {
            for (unsigned i=0;i<4;++i) {
                const auto p=s.relative[EntryReads::win[i]];
                if (p>=base_slot && p<end_slot && !(p%8) && s.bytes[(p-base_slot)/8]==255)
                    addressed[i]=static_cast<std::uint16_t>(1u<<((p-base_slot)/8));
            }
        }
        const bool integers=s.integer_submission!=std::array<Byte,4>{} &&
            !s.escaped && win64_abi.call_frame(s.relative[4]);
        if (!pending && !integers && addressed==decltype(addressed){}) return;
        if (pending) reads.image_receiver=(!reads.through || reads.image_receiver) && (s.image_loads&2);
        reads.through|=pending;
        if (!s.escaped && s.relative[4]<=-base_slot && s.relative[4]!=unknown && s.relative[4]!=none &&
            !((s.relative[4]+8)%16) && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            std::ranges::all_of(EntryReads::win,[&](unsigned id){return !s.live[id];})) {
            for (unsigned i=0;i<4;++i) reads.restored[i]|=s.restored[i];
        }
        // A direct observation needs only the original, unmodified
        // first register. Exposing another home slot cannot overwrite
        // that register or establish any other relay.
        if (direct_first()) {
            pending&=1;
            if (!pending) return;
            if (!(s.intact&(1u<<EntryReads::win[0])) || !s.pristine ||
                s.nonhome_escape || !win64_abi.call_frame(s.relative[4])) {
                reads.untraced|=pending;
                return;
            }
        }
        const auto address=std::int64_t(next)+ins.raw.imm[0].value.s;
        if (owner || !ins.raw.imm[0].is_relative || address<=0 || address>UINT32_MAX ||
            (address>=first && address<end) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            s.relative[4]>-base_slot || s.relative[4]==unknown || (s.escaped && !direct_first())) {
            reads.untraced|=pending;
            return;
        }
        if (!links) {
            links=std::make_shared<WinReadLinks>();
            links->owner=first;
        }
        auto &edges=links->edges;
        const auto target=static_cast<U32>(address);
        auto it=std::ranges::lower_bound(edges,target,{},&WinReadLinks::Edge::target);
        if (it==edges.end() || it->target!=target) {
            // Reserve the table from the inspection allowance. A
            // missing edge remains open on every use of this read.
            if (!work || edges.size()>=link_limit) {
                reads.untraced|=pending;
                return;
            }
            --work;
            it=edges.insert(it,WinReadLinks::Edge{target});
        }
        if (submitted) {
            if (work<2) reads.untraced|=pending;
            else {
                work-=2; // Record and replay this site.
                submissions[next]={target,s.scalar_submission};
            }
        }
        if (integers) for (unsigned i=0;i<4;++i) if (const auto slot=s.integer_submission[i]) {
            if (slot==1) {
                const auto ip=next-ins.length;
                auto &site=it->first_word_site;
                site=!site || site==ip ? ip : UINT32_MAX;
            }
            links->stack_relays|=static_cast<Byte>(1u<<i);
            it->integer_slots[i]|=static_cast<std::uint16_t>(1u<<(slot-1));
        }
        it->possible|=pending;
        it->intact_copy|=win64_abi.call_frame(s.relative[4]) && s.copies[EntryReads::win[relay_position()]].intact_copy;
        if (VectorOrigins::read(s.lanes.regs[0],15)) {
            it->next=(!it->next || it->next==next) ? next : UINT32_MAX;
            const auto first=s.relative[EntryReads::win[0]],sp=s.relative[4];
            it->private_first&=win64_abi.call_frame(sp) && first<0 && first>=sp+int(win64_abi.shadow);
        }
        for (unsigned i=0;i<4;++i) {
            if (VectorOrigins::read(s.lanes.regs[i],3) && !s.lanes.scalar_origin(i,64))
                it->fragmented|=static_cast<Byte>(1u<<i);
            it->addressed[i]|=addressed[i];
            if (addressed[i]) {
                s.address_call=target;
                if (!it->address_site) it->address_site=next;
                else if (it->address_site!=next) it->address_site=UINT32_MAX;
            }
            const auto &row=s.copies[EntryReads::win[i]].source;
            it->whole[i]&=s.copies[EntryReads::win[i]].full;
            it->low[i]&=s.copies[EntryReads::win[i]].low;
            for (unsigned k=0;k<4;++k) {
                for (auto m=row[k]>>16;m;m&=m-1)
                    it->integer[i][std::countr_zero(m)]|=Copies::lane[k];
                it->vector[i][k]|=s.lanes.regs[i][k];
            }
        }
    }

    const FunctionCFG &graph() const {
        return owner ? function_cfg(image,*owner) : *local->graph;
    }

    bool merge(Entry &dest,const Entry &source) {
        auto old=dest;
        if (dest.pushed!=source.pushed) {reads.conflict=true; return false;}
        if (!dest.pointers.empty() || !source.pointers.empty()) {
            // Keep a may-alias at the join. An actual reload through
            // a missing or differing definition still fails, while a
            // disjoint epilogue has no dependency on the dead spill.
            const auto count=unsigned(dest.pointers.size()+source.pointers.size());
            work-=std::min(work,count);
            if (!work) { reads.conflict=true; return false; }
            if (dest.pointers!=source.pointers) {
                Entry::Spills both;
                both.reserve(count);
                auto a=dest.pointers.cbegin(),b=source.pointers.begin();
                const auto x=dest.pointers.cend(),y=source.pointers.end();
                while (a!=x || b!=y) {
                    if (b==y || (a!=x && a->first<b->first)) both.emplace_back((a++)->first,unknown);
                    else if (a==x || b->first<a->first) both.emplace_back((b++)->first,unknown);
                    else {
                        both.emplace_back(a->first,a->second==b->second ? a->second : unknown);
                        ++a;
                        ++b;
                    }
                }
                dest.pointers=std::move(both);
            }
        }
        dest.join(source,reads.buffer_exclusions,fixed_tables && !check);
        // Record the witness on any already scheduled transfer. A
        // physical hint alone must not displace a complete proof.
        old.table_inputs=dest.table_inputs;
        old.table_regs=dest.table_regs;
        if (old==dest) return false;
        if (dest.relative[4]==unknown) reads.complete=false;
        return true;
    }

    bool project(unsigned id,unsigned to,Entry &out) const {
        if (stopped || (selected!=FunctionCFG::absent && selected!=to)) return false;
        if (out.table_inputs) {
            const auto &cfg=graph();
            const auto &jump=cfg.instructions[cfg.blocks[to].last];
            if (jump.flow==Flow::IndirectJump) {
                const auto it=local->switches.find(jump.ip);
                out.table_inputs&=it!=local->switches.end() && it->second.subscript<16 ?
                    pointer.formed[it->second.subscript] : 0u;
                if (!out.table_inputs) out.table_regs=0;
            }
        }
        // A load immediately after a join has an intact witness if
        // one arm is clean. Another conditional can separate the two
        // histories again, so never carry a mixed witness past it.
        if (out.writes==(Entry::Private|Entry::Other) && graph().blocks[id].split())
            out.writes|=Entry::Split;
        return true;
    }

    static bool local_integer(const Entry &s,const Ins &ins) {
        const auto kind=ins.meta.category;
        return !s.frame_exposed && (kind==ZYDIS_CATEGORY_BINARY || kind==ZYDIS_CATEGORY_LOGICAL ||
                                    kind==ZYDIS_CATEGORY_SHIFT);
    }

    // Copying a register does not itself make its upper bits live.
    // Process reads before kills (including when source and dest are
    // the same). A conditional write cannot discard a live old lane.
    void consume(Entry &s,const Ins &ins,const Operand *v,bool head=false) {
        const auto m=ins.mnemonic;
        const bool pair=ins.operand_count_visible==2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        const bool zero=pair && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
            v[0].reg.value==v[1].reg.value;
        if (bounds() && m==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2) {
            const int pos=s.address(ins,v[1]);
            const auto &mem=v[1].mem;
            const int base=gpr_number(mem.base==ZYDIS_REGISTER_NONE ? mem.index : mem.base);
            if (pos!=none && (base<0 || v[0].size!=64 || !derived(s,s.relative[base],pos))) reads.conflict=true;
        }
        if (bounds() || !s.frame_exposed) for (unsigned i=0;i<ins.operand_count_visible;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
            const auto id=gpr_number(v[i].reg.value);
            if (id<0 || s.relative[id]==none) continue;
            const bool adjust=!i && id==4 && v[i].size==64 && ins.operand_count_visible==2 &&
                v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB);
            const bool frame=i==1 && pair && m==ZYDIS_MNEMONIC_MOV && v[0].size==64 &&
                (gpr_number(v[0].reg.value)==4 || gpr_number(v[0].reg.value)==5);
            if (bounds() && m==ZYDIS_MNEMONIC_PUSH && v[i].size==64 &&
                (win64_abi.preserved_gpr()&(1u<<id))) continue;
            if (bounds() && !adjust && !zero) {
                const bool move=i==1 && m==ZYDIS_MNEMONIC_MOV &&
                    (v[0].type==ZYDIS_OPERAND_TYPE_MEMORY ||
                     (pair && v[0].size==64 && gpr_number(v[0].reg.value)>=0));
                const bool step=!i && v[0].size==64 && ins.operand_count_visible==2 &&
                    (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                    v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
                if ((!move && !step && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) ||
                    !local_address(s,s.relative[id])) reads.conflict=true;
            }
            if (!adjust && !frame) s.expose_frame();
        }
        const int dest=pair && m==ZYDIS_MNEMONIC_MOV && v[0].size>=32 ? gpr_number(v[0].reg.value) : -1;
        const int source=dest>=0 ? gpr_number(v[1].reg.value) : -1;
        Copies moved;
        if (source>=0) {
            moved=s.copies[source];
            if (v[0].size==32) moved.kill(240);
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (m!=ZYDIS_MNEMONIC_LEA && i<ins.operand_count_visible &&
                    (a.actions&ZYDIS_OPERAND_ACTION_READ) && ins.address_width==64 &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                    const auto base=gpr_number(a.mem.base);
                    if (base>=0 && base==pointer.reg && !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK))
                        pointer.seen|=pointer.slot;
                    if (a.mem.index==ZYDIS_REGISTER_NONE) for (unsigned j=0;j<s.staged_pointer.size();++j) {
                        if (base!=Entry::scratch_ids[j]) continue;
                        for (auto mask=unsigned(s.staged_pointer[j]>>4);mask;mask&=mask-1)
                            reads.demanded[std::countr_zero(mask)]=255;
                    }
                }
                for (const auto reg:{a.mem.base,a.mem.index}) {
                    if (const auto id=gpr_number(reg);id>=0) {
                        const bool access=m!=ZYDIS_MNEMONIC_LEA &&
                            (a.actions&(ZYDIS_OPERAND_ACTION_READ|ZYDIS_OPERAND_ACTION_WRITE));
                        s.copies[id].consume(reads,EntryReads::address_bytes(ins,v,reg),true,
                                             !s.frame_exposed && access);
                        // A write to one member says nothing about old
                        // contents of another. For a return-buffer hint
                        // require direct write-only uses of the pointer.
                        if (s.result_alias[id]) {
                            const bool address=m==ZYDIS_MNEMONIC_LEA && i==1 && !a.mem.disp.value &&
                                v[0].size==64 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
                            const bool store=m!=ZYDIS_MNEMONIC_LEA && !i &&
                                (a.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                                (!(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || fixed_memory_assignment(ins,v));
                            if (ins.address_width!=64 || a.mem.index!=ZYDIS_REGISTER_NONE ||
                                a.mem.segment==ZYDIS_REGISTER_FS || a.mem.segment==ZYDIS_REGISTER_GS ||
                                a.mem.disp.value<0 || (!address && !store))
                                reads.buffer_exclusions|=s.result_alias[id];
                        }
                    }
                }
            } else if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
                !zero) {
                const auto id=gpr_number(a.reg.value);
                if (id>=0) {
                    if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST)
                        s.test_input(s.copies[id].source.front());
                    if (i==1 && source>=0) {
                        if (a.size!=64) reads.buffer_exclusions|=s.result_alias[id];
                        continue;
                    }
                    auto mask=EntryReads::bytes(a.reg.value,a.size);
                    if (!i && a.size>=16) mask&=tested_bytes(ins,v);
                    const bool spill=i==1 && m==ZYDIS_MNEMONIC_MOV &&
                        v[0].type==ZYDIS_OPERAND_TYPE_MEMORY && s.address(ins,v[0])!=none;
                    if (s.result_alias[id]) {
                        const auto pos=spill ? s.address(ins,v[0]) : none;
                        if (!spill || pos<8 || pos>=base_slot || pos%8 || a.size!=64)
                            reads.buffer_exclusions|=s.result_alias[id];
                    }
                    const bool fixed=pair && v[0].reg.value==v[1].reg.value &&
                        (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SBB);
                    const bool arithmetic=!fixed && local_integer(s,ins);
                    s.copies[id].consume(reads,mask,!spill,arithmetic);
                    if (head && selected_relay() && arithmetic && mask==255 && i<ins.operand_count_visible &&
                        s.copies[id].intact_copy && s.copies[id].full==check->mask &&
                        (a.actions&ZYDIS_OPERAND_ACTION_READ) && ins.operand_count_visible==2 &&
                        v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (pair || (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && m!=ZYDIS_MNEMONIC_OR)) &&
                        (ins.meta.category!=ZYDIS_CATEGORY_SHIFT || (!pair && (v[1].imm.value.u&63))))
                        reads.relay_operand=true;
                }
            }
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(a.reg.value);
            if (id<0) continue;
            for (unsigned j=0;j<s.staged_pointer.size();++j) {
                if (id!=Entry::scratch_ids[j]) continue;
                auto &origin=s.staged_pointer[j];
                origin=0;
                if (i || source<0 || a.size!=64 || !(s.intact&(1u<<source))) continue;
                for (unsigned k=0;k<4;++k)
                    if (source==EntryReads::win[k]) origin=static_cast<Byte>(1u<<k);
            }
            s.table_regs&=~(1u<<id);
            // Accept a selector formed in this guard from a stack
            // input. A register arriving intact from a previous test
            // may have had individual cases excluded by that test.
            if (s.table_inputs && (i || ins.operand_count_visible!=2 ||
                (m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB) ||
                v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || a.size<32)) {
                pointer.formed[id]=0;
                if (!i && ins.operand_count_visible==2 && a.size>=32) {
                    const auto src=m==ZYDIS_MNEMONIC_LEA && v[1].mem.index==ZYDIS_REGISTER_NONE ?
                        gpr_number(v[1].mem.base) : m==ZYDIS_MNEMONIC_MOVZX && pair ?
                        gpr_number(v[1].reg.value) : source;
                    if (src>=0 && (s.table_regs&(1u<<src)) && std::has_single_bit(s.copies[src].source.front()))
                        pointer.formed[id]=s.table_inputs&s.copies[src].source.front();
                }
            }
            reads.written_gpr|=static_cast<std::uint16_t>(1u<<id);
            for (unsigned j=0;j<4;++j) if (id==EntryReads::win[j]) s.restored[j]=0;
            if (a.actions&ZYDIS_OPERAND_ACTION_WRITE)
                s.copies[id].kill(a.size>=32 ? 255u : EntryReads::bytes(a.reg.value,a.size));
            else {
                s.copies[id].full=s.copies[id].low=s.copies[id].saved_in=0;
                s.copies[id].intact_copy=s.copies[id].captured=false;
            }
        }
        if (source>=0) s.copies[dest]=moved;
        pointer.reg=-1;
    }

    void returning(Byte outputs,bool allocator,Byte integer=0,U32 source=0) {
        if (!reads.normal) reads.return_call=source;
        else if (reads.return_call!=source) reads.return_call=0;
        reads.status_bytes=reads.normal ? reads.status_bytes&integer : integer;
        reads.integer_exits=reads.status_bytes==15;
        reads.allocator_result=(!reads.normal || reads.allocator_result) && allocator;
        if (!reads.normal) reads.returned_storage=outputs;
        else reads.returned_storage&=outputs;
        reads.normal=true;
    }

    void frame_access(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos,bool read,bool write) {
        const auto &v=ops[op];
        const auto last=pos+int(v.size/8);
        if (s.frame_exposed || pos<s.relative[4] || last>0 || pos>=0) return;
        const bool move=ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            op<2 && (v.size==32 || v.size==64) && ops[op^1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        const auto reg=move ? gpr_number(ops[op^1].reg.value) : -1;
        const auto mask=static_cast<Byte>(v.size==64 ? 255u : 15u);
        for (unsigned i=0;i<4;++i) {
            auto &copy=s.frame[i];
            if (!copy.mask || pos>=copy.pos+(copy.mask==255 ? 8 : 4) || last<=copy.pos) continue;
            if (read && op==1 && reg>=0 && pos==copy.pos && !(mask&~copy.mask))
                s.copies[reg].load(16+i,mask);
            if (write) copy={};
        }
        if (op || reg<0 || v.actions!=ZYDIS_OPERAND_ACTION_WRITE) return;
        const auto &source=s.copies[reg].source;
        if (!std::has_single_bit(source[0]) || source[0]<65536u) return;
        for (unsigned i=1;i<4;++i)
            if ((mask&Copies::lane[i]) && source[i]!=source[0]) return;
        const auto index=std::countr_zero(source[0])-16;
        s.frame[index]={pos,mask};
        if (mask==255 && pos>=s.relative[4]+int(win64_abi.shadow))
            private_sources|=Byte(1u<<index);
    }

    static bool real_memory_source(const Ins &ins,unsigned size) {
        // x87 memory formats are fixed by the opcode. Integer FILD
        // and FI* operations do not establish an SSE scalar class.
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_FLD:
        case ZYDIS_MNEMONIC_FADD:  case ZYDIS_MNEMONIC_FMUL:
        case ZYDIS_MNEMONIC_FSUB:  case ZYDIS_MNEMONIC_FSUBR:
        case ZYDIS_MNEMONIC_FDIV:  case ZYDIS_MNEMONIC_FDIVR:
        case ZYDIS_MNEMONIC_FCOM:  case ZYDIS_MNEMONIC_FCOMP:
            return size==32 || size==64;
        default: return xmm_numeric_source_bits(ins)==size;
        }
    }

    void scalar_access(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos) {
        const auto &v=ops[op];
        const auto last=pos+int(v.size/8);
        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
            for (auto &copy:s.scalar_saves)
                if (copy.mask && pos<copy.pos+(copy.mask==255 ? 8 : 4) && last>copy.pos) copy={};
        }
        if ((v.size!=32 && v.size!=64) || op>=ins.operand_count_visible ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
            (ins.avx.mask.reg>ZYDIS_REGISTER_K0 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7)) return;
        const bool home=pos>=8 && last<=base_slot && !s.escaped;
        const bool local=last<=0 && pos>=s.relative[4] && !s.frame_exposed;
        if ((!home && !local) || pos%int(v.size/8)) return;
        const Byte mask=v.size==32 ? 15 : 255;
        if (!op && v.actions==ZYDIS_OPERAND_ACTION_WRITE && xmm_store_copy(ins,ops)) {
            const int id=xmm_id(ops[1].reg.value);
            if (id<0 || id>=16) return;
            const auto from=s.lanes.scalar_origin(id,v.size);
            if (!from) return;
            s.scalar_saves[std::countr_zero(from)/4]={pos,mask};
        } else if (v.actions==ZYDIS_OPERAND_ACTION_READ) {
            for (unsigned i=0;i<s.scalar_saves.size();++i) {
                const auto &copy=s.scalar_saves[i];
                if (copy.mask!=mask || copy.pos!=pos) continue;
                const auto from=1u<<(4*i);
                if (op==1 && xmm_load_copy(ins,ops)) {
                    const int id=xmm_id(ops[0].reg.value);
                    if (id<0 || id>=16) return;
                    s.lanes.mixed[id]&=static_cast<Byte>(~(v.size==64 ? 3u : 1u));
                    s.lanes.regs[id][0]=static_cast<std::uint16_t>(from);
                    if (v.size==64) s.lanes.regs[id][1]=static_cast<std::uint16_t>(2u*from);
                } else if (real_memory_source(ins,v.size))
                    VectorOrigins::use(reads,from*(v.size==64 ? 3u : 1u),v.size);
            }
        }
    }

    // Outgoing slots can sit in a frame whose other locals have
    // escaped. Accept a new full store, but never carry it through
    // another possible writer, an SP change or a frame join with
    // different contents. A local spill on its own proves no type.
    static void submitted_value(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos) {
        const auto &v=ops[op];
        const int start=s.relative[4]+32;
        const int last=pos+int(v.size/8);
        for (auto &copy:s.scalar_submission) if (copy) {
            const auto at=start+8*((copy-1)%16);
            if (pos!=none && pos<at+(copy>16 ? 8 : 4) && last>at) copy=0;
        }
        for (auto &copy:s.integer_submission) if (copy) {
            const auto at=start+8*(copy-1);
            if (pos!=none && pos<at+8 && last>at) copy=0;
        }
        if (op || v.actions!=ZYDIS_OPERAND_ACTION_WRITE || pos<start || last>0 ||
            (v.size!=32 && v.size!=64) || (pos-start)%8 || (start+8)%16 ||
            pos-start>=8*int(WinStackWidths{}.size()) || !frame_slot(v,ins.address_width) ||
            v.mem.base!=ZYDIS_REGISTER_RSP) return;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v.size==64 && ins.operand_count_visible==2 &&
            ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto id=gpr_number(ops[1].reg.value);
            if (id<0) return;
            const auto &copy=s.copies[id];
            const auto source=copy.source.front()>>16;
            if ((copy.full || copy.captured) && std::has_single_bit(source))
                s.integer_submission[std::countr_zero(source)]=static_cast<Byte>(1+(pos-start)/8);
            return;
        }
        if (!xmm_store_copy(ins,ops)) return;
        const int id=xmm_id(ops[1].reg.value);
        if (id<0 || id>=16) return;
        const auto origin=s.lanes.scalar_origin(id,v.size);
        if (!origin) return;
        s.scalar_submission[std::countr_zero(origin)/4]=
            static_cast<Byte>(1+(pos-start)/8+(v.size==64 ? 16 : 0));
    }

    void access(Entry &s,const Ins &ins,const Operand *ops,unsigned op,int pos,int &loaded) {
        const auto &v=ops[op];
        const auto m=ins.mnemonic;
        const bool write=(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
        const bool read=(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (op || !fixed_memory_assignment(ins,ops));
        // An unresolved store after the last incoming lane dies
        // cannot make a later stack read disappear. Count the address
        // independently of the live byte mask cleared by aliasing.
        if (fixed_tables && read && (pos==unknown || (pos!=none &&
            (!v.size || v.size%8 || pos+int(v.size/8)>base_slot)))) possible_input_read=true;
        if (direct_first() && pos!=none && (pos==unknown || pos<s.relative[4] ||
            pos+int(v.size/8)>base_slot || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT))) reads.conflict=true;
        if (const auto bound=bounds()) {
            if (!bound->access(s,ins,ops,op,pos,read,write,loaded,work)) reads.conflict=true;
            // Width checks stop here. A va_list wrapper also needs
            // whole format/cursor copies reloaded through its own homes.
            if (pos>=8 && !write && (!bound->list || pos>=base_slot)) return;
        }
        if (s.original_first && m==ZYDIS_MNEMONIC_MOV && ins.address_width==64 &&
            v.mem.base==ZYDIS_REGISTER_RCX && v.mem.index==ZYDIS_REGISTER_NONE &&
            !v.mem.disp.value && (read || write) && v.size && v.size<=64 &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK))) first_address=true;
        // A callee may receive &slot through a register. A null
        // test, address calculation, or store-through is not a read
        // of the caller's bytes. Require an exact scalar MOV from
        // the original argument register before potential aliasing.
        if (s.intact && op==1 && m==ZYDIS_MNEMONIC_MOV && ins.address_width==64 &&
            v.actions==ZYDIS_OPERAND_ACTION_READ && (v.size==32 || v.size==64) &&
            v.mem.index==ZYDIS_REGISTER_NONE && !v.mem.disp.value &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(ops[0].reg.value)>=0) {
            const auto base=gpr_number(v.mem.base);
            if (base>=0 && (s.intact&(1u<<base)))
                for (unsigned i=0;i<4;++i) if (base==int(EntryReads::win[i]))
                    reads.pointed_bits[i]=std::max(reads.pointed_bits[i],static_cast<Byte>(v.size));
        }
        if (write) {
            const auto sp=s.relative[4];
            if (pos==unknown || sp==unknown || sp==none || (pos==none && s.frame_exposed) ||
                !v.size || v.size%8 || m==ZYDIS_MNEMONIC_BTC ||
                m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTS) s.reset_outgoing();
            else if (pos!=none) {
                submitted_value(s,ins,ops,op,pos);
                if (pos>=sp+32 && pos+int(v.size/8)<=0 &&
                    v.actions==ZYDIS_OPERAND_ACTION_WRITE && !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) &&
                    (m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,ops)))
                    s.outgoing|=StackMask::bytes(pos-sp-32,v.size/8);
            }
        }
        if (write && (pos==none || pos==unknown || pos+int(v.size/8)>base_slot)) {
            pointer.split();
            s.invalidate();
            s.uncertain_write();
        }
        const auto registers_dead=[&] {
            return !s.extra_xmm && !s.scratch_live &&
                std::ranges::none_of(s.live.lanes,[](Byte b){return b!=0;});
        };
        if (pos==none) {
            if (write && s.escaped) {
                s.invalidate_saves();
                s.bytes={};
                // An escaped write still opens the stack projection.
                // It cannot revive an entry register after all of its
                // physical lanes have already been killed.
                if (registers_dead()) late_index=true;
                else reads.complete=false;
            }
            return;
        }
        if (pos==unknown) reads.indexed=true;
        if (pos==unknown || !v.size || v.size%8 || m==ZYDIS_MNEMONIC_BTC ||
            m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BT) {
            if (write) {
                s.expose_frame();
                s.invalidate_saves();
                s.bytes={};
            }
            if (read && s.scratch_live) reads.conflict=true;
            // A dynamic frame index after every incoming register
            // has died (typically a local loop after a call) still
            // blocks stack closure. Keep tracking the exact register
            // reads on the remaining paths. Exclude home saves, the
            // sole physical transports omitted by the GPR mask.
            // A plain store cannot be the consumer. On a complete
            // table still visit the rest of the arm, and disallow the
            // projection if any later access might read an input.
            const bool store_only=fixed_tables && !check && !read && !s.scratch_live &&
                m==ZYDIS_MNEMONIC_MOV && v.actions==ZYDIS_OPERAND_ACTION_WRITE && v.size<=64;
            if (pos==unknown && (registers_dead() || store_only)) late_index=true;
            else reads.complete=false;
            return;
        }
        if (private_copies) private_copies->visit(reads,s,ins,ops,op,pos);
        scalar_access(s,ins,ops,op,pos);
        if (pos<0) frame_access(s,ins,ops,op,pos,read,write);
        const auto last=pos+int(v.size/8);
        if (s.scratch_live && (s.scratch==unknown || (pos<s.scratch+8 && last>s.scratch))) {
            if (s.scratch==unknown) {reads.conflict=true;return;}
            const auto lo=std::max(pos-s.scratch,0),hi=std::min(last-s.scratch,8);
            const auto mask=(1u<<hi)-(1u<<lo);
            if (read && (s.scratch_live&mask)) reads.conflict=true;
            if (v.actions&ZYDIS_OPERAND_ACTION_WRITE) s.scratch_live&=static_cast<Byte>(~mask);
        }
        if (pos<8 && last>0) {
            if (write || (path && read)) reads.conflict=true;
            return;
        }
        if (last<=base_slot) {
            // The four home slots are not initial stack arguments.
            // A read before a matching write is not ordinary Win64.
            if (pos>=8) {
                const auto mask=static_cast<U32>(((std::uint64_t{1}<<(v.size/8))-1)<<(pos-8));
                if (read && (mask&~s.home)) reads.conflict=true;
                if (v.actions&ZYDIS_OPERAND_ACTION_WRITE) s.home|=mask;
                // Saving to a home slot alone cannot establish use.
                // Carry the dependency through a matching reload.
                const auto first=unsigned(pos-8)/8;
                const bool low=!(pos%8) && v.size<=64;
                const auto copy=low && op<2 && m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
                    ops[op^1].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(ops[op^1].reg.value) : -1;
                for (auto i=first;i<4 && 8*int(i+1)<last;++i) {
                    const auto covered=(mask>>(8*i))&255u;
                    if (s.saved_alias[i] && (covered!=255 || (read && (op!=1 || copy<0))))
                        reads.buffer_exclusions|=s.saved_alias[i];
                    if (read && (v.actions&ZYDIS_OPERAND_ACTION_READ)) {
                        if (op==1 && copy>=0 && v.size>=32) {
                            auto moved=s.saved[i];
                            moved.intact_copy=false;
                            moved.kill(255u^covered);
                            s.copies[copy]=moved;
                            if (copy==EntryReads::win[i] && !(mask&~s.home)) {
                                bool original=true;
                                for (unsigned k=0;k<4;++k) if (covered&Copies::lane[k])
                                    original&=moved.source[k]==(1u<<(16+i));
                                if (original) s.restored[i]=static_cast<Byte>(covered);
                            }
                        } else if (m!=ZYDIS_MNEMONIC_MOV || copy>=0) {
                            s.saved[i].consume(reads,covered);
                        }
                    }
                    if (!write) continue;
                    if (bounds() && !op && copy==EntryReads::win[i] && v.size==64 && covered==255 &&
                        v.actions==ZYDIS_OPERAND_ACTION_WRITE && s.relative[copy]==none &&
                        !(reads.written_gpr&(1u<<copy))) s.homed|=Byte(1u<<i);
                    else s.homed&=Byte(~(1u<<i));
                    s.saved[i].kill(covered);
                    s.saved_alias[i]=0;
                    if (!op && copy>=0 && v.size>=32 && v.actions==ZYDIS_OPERAND_ACTION_WRITE) {
                        auto moved=s.copies[copy];
                        moved.kill(255u^covered);
                        s.saved[i].join(moved);
                        // A whole unconditional store replaces, rather
                        // than joins, a previous must-origin for va_arg.
                        if (v.size==64 && covered==255 && bounds() && bounds()->list)
                            s.saved[i].full=moved.full;
                        // Preserve the identity of a whole source across a
                        // home reload. captured is cleared by partial writes
                        // and disagreement, and never proves a free register.
                        if (v.size==64 && covered==255 && moved.full)
                            s.saved[i].captured=true;
                        if (v.size==64) s.saved_alias[i]=s.result_alias[copy];
                    }
                }
            }
            return;
        }
        pointer.written|=write;
        if (pos<base_slot || last>end_slot || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
            reads.conflict=true;
            return;
        }
        entry_write|=write;
        const auto i=(pos-base_slot)/8;
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) s.test_input(1u<<i);
        if (v.size>64 || pos%8+v.size/8>8) {
            // A bulk transfer can include padding, or be a save of a
            // single vector. Only the main lane analysis may split it.
            if (write) std::fill(s.bytes.begin()+i,s.bytes.begin()+(last-base_slot+7)/8,Byte{});
            reads.complete=false;
            return;
        }
        const auto mask=static_cast<Byte>(((1u<<(v.size/8))-1)<<(pos%8));
        if (read) {
            const auto live=static_cast<Byte>(mask&s.bytes[i]);
            if (live && table_tail && (!s.pristine || s.escaped || s.frame_exposed)) reads.complete=false;
            if (live) stack_scalars.address(i,v.size,!(pos%8) && live==mask &&
                v.actions==ZYDIS_OPERAND_ACTION_READ);
            if (v.actions&ZYDIS_OPERAND_ACTION_READ) reads.bytes[i]|=live;
            const auto dst=m==ZYDIS_MNEMONIC_MOV && op==1 && v.size>=32 && !(pos%8) &&
                live==mask && ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(ops[0].reg.value) : -1;
            if (dst>=0) {
                s.copies[dst].load(i,live,s.pristine && !s.escaped);
                if (s.table_inputs&(1u<<i)) s.table_regs|=1u<<dst;
                if ((pointer.wanted&(1u<<i)) && s.table_inputs &&
                    !s.escaped && live==255 && dst!=4 && ins.address_width==64 &&
                    v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                    pointer.reg=dst;
                    pointer.slot=1u<<i;
                }
                if (s.pristine && !s.escaped && !s.frame_exposed) reads.initial[i]|=live;
            } else {
                const auto used=static_cast<Byte>(!op && !(pos%8) ? live&tested_bytes(ins,ops) : live);
                reads.needed[i]|=used;
                if ((s.writes&Entry::Private) && !s.escaped && !(pos%8) && used==mask &&
                    (v.size==32 || v.size==64) &&
                    v.actions==ZYDIS_OPERAND_ACTION_READ && v.mem.base==ZYDIS_REGISTER_RSP &&
                    v.mem.index==ZYDIS_REGISTER_NONE && !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                    if (s.writes&Entry::Split) unresolved|=1u<<i;
                    else consumers|=1u<<i;
                }
                if (!(pos%8) && used==mask && (v.actions&ZYDIS_OPERAND_ACTION_READ) &&
                    s.pristine && !s.escaped && local_integer(s,ins)) reads.local_stack[i]|=used;
            }
            if (!(pos%8) && (v.size==32 || v.size==64) && (mask&s.bytes[i])==mask &&
                real_memory_source(ins,v.size)) reads.floating|=1u<<i;
        }
        if (write) s.bytes[i]&=static_cast<Byte>(~mask);
    }

    // A repeated operation cannot be audited as one nominal access.
    // Only a complete local interval excludes a read of entry bytes.
    // An unknown span, either cursor crossing the return address or a
    // possible escape leaves the layout open.
    bool repeat_access(Entry &s,const Ins &ins,bool &copy,int &length) {
        const auto m=ins.mnemonic;
        copy=m==ZYDIS_MNEMONIC_MOVSB || m==ZYDIS_MNEMONIC_MOVSW ||
             m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_MOVSQ;
        if (!copy && m!=ZYDIS_MNEMONIC_STOSB && m!=ZYDIS_MNEMONIC_STOSW &&
            m!=ZYDIS_MNEMONIC_STOSD && m!=ZYDIS_MNEMONIC_STOSQ) return false;
        if (s.relative[7]==none && (!copy || s.relative[6]==none)) return !s.escaped;
        const auto unit=ins.operand_width/8;
        if (ins.address_width!=64 || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) ||
            !unit || unit>8 || !s.repetitions ||
            *s.repetitions>unsigned(span)/unit || private_copies || s.scratch_live) return false;
        length=static_cast<int>(*s.repetitions)*unit;
        const auto inside=[&](int pos) {
            // After a call without a verified DF contract, both
            // iteration directions must stay inside the local frame.
            const auto back=s.clear_direction || !length ? 0 : length-unit;
            return pos==none || (pos!=unknown && pos-back>=s.relative[4] && pos+length<=0);
        };
        if (!inside(s.relative[7]) || (copy && !inside(s.relative[6]))) return false;
        if (length) s.expose_frame();
        return !s.escaped;
    }

    // Keep this stricter than scalar_result. An implicit or partial
    // write, or one that merely recycles the old RAX, cannot by
    // itself prove an integer result on this predecessor.
    static Byte accumulator_write(Byte live,const Ins &ins,const Operand *v,unsigned i) {
        const auto &a=v[i];
        if (!(a.actions&ZYDIS_OPERAND_ACTION_WRITE)) return 0;
        if (a.size<32)
            return !i && a.reg.value==ZYDIS_REGISTER_AL && ins.meta.category==ZYDIS_CATEGORY_SETCC ? 1 : 0;
        if (ins.mnemonic==ZYDIS_MNEMONIC_CDQE) return live;
        if (i || ins.operand_count_visible<2) return 0;
        if (direct_gpr_literal(ins,v)) return 15;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX:
        case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
            return v[1].type==ZYDIS_OPERAND_TYPE_MEMORY ? 15 : 0;
        case ZYDIS_MNEMONIC_LEA:
            return v[1].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1].mem.base==ZYDIS_REGISTER_RIP ? 15 : 0;
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
            return (a.actions&ZYDIS_OPERAND_ACTION_READ) ? live : 0;
        case ZYDIS_MNEMONIC_IMUL:
            return ((a.actions&ZYDIS_OPERAND_ACTION_READ) ||
                (ins.operand_count_visible==3 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                 v[1].reg.value==a.reg.value && v[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                 v[2].imm.value.u)) ? live : 0;
        default: return 0;
        }
    }

    // Distinguish a possible pass-through on one exit from actual
    // scalar work on another. Track only whole, unmasked transfers.
    // The caller still has to prove all four returned lanes dead.
    void vector_access(const Entry &s,const Ins &ins,const Operand *v) {
        if (reads.touches_xmm0 && other_vector) return;
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) {
            reads.vector_operand=reads.touches_xmm0=other_vector=true;
            return;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto reg=xmm_id(v[i].reg.value);
            if (reg<0) continue;
            reads.vector_operand=true;
            if (reg!=0) continue;
            reads.touches_xmm0=true;
            if (i<2 && ins.operand_count_visible==2 && ins.address_width==64 &&
                v[0].size==128 && v[1].size==128 && xmm_full_copy(ins) &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                if (!i && xmm_load_copy(ins,v) && s.address(ins,v[1])==none) {
                    vector_load=true;
                    return;
                }
                if (i && xmm_store_copy(ins,v) && v[0].mem.base==ZYDIS_REGISTER_RSP &&
                    v[0].mem.index==ZYDIS_REGISTER_NONE && v[0].mem.disp.value>=int(win64_abi.shadow) &&
                    s.relative[4]>=-span && win64_abi.call_frame(s.relative[4]) &&
                    v[0].mem.disp.value<=-16-s.relative[4] &&
                    !VectorOrigins::read(s.lanes.regs[0],15)) {
                    frame_store=true;
                    return;
                }
            }
            other_vector=true;
            return;
        }
    }

    // The index is a machine value at this exact use. Unlike the
    // register equations, the frame and initialised bytes depend on
    // the incoming transfer and must be checked again on each visit.
    // Substitute only intact entry words in call-specific proofs.
    std::optional<U32> input_word(const Entry &s,const Ins &ins,const Operand *v) const {
        auto *frames=bounds();
        if (!frames || frames->current || !frames->inputs || !frames->inputs->word_mask ||
            level || !s.pristine || s.escaped || ins.address_width!=64 || ins.operand_count_visible!=2 ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            v[1].size!=32 || v[1].actions!=ZYDIS_OPERAND_ACTION_READ ||
            v[1].mem.base!=ZYDIS_REGISTER_RSP || v[1].mem.index!=ZYDIS_REGISTER_NONE ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
        const int p=s.address(ins,v[1]);
        if (p<base_slot || p>=end_slot || (p%8)) return {};
        const auto n=unsigned(p-base_slot)/8;
        if (!(frames->inputs->word_mask&(1u<<n)) || (s.bytes[n]&15)!=15) return {};
        return frames->inputs->words[n];
    }

    bool local_index(const Entry &s,U32 ip,const Ins &ins,const Operand &v,int base,int &address) {
        const auto &mem=v.mem;
        const auto id=gpr_number(mem.index),sp=s.relative[4];
        const auto extent=bounds();
        if (id<0 || id==4 || base<0 || sp<-span || s.relative[base]<-span || s.relative[id]!=none ||
            !mem.scale || mem.scale>8 || mem.disp.value < -span || mem.disp.value>span ||
            !v.size || v.size%8 || ins.address_width!=64 ||
            (v.actions!=ZYDIS_OPERAND_ACTION_READ && v.actions!=ZYDIS_OPERAND_ACTION_WRITE) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
            (!extent && ((base!=4 && base!=5 && (!fixed_tables || s.relative[base]>=0)) || v.size>64))) return false;

        const auto pos=graph().index_at(ip);
        if (!extent && previous.empty()) {
            if (!level && !check && !path && !return_entry && pos<seen.size() && seen[pos]!=Indexed) {
                seen[pos]=Indexed;
                indices.push_back({pos,unsigned(id)});
            }
            return false;
        }
        auto it=std::ranges::lower_bound(indices,pos,{},&IntegerDemand::position);
        if (it==indices.end() || it->position!=pos) {
            if (!extent) return false;
            const auto at=it-indices.begin();
            it=indices.insert(it,IntegerDemand{pos,unsigned(id)});
            auto w=windows.insert(windows.begin()+at,IndexWindow{});
            if (!level && !extent->current && !extent->actual.loads.empty() &&
                s.relative[base]>=base_slot && v.actions==ZYDIS_OPERAND_ACTION_READ) {
                const auto preserves=[&](unsigned i,unsigned reg,const Ins &call) {
                    if (!(win64_abi.preserved_gpr()&(1u<<reg)) || !call.raw.imm[0].is_relative) return false;
                    const auto &op=graph().instructions[i];
                    for (const auto &child:extent->pending) {
                        if (!work) return false;
                        --work;
                        if (child.site==op.ip && child.target==op.target && !child.parent) {
                            extent->obligations[op.ip]|=1u<<reg;
                            return true;
                        }
                    }
                    return false;
                };
                // A concrete count can make the backedge infeasible.
                // Use only the exact effective address in this case.
                if (!entered_registers(image,graph(),{&*it,1},extent->actual,work,preserves) ||
                    it->value.is_bottom() || it->value.lo!=it->value.hi) {
                    *it=IntegerDemand{pos,unsigned(id)};
                    if (!entered_registers(image,graph(),{&*it,1},{},work,{},{&*w,1})) return false;
                }
            } else if (!entered_registers(image,graph(),{&*it,1},{},work,{},{&*w,1})) return false;
        }
        if (it->reg!=unsigned(id)) return false;
        const auto &window=windows[it-indices.begin()];
        const auto &x=it->value;
        if (x.is_bottom()) return false;
        const bool guarded=window.first<=window.last;
        const auto lo=std::bit_cast<std::int64_t>(guarded ? std::min(x.lo,window.first) : x.lo);
        const auto hi=std::bit_cast<std::int64_t>(guarded ? std::max(x.hi,window.last) : x.hi);
        if (lo>hi || lo<-span || hi>span || (!extent && lo<0)) return false;
        const auto origin=s.relative[base]+mem.disp.value;
        const auto first=origin+lo*mem.scale;
        const auto last=origin+hi*mem.scale;
        const auto end=last+v.size/8;
        if (first<sp || end>span) return false;
        if (extent) {
            // Even a constant SIB expression can reload a saved pointer.
            // Only nonsingleton, non-aliasing ranges skip the exact access.
            if (first==last) {address=int(first); return false;}
            if (!s.excludes_spills(int(first),int(end),work)) return false;
            if (first>=8 && v.actions==ZYDIS_OPERAND_ACTION_READ)
                return extent->covers(s.relative[base],int(first),unsigned(end-first),work);
        }
        if (end>0) return false;
        const auto overlaps=[&](const Entry::FrameCopy &saved) {
            return saved.mask && end>saved.pos && first<saved.pos+(saved.mask==255 ? 8 : 4);
        };
        if (v.actions==ZYDIS_OPERAND_ACTION_READ && (std::ranges::any_of(s.frame,overlaps) ||
            std::ranges::any_of(s.scalar_saves,overlaps))) return false;
        if (!guarded || v.actions!=ZYDIS_OPERAND_ACTION_READ ||
            (first>=s.fill_first && end<=s.fill_end)) return true;
        // Individual stores can cover a table with padding. Test only
        // the lanes read, but include the entire advertised window.
        for (auto at=first;at<=last;at+=mem.scale) {
            if (!work) return false;
            --work;
            const auto bytes=StackMask::bytes(at-sp-32,v.size/8);
            if (!bytes || (bytes&~s.outgoing)) return false;
        }
        return true;
    }

    bool transfer(Entry &s,U32 ip,const Ins &ins,const Operand *v,bool head) {
        s.imports.step(image,ip,ins,v);
        const auto m=ins.mnemonic;
        const auto n=ins.operand_count_visible;
        if (address_hint(ins)) return true;
        const bool repeat=ins.meta.category==ZYDIS_CATEGORY_STRINGOP && (ins.attributes&ZYDIS_ATTRIB_HAS_REP);
        const int src=s.relative[6],dst=s.relative[7];
        bool copy=false;
        int length=0;
        if (repeat && (!s.pointers.empty() || !repeat_access(s,ins,copy,length))) return false;
        if (repeat) {
            s.reset_outgoing();
            if (!previous.empty() && length && dst!=none && s.clear_direction) {
                s.fill_first=dst;
                s.fill_end=dst+length;
            }
        }
        if (s.extra_xmm && win64_extended_xmm_read(ins,v,s.extra_xmm)) {
            reads.conflict=true;
            return false;
        }
        consume(s,ins,v,head && !level && !other_transfer);
        vector_access(s,ins,v);
        s.lanes.step(reads,ins,v);
        EntryReads::Registers used;
        if (!registers.inspect(image,{ip,UINT32_MAX,ins.length,Flow::Next},s.live,ins,v,&used)) return false;
        for (unsigned i=0;i<used.count;++i) {
            const auto &u=used.uses[i];
            if (!u.id && !u.index && m==ZYDIS_MNEMONIC_PUSH && v[0].size==64 &&
                !s.scratch_live && verified_push_allocation(image,first,end,ip+ins.length,s.relative[4])) {
                s.scratch=plus(s.relative[4],-8);
                s.scratch_live=255;
                continue;
            }
            if (u.id>=16) {
                const auto id=u.id-16;
                const auto bits=xmm_numeric_source_bits(ins);
                reads.xmm[id]|=static_cast<Byte>(u.live);
                if ((bits==32 && u.live==1) || (bits==64 && u.live==3))
                    reads.typed|=static_cast<Byte>(1u<<id);
            } else {
                const auto &bank=EntryReads::win;
                const auto at=std::ranges::find(bank,u.id);
                if (at==bank.end()) {
                    // A genuine extra input is incompatible with an
                    // ordinary Win64 positional call.
                    reads.conflict=true;
                    return false;
                }
                // Saving an incoming register to its own home does not
                // establish use of an otherwise dead parameter.
                const auto ordinal=static_cast<unsigned>(at-bank.begin());
                if (u.index==1 && m==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    s.address(ins,v[0])==8+8*int(ordinal)) {
                    reads.saved_home|=static_cast<Byte>(1u<<ordinal);
                    continue;
                }
                reads.gpr[ordinal]|=static_cast<Byte>(u.live);
            }
        }
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_width!=64 || !n || v[0].type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
            auto *frame=bounds();
            if (frame && m==ZYDIS_MNEMONIC_PUSH && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int id=gpr_number(v[0].reg.value);
                if (id>=0 && (win64_abi.preserved_gpr()&(1u<<id)) &&
                    ((frame->required&(1u<<id)) || s.relative[id]!=none)) {
                    if ((s.changed&(1u<<id)) || s.relative[id]!=frame->active().registers[id] ||
                        s.relative[4]<-span+8 || !s.excludes_spills(s.relative[4]-8,s.relative[4],work)) return false;
                    s.pushed.emplace_back(s.relative[4]-8,id);
                }
            }
            if (m==ZYDIS_MNEMONIC_POP) {
                const auto id=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(v[0].reg.value) : -1;
                if (id<0 || id==4 || !s.excludes_spills(s.relative[4],s.relative[4]+8,work)) return false;
                if (s.scratch_live && s.relative[4]==s.scratch) {
                    // A POP can recycle an unused allocation. Only the
                    // discarded value in a volatile register is harmless.
                    if (!id || win64_nonvolatile_gpr(v[0].reg.value) || ip+ins.length>=end) return false;
                    const auto next=image.at(ip+ins.length,true);
                    if (next.empty() || next[0]!=0xc3) return false;
                    s.scratch_live=0;
                }
                s.scalar&=~(1u<<id);
                s.image_loads&=~(1u<<id);
                if (!id) s.accumulator=0;
                s.allocator&=~(1u<<id);
                s.invalidate(1u<<id);
                s.relative[id]=none;
                if (!s.pushed.empty() && s.pushed.back().first==s.relative[4]) {
                    if (!frame || s.pushed.back().second!=id) return false;
                    s.relative[id]=frame->active().registers[id];
                    s.changed&=~(1u<<id);
                    s.pushed.pop_back();
                }
                s.result_alias[id]=0;
            }
            s.relative[4]=plus(s.relative[4],m==ZYDIS_MNEMONIC_PUSH ? -8 : 8);
            s.allocator&=~(1u<<4);
            s.release_frame();
            return s.relative[4]!=unknown && s.relative[4]<=0;
        }
        int dest=none;
        stack_scalars.load=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY || m==ZYDIS_MNEMONIC_LEA) continue;
            const int base=gpr_number(a.mem.base);
            // A field read before any split, call or store through
            // the first pointer is positive evidence even if a later
            // path escapes. A conditional load or LEA cannot prove it.
            if (head && !level && !owner && !path && !other_transfer && !(s.modified&1) &&
                i<n && a.actions==ZYDIS_OPERAND_ACTION_READ && (a.size==32 || a.size==64) &&
                ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
                 m==ZYDIS_MNEMONIC_ADD) &&
                ins.address_width==64 && a.mem.base==ZYDIS_REGISTER_RCX && a.mem.index==ZYDIS_REGISTER_NONE &&
                (s.intact&(1u<<EntryReads::win[0])) &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) reads.first_load=true;
            const auto exact=path ? path->position(i) : std::nullopt;
            const bool load=i==1 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                            m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD);
            const bool store=!i && m==ZYDIS_MNEMONIC_MOV && a.actions==ZYDIS_OPERAND_ACTION_WRITE;
            const int from=store && n==2 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER ?
                gpr_number(v[1].reg.value) : -1;
            int pos=exact ? *exact : s.address(ins,a);
            const bool indexed=pos==unknown && !private_copies && !s.scratch_live &&
                (load || store || (bounds() && a.actions==ZYDIS_OPERAND_ACTION_READ)) &&
                (from<0 || s.relative[from]==none) && a.mem.index!=ZYDIS_REGISTER_NONE &&
                local_index(s,ip,ins,a,base,pos);
            // An indexed store stays inside the verified allocation
            // but can still overlap any of our private snapshots.
            if (indexed && store) {
                s.reset_outgoing();
                s.expose_frame();
            }
            if (!repeat && !indexed) access(s,ins,v,i,pos,dest);
            if (base>=0) {
                const auto alias=s.result_alias[base];
                if ((a.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (i || !fixed_memory_assignment(ins,v)))
                    s.prior_contents|=static_cast<Byte>(alias&~s.modified);
                if (a.actions&ZYDIS_OPERAND_ACTION_WRITE) s.modified|=alias;
            }
            if (!i && n>=2 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==64 &&
                (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto id=gpr_number(v[1].reg.value);
                if (id>=0 && s.relative[id]!=none) s.expose_frame();
                if (id>=0 && !bounds()) s.capture(s.relative[id]);
            }
        }
        if (stack_scalars.load || s.stack_values.live) stack_scalars.consume(s.stack_values,ins,v);
        reads.scalar_slots|=stack_scalars.numeric;
        reads.scalar_conflict|=static_cast<std::uint16_t>(stack_scalars.conflict);
        Byte result=0;
        bool independent=false,allocator=false,image_load=false;
        if (n>=2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==64) {
            const auto index=gpr_number(v[0].reg.value);
            if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (const auto id=gpr_number(v[1].reg.value);id>=0) {
                    dest=s.relative[id];
                    result=s.result_alias[id];
                    independent=(s.scalar&(1u<<id))!=0;
                    allocator=(s.allocator&(1u<<id))!=0;
                }
            } else if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto pos=s.address(ins,v[1]);
                if (pos>=8 && pos<base_slot && !(pos%8)) result=s.saved_alias[(pos-8)/8];
                const auto &src=v[1].mem;
                if (ins.address_width==64 && src.index==ZYDIS_REGISTER_NONE &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                    if (src.base==ZYDIS_REGISTER_RIP) {
                        const auto rva=std::int64_t(ip)+ins.length+src.disp.value;
                        image_load=rva>0 && rva+8<=image.pe.image_size;
                    } else if (const auto base=gpr_number(src.base);base>=0)
                        image_load=(s.image_loads&(1u<<base))!=0;
                }
            } else if (m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                dest=s.address(ins,v[1]);
                independent=v[1].mem.base==ZYDIS_REGISTER_RIP;
                const auto base=gpr_number(v[1].mem.base);
                if (base>=0 && v[1].mem.index==ZYDIS_REGISTER_NONE &&
                    !v[1].mem.disp.value && ins.address_width==64)
                    result=s.result_alias[base];
            } else if (index==4 && s.allocation && m==ZYDIS_MNEMONIC_SUB &&
                       v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RAX)
                dest=plus(s.relative[4],-int(s.allocation));
            else if (index>=0 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                     v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.s>=-span &&
                     v[1].imm.value.s<=span) {
                dest=plus(s.relative[index],(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*v[1].imm.value.s);
                if (bounds() && dest!=none && index!=4 && !derived(s,s.relative[index],dest)) return false;
            } else if (index>=0 && (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_READ) && s.relative[index]!=none)
                dest=unknown;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(a.reg.value);
            if (id<0) continue;
            int value=i ? none : dest;
            if (!id) s.accumulator=accumulator_write(s.accumulator,ins,v,i);
            const bool conditional=(a.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)!=0;
            if (conditional && !i && id!=4 && a.size==64 && fixed_tables && !check &&
                ins.meta.category==ZYDIS_CATEGORY_CMOV && n==2 &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v[1].reg.value)>=0) {
                value=Entry::merged_address(s.relative[id],s.relative[gpr_number(v[1].reg.value)],true);
            } else if ((conditional || a.size<32) && s.relative[id]!=value) value=unknown;
            if (path && id!=4) {
                if (const auto position=path->relative(id)) value=*position;
            }
            if (direct_first() && id!=4 && value>=0 && !s.initialized_home(value)) return false;
            if (value!=none && id!=4 && id!=5) s.expose_frame();
            s.relative[id]=value;
            auto &alias=s.result_alias[id];
            s.invalidate(1u<<id);
            if (a.size<32 || conditional) reads.buffer_exclusions|=alias;
            alias=!i && !conditional && a.size==64 ? result : 0;
            if (id==4 && (value==unknown || value==none || value>0)) return false;
            if (id==4) s.release_frame();
            // SETcc alone leaves the upper bytes of a pointer intact.
            // Whole-register copies can, however, relay a zero-extended
            // scalar across both a join and a preserving register.
            const auto mask=1u<<id;
            if (!i && image_load && !conditional) s.image_loads|=mask;
            else s.image_loads&=~mask;
            if (!i && allocator && !conditional) s.allocator|=mask;
            else s.allocator&=~mask;
            if (!i && !conditional && (a.size==32 || independent ||
                m==ZYDIS_MNEMONIC_MOVZX || direct_gpr_literal(ins,v)==0)) s.scalar|=mask;
            else if (a.size>=32) s.scalar&=~mask;
        }
        if (repeat) {
            const auto advance=[&](int pos) {
                return length && !s.clear_direction && pos!=none ? unknown : plus(pos,length);
            };
            s.relative[7]=advance(dst);
            if (copy) s.relative[6]=advance(src);
            s.relative[1]=none;
            s.uncertain_write(dst!=none && dst!=unknown);
            s.invalidate();
        }
        s.allocation=0;
        reads.escaped|=s.escaped;
        reads.local_escape|=s.escaped;
        reads.nonhome_escape|=s.nonhome_escape;
        return !reads.conflict;
    }

    void follow(Entry s,std::int64_t target,unsigned depth) {
        if (private_path) return;
        other_transfer=other_vector=true;
        // A direct tail transfer has no pushed return address. Carry
        // surviving entry bytes, not the other function's prototype.
        if (!work || depth>=2 || s.relative[4] || s.escaped || target<=0 || target>UINT32_MAX ||
            image.vectorcall_entry(static_cast<U32>(target))) {
            reads.complete=false;
            return;
        }
        const auto pc=static_cast<U32>(target);
        bool plain=false;
        const auto last=audit_end(image,pc,plain);
        if (!last || (pc<end && *last>first) || (check && abi_at(image,pc).id!=AbiId::Win64)) {
            reads.complete=false;
            return;
        }
        EntryFlow child{image,pc,*last,work};
        child.check=check;
        // A tail shares the original stack. Check the actual incoming
        // byte range in the child, exactly as for a local successor.
        child.fixed_tables=fixed_tables && !check;
        child.return_entry=return_entry;
        child.echo_position=echo_position;
        if (!owner) child.links=links;
        child.link_limit=link_limit;
        // The checked root owns no reusable tail facts. A local table
        // at a direct tail may still use the same discovery allowance,
        // carrying this exact incoming state through the whole child.
        if (tables && plain && (fixed_tables || (s.pristine && !s.frame_exposed && !s.scratch_live &&
            std::ranges::count(s.relative,none)==std::ssize(s.relative)-1)) &&
            abi_at(image,first).id==AbiId::Win64 && abi_at(image,pc).id==AbiId::Win64) {
            child.tables=tables;
            auto &tails=tables->tails;
            const auto it=std::ranges::find(tails,FlowRange{pc,*last},[](const auto &t){return t->range;});
            if (it!=tails.end()) {
                if ((*it)->ops.size()>work) {work=0;reads.complete=false;return;}
                child.local=std::move(*it);
                tails.erase(it);
            }
        }
        s.homed=0;
        child.walk(s,depth+1);
        const auto &more=child.reads;
        if (tables && child.table_tail && more.complete)
            tables->tails.push_back(std::move(child.local));
        if (child.fixed_tables) {
            possible_input_read|=child.possible_input_read;
            late_index|=child.late_index;
        }
        reads.complete&=more.complete;
        reads.conflict|=more.conflict;
        reads.terminated|=more.terminated;
        // A restored tail has the same return address. A checked leaf
        // ending in RET witnesses a real exit, never a recursive call
        // back into this body or a continuation beyond an open edge.
        if (more.complete && more.normal && !more.conflict && !more.escaped &&
            !more.self_call && !child.other_transfer)
            reads.independent_return|=more.independent_return;
        if (more.normal) returning(more.returned_storage,more.allocator_result,more.status_bytes);
        reads.touches_xmm0|=more.touches_xmm0;
            reads.vector_operand|=more.vector_operand;
        reads.written_gpr|=more.written_gpr;
        reads.buffer_exclusions|=more.buffer_exclusions;
        reads.scalar_result|=more.scalar_result;
        if (more.through) reads.image_receiver=(!reads.through || reads.image_receiver) && more.image_receiver;
        reads.through|=more.through;
        if (!owner && child.links) {
            links=std::move(child.links);
            links->owner=first;
            reads.untraced|=more.untraced;
        } else reads.untraced|=more.through;
        reads.return_lanes|=more.return_lanes;
        reads.return_kinds|=more.return_kinds;
        reads.saved_home|=more.saved_home;
        reads.prior_contents|=more.prior_contents;
        reads.modified|=more.modified;
        reads.self_call|=more.self_call;
        recursive_conflict|=more.self_call;
        reads.escaped|=more.escaped;
        reads.nonhome_escape|=more.nonhome_escape;
        reads.typed|=more.typed;
        reads.floating|=more.floating;
        reads.scalar_slots|=more.scalar_slots;
        reads.scalar_conflict|=more.scalar_conflict;
        for (unsigned i=0;i<reads.gpr.size();++i) {
            reads.gpr[i]|=more.gpr[i];
            reads.demanded[i]|=more.demanded[i];
            reads.xmm[i]|=more.xmm[i];
            reads.numeric[i]|=more.numeric[i];
            reads.exponent[i]|=more.exponent[i];
            reads.consumed[i]|=more.consumed[i];
        }
        for (unsigned i=0;i<reads.bytes.size();++i) {
            reads.bytes[i]|=more.bytes[i];
            reads.needed[i]|=more.needed[i];
        }
    }

    bool prologue_probe(Entry &s,U32 ip,const Ins &ins) const {
        if (ip-first>=255 || ins.length!=5 || !ins.raw.imm[0].is_relative ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return false;
        const auto next=ip+ins.length;
        const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
        if (dest<=0 || dest>UINT32_MAX || (dest>=first && dest<end)) return false;
        const auto seq=image.at(next,true);
        if (seq.size()<3 || seq[0]!=0x48 || (seq[1]!=0x29 && seq[1]!=0x2b) ||
            seq[2]!=(seq[1]==0x29 ? 0xc4 : 0xe0)) return false;
        const auto frame=image.fixed_stack_allocation(ip,true);
        if (!frame || frame->begin!=first || frame->end!=end || frame->body<next+3 ||
            frame->bytes>span || !verified_probe_body(image,static_cast<U32>(dest))) return false;
        s.allocation=frame->bytes;
        return true;
    }

    // A recursive caller already has a checked graph. Reuse the
    // destinations, but never take its current call annotation as
    // evidence of an input. A conditional table is not a closed set.
    bool dispatch(unsigned id,U32 ip,const Entry &s) {
        const auto &switches=owner ? owner->switches : local->switches;
        const auto it=switches.find(ip);
        if (it!=switches.end()) {
            const auto &table=it->second;
            if (owner || fixed_tables) {
                if (table.possible() || table.roots_only || !table.other_local.empty()) return false;
            } else if (!prefix) {
                const auto [row,inserted]=deferred.try_emplace(id,s);
                if (inserted && table.distinct_targets>work) return false;
                if (!inserted) row->second.join(s,reads.buffer_exclusions,false);
                return true;
            }
            if (!complete_table(id,table)) return false;
        } else {
            if (!owner) return false;
            const auto jump=owner->jumps.find(ip);
            if (jump==owner->jumps.end() || jump->second.empty() ||
                !std::ranges::all_of(jump->second,[&](U32 target) {
                    return target>=first && target<end && graph().block_at(target)!=FunctionCFG::absent;
                })) return false;
        }
        stopped=false;
        return true;
    }

    bool complete_table(unsigned id,const SwitchTable &table) const {
        unsigned count=0;
        const auto &cfg=graph();
        cfg.successors(id,[&](unsigned dest) {
            const auto ip=cfg.instructions[cfg.blocks[dest].first].ip;
            if (ip>=first && ip<end) ++count;
        });
        return count && count==table.distinct_targets;
    }

    // First close ordinary successors. The shared solver will seed
    // exactly these held transfers without replaying their instructions.
    std::map<unsigned,Entry> *resume() {
        if (deferred.empty() || !reads.complete || late_index || !work) return nullptr;
        prefix=reads;
        if (tables && !level && !pointer.written && reads.bytes[0] && reads.needed==reads.bytes) {
            unsigned gaps=0;
            for (unsigned i=1;i<reads.bytes.size();++i) {
                if (!reads.bytes[i]) gaps|=1u<<i;
                else pointer.wanted=gaps;
            }
        }
        if (links) prefix->links=std::make_shared<const WinReadLinks>(*links);
        const auto &cfg=graph();
        for (const auto &[id,state]:deferred) {
            const auto ip=cfg.instructions[cfg.blocks[id].last].ip;
            if (!complete_table(id,local->switches.at(ip))) {
                reads.complete=false;
                return nullptr;
            }
        }
        return &deferred;
    }

    // Until the static rows already outnumber the remaining credit a
    // full result takes precedence. Only then spend the same allowance
    // checking that no guard already forces a narrower selection.
    void check_pointers() {
        const auto &cfg=graph();
        const auto open=[&](unsigned id) {
            const auto incoming=cfg.predecessors(id);
            if (incoming.size()!=1) return false;
            const auto last=cfg.blocks[incoming.front()].last;
            const auto &op=cfg.instructions[last];
            if (op.flow==Flow::IndirectJump) return local->switches.contains(op.ip);
            return op.flow==Flow::Conditional && !known_path(image,*local,cfg,first,last,work).direction && work;
        };
        if (open(pointer.block) && std::ranges::all_of(local->switches,[&](const auto &item) {
                const auto pos=cfg.index_at(item.first);
                return pos!=FunctionCFG::absent && open(cfg.owner[pos]);
            })) pointer.verified=pointer.wanted;
        pointer.wanted=0;
    }

    // A predecessor bypassing the selector proof invalidates only
    // table-dependent observations, including their forwarding links.
    void check_tables() {
        if (!prefix) return;
        for (const auto pc:local->labels) note_switch_entry(local->switches,pc);
        if (reads.complete && close_input_switches(image,local->switches,first,false)) return;
        // On exhaustion retain only witnessed interior words from
        // verified tables. No tail extension, register facts, links or
        // absence proof can come from the unfinished transfer.
        if (!work && pointer.verified && !pointer.written && prefix->normal && !prefix->returned_storage &&
            !reads.conflict && !reads.escaped && !reads.indexed && !reads.returned_storage &&
            !reads.self_call && !reads.floating && !reads.scalar_slots &&
            std::ranges::all_of(local->switches,[](const auto &p){return p.second.closed_cases();})) {
            auto expected=prefix->bytes;
            for (auto slots=pointer.verified;slots;slots&=slots-1) expected[std::countr_zero(slots)]=255;
            if (reads.bytes==expected && reads.needed==expected)
                prefix->table_addresses=static_cast<std::uint16_t>(pointer.verified);
        }
        const auto conflict=reads.conflict;
        reads=*prefix;
        reads.complete=false;
        reads.conflict|=conflict;
        links.reset();
    }

    bool joins(U32 pc) const {
        return local && std::ranges::binary_search(local->labels,pc);
    }

    // A self edge cannot establish its own input count. Independently
    // verify only the re-submission: a straight fall-through sequence
    // since a different call, no jump into the sequence, a full plain
    // setter per position, no vector alternative, no possible fifth
    // position. The ordinary read proof must still match every byte.
    std::array<Byte,4> recursive_bank(U32 pc,int sp) {
        if (sp==unknown || sp==none || !win64_abi.call_frame(sp)) return {};
        std::array<Byte,4> bank{};
        const auto &cfg=graph();
        const auto scan=[&](const Win64Setup &op) {
            const auto &ins=op.ins;
            if (terminal_instruction(ins,image.pe.subsystem)) return false;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=op.ops[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto &m=v.mem;
                    if (m.base!=ZYDIS_REGISTER_RSP || m.index!=ZYDIS_REGISTER_NONE || ins.address_width!=64 ||
                        m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS || m.disp.value<40 ||
                        !v.size || m.disp.value>-sp-int(v.size/8)) return false;
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto id=gpr_number(v.reg.value);
                    if (id==4 || xmm_id(v.reg.value)>=0) return false;
                    const auto ordinal=win64_abi.ordinal(id);
                    if (ordinal<0) continue;
                    if (i || !op.integer_move() || bank[ordinal]) return false;
                    bank[ordinal]=static_cast<Byte>(v.size);
                }
            }
            return true;
        };
        const auto *call=Win64Setup::before(image,cfg,cfg.index_at(pc),win64_helper_limit,work,
                                            scan,nullptr,local.get());
        if (!call || !bank[0]) return {};
        const auto source=cfg.micro_ir().read(image,call->ip,call->length);
        if (!source || !source.ins->raw.imm[0].is_relative || !source.ins->raw.imm[0].value.s ||
            source.ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
        const auto dest=std::int64_t(call->ip)+call->length+source.ins->raw.imm[0].value.s;
        if (dest<=0 || dest>UINT32_MAX || (dest>=first && dest<end)) return {};
        return bank;
    }

    // A self-recursive reduction may keep its accumulator in a
    // nonvolatile vector or save it through a private stack slot.
    // Require a complete new integer bank at every self edge and
    // an independent normal return. A saved input can substitute
    // only for its own ordinal, with the same exact reload.
    unsigned recursive_scalar(U32 pc,int sp,const std::array<Byte,4> &bank) {
        const auto &cfg=graph();
        const auto site=cfg.index_at(pc);
        if (sp==unknown || sp==none || !win64_abi.call_frame(sp) || joins(pc) ||
            site==FunctionCFG::absent || cfg.instructions[site].length!=5 || !work) return 0;
        --work;
        const auto frame=image.fixed_stack_allocation(pc);
        if (!frame || frame->begin!=first || frame->end!=end || frame->outgoing()<32 ||
            frame->bytes>unsigned(-sp) || frame->probe_call) return 0;
        const auto stop=work-std::min(work,win64_helper_limit);
        struct Save {ZydisRegister reg; int off; unsigned bits; bool loaded=false;};
        std::vector<Save> stores;
        unsigned assigned=0,homes=0;
        auto start=pc;
        const auto scan=[&](const Win64Setup &op) {
            const auto &ins=op.ins;
            const auto *v=op.ops;
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) return true;
            if (ins.operand_count_visible!=2 || (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)))
                return false;
            const auto &a=v[0],&b=v[1];
            if (b.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                (a.size!=32 && a.size!=64)) return false;
            const auto id=gpr_number(b.reg.value);
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto i=win64_abi.ordinal(op.destination());
                if (id<0 || i<0 || !op.integer_move() || bank[i]!=a.size || (assigned&(1u<<i))) return false;
                assigned|=1u<<i;
                return true;
            }
            if (!frame_slot(a,ins.address_width) || a.mem.base!=ZYDIS_REGISTER_RSP ||
                (id<0 ? !xmm_store_copy(ins,v) : ins.mnemonic!=ZYDIS_MNEMONIC_MOV || id==4) ||
                a.mem.disp.value<32 || a.mem.disp.value>INT_MAX-8) return false;
            const int off=static_cast<int>(a.mem.disp.value);
            if (off%int(a.size/8)) return false;
            if (unsigned(off)+a.size/8>frame->outgoing()) {
                const auto pos=sp+off;
                if (pos<8 || pos>=base_slot || pos%8 || a.size!=64) return false;
                const auto i=unsigned(pos/8-1);
                if (i>=2 || id!=int(EntryReads::win[i]) || bank[i]!=64) return false;
                homes|=1u<<i;
            }
            for (const auto &prev:stores)
                if (prev.reg==b.reg.value || (prev.off<off+int(a.size/8) && off<prev.off+int(prev.bits/8)))
                    return false;
            stores.push_back({b.reg.value,off,a.size});
            return true;
        };
        Win64Setup::before(image,cfg,site,win64_helper_limit,work,[&](const Win64Setup &op) {
            if (!scan(op)) return false;
            start=op.flow.ip;
            return true;
        },nullptr,local.get());
        if (start>first && !joins(start)) return 0;
        const auto head=cfg.block_at(start);
        if (head>=aliases.size() || !assigned || (assigned&homes)) return 0;
        for (unsigned i=0;i<4;++i) {
            const auto bit=1u<<i;
            if (bool(bank[i])!=bool((assigned|homes)&bit)) return 0;
            if ((homes&bit) && !(aliases[head]&bit)) return 0;
        }
        unsigned pending_saves=static_cast<unsigned>(stores.size());
        for (unsigned i=site+1;i<cfg.instructions.size() && work>stop;++i) {
            const auto &op=cfg.instructions[i],&prev=cfg.instructions[i-1];
            if (joins(op.ip) || prev.ip+prev.length!=op.ip) return 0;
            --work;
            const auto operation=cfg.micro_ir().read(image,op.ip,op.length);
            if (!operation) return 0;
            const auto &ins=*operation.ins;
            const auto *v=operation.operands.data();
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (ins.operand_count_visible!=2 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
                return 0;
            const auto &a=v[0],&b=v[1];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER) return 0;
            if (pending_saves) {
                if (!frame_slot(b,ins.address_width) || b.mem.base!=ZYDIS_REGISTER_RSP ||
                    (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_load_copy(ins,v)) ||
                    a.reg.value==ZYDIS_REGISTER_XMM0) return 0;
                auto it=std::ranges::find(stores,a.reg.value,&Save::reg);
                if (it==stores.end() || it->loaded || b.mem.disp.value!=it->off || b.size!=it->bits) return 0;
                it->loaded=true;
                --pending_saves;
                continue;
            }
            if (gpr_number(a.reg.value)>=0 && gpr_number(a.reg.value)!=4 &&
                ((ins.mnemonic==ZYDIS_MNEMONIC_ADD && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                 (ins.mnemonic==ZYDIS_MNEMONIC_CMP && b.type==ZYDIS_OPERAND_TYPE_REGISTER))) continue;
            if (b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value!=ZYDIS_REGISTER_XMM0 ||
                a.reg.value==ZYDIS_REGISTER_XMM0 || xmm_id(a.reg.value)<1) return 0;
            const auto width=xmm_numeric_source_bits(ins);
            return (width==32 || width==64) && xmm_scalar_result_bits(ins)==width &&
                   xmm_use_lanes(ins,v,0)==(width==32 ? 1u : 3u) ? width : 0;
        }
        return 0;
    }

    void check_recursive() {
        if (recursive.empty() || recursive_conflict || !reads.complete || !reads.normal ||
            !reads.independent_return || reads.local_escape || reads.nonhome_escape || reads.conflict ||
            reads.indexed || reads.returned_storage ||
            std::ranges::any_of(reads.bytes,[](Byte v){return v!=0;})) return;
        // A post-call bank requires a different call. Without one,
        // only a matched reduction can witness the recursive inputs.
        std::array<Byte,4> bank{};
        if (!other_transfer) {
            if (reads.return_lanes || reads.modified || reads.terminated || reads.escaped || reads.typed) return;
            for (unsigned i=0;i<4;++i) {
                if (reads.xmm[i] || reads.consumed[i] || reads.gpr[i]!=reads.demanded[i]) return;
                if (!reads.gpr[i]) continue;
                if ((i && !bank[i-1]) || (reads.gpr[i]!=255 && reads.gpr[i]!=15)) return;
                bank[i]=reads.gpr[i]==255 ? 64 : 32;
            }
        }
        unsigned width=0;
        for (const auto &[pc,sp]:recursive) {
            if (other_transfer) {
                const auto group=recursive_bank(pc,sp);
                if (!group[0] || (bank[0] && bank!=group)) return;
                bank=group;
            } else {
                const auto bits=recursive_scalar(pc,sp,bank);
                if (!bits || (width && width!=bits)) return;
                width=bits;
            }
        }
        reads.self_inputs=bank;
        reads.self_scalar=static_cast<Byte>(width);
    }

    // In a table-enabled body discovery leaves calls open. At a normal
    // join only cut this call's edge, never the other incoming states.
    // Neither a join nor trailing padding proves that a call cannot return.
    bool stops(const Entry &s,unsigned i,const Ins &ins,U32 next) {
        constexpr unsigned cost=16;
        if (path || owner || work<cost || next>end || s.relative[4]>-base_slot ||
            s.relative[4]==unknown || s.relative[4]==none || (s.relative[4]+8)%16 ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return false;
        if (end-next>1) {
            const auto &cfg=graph();
            if (level || !ins.raw.imm[0].is_relative || !cfg.partition_valid) return false;
            const auto &block=cfg.blocks[cfg.owner[i]];
            if (i!=block.last || block.fall==FunctionCFG::absent ||
                cfg.instructions[cfg.blocks[block.fall].first].ip!=next ||
                cfg.external(block.fall) || cfg.predecessors(block.fall).size()<2) return false;
        } else if (next<end) {
            const auto pad=image.at(next,true);
            if (pad.empty() || (pad[0]!=0x90 && pad[0]!=0xcc)) return false;
        }
        const auto piece=image.runtime_piece(first);
        if (!piece || piece->end!=end || piece->handler_flags) return false;
        std::optional<U32> direct;
        if (ins.raw.imm[0].is_relative) {
            const auto address=std::int64_t(next)+ins.raw.imm[0].value.s;
            if (address<=0 || address>UINT32_MAX || (address>=first && address<end)) return false;
            direct=static_cast<U32>(address);
        }
        work-=cost;
        return NoReturnCalls(image).stops(graph().instructions[i].ip,direct);
    }

    bool missing(U32 ip) {
        reads.complete=false;
        if (ip<end && !owner && !local->resume) {
            // A truncated work window is incomplete. An instruction
            // missing inside the real extent is a decode conflict.
            const auto piece=image.runtime_piece(first);
            if (!piece || piece->end<=end) reads.conflict=true;
        }
        return !reads.conflict;
    }

    // A Win64 result-buffer function must place the destination in
    // RAX. A direct return after testing the receiver, without even a
    // conditional write to RAX, cannot implement that contract. Keep
    // this positive exit distinct from any scalar-result inference.
    static void test_receiver(Entry &s,const MicroOp &op) {
        const auto &ins=*op.ins;
        const auto m=ins.mnemonic;
        const auto regs=op.gprs();
        if (((regs.written|regs.read)&win64_abi.result_gpr) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || micro::opaque(ins)) {
            s.receiver_exit=0;
            return;
        }
        if (m==ZYDIS_MNEMONIC_PUSH) return;
        if (op.memory().writes) {
            // Permit a private scalar or vector save, never an
            // implicit, indexed or externally visible assignment.
            const auto &v=op.operands[0];
            if (ins.operand_count_visible!=2 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                v.mem.base!=ZYDIS_REGISTER_RSP || v.mem.index!=ZYDIS_REGISTER_NONE ||
                !v.size || v.size%8 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                (m!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.operands.data()))) {
                s.receiver_exit=0;
                return;
            }
            const auto pos=s.address(ins,v);
            if (pos==none || pos==unknown || pos<s.relative[4] || pos+int(v.size/8)>0)
                s.receiver_exit=0;
            return;
        }
        if ((m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) || ins.address_width!=64 ||
            ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) return;
        for (const auto &v:op.operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                v.actions!=ZYDIS_OPERAND_ACTION_READ || v.mem.index!=ZYDIS_REGISTER_NONE) continue;
            const auto base=gpr_number(v.mem.base);
            if (base>=0 && s.result_alias[base]==1) s.receiver_exit=Entry::Tested;
        }
    }

    // An out-of-line abort call does not return to the frame. A
    // general noreturn body could still touch its caller, so require
    // the cold target itself to start at the terminating import.
    bool cold_stop(U32 pc,const Entry &s) {
        if (work<=8 || !win64_abi.call_frame(s.relative[4])) return false;
        work-=8;
        const auto code=image.at(pc,true);
        if (code.size()<5 || code[0]!=0xe8 || !image.readonly_section(pc,5,true) ||
            !image.loader_unchanged(pc,5)) return false;
        std::int32_t displacement;
        std::memcpy(&displacement,code.data()+1,4);
        const auto dest=std::int64_t(pc)+5+displacement;
        return dest>0 && dest<=UINT32_MAX && !ordinary_import_thunk_name(image,U32(dest)).empty() &&
            NoReturnCalls(image).stops(pc,U32(dest));
    }

    using Route=FunctionCFG::Route;
    // A checked method pointer may be held in a register across the
    // epilogue. Require its whole-width object load, non-null edge
    // and every intervening write. The frame guard below additionally
    // rejects root exits and addresses borrowed from older frames.
    bool checked_method(const Entry &s,unsigned i,const Ins &ins,const Operand &v) {
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.size!=64 || ins.address_width!=64) return false;
        const int r=gpr_number(v.reg.value);
        if (r<0 || r==4 || s.relative[r]!=none) return false;
        const auto &cfg=graph();
        const auto id=cfg.owner[i];
        const auto preds=cfg.predecessors(id);
        if (cfg.external(id) || preds.size()!=1) return false;
        const auto &guard=cfg.blocks[preds.front()];
        if (!guard.split() || guard.taken==guard.fall || guard.last<guard.first+2) return false;
        const auto read=[&](unsigned n) {
            const auto &at=cfg.instructions[n];
            if (!work || !image.loader_unchanged(at.ip,at.length)) return MicroOp{};
            --work;
            return cfg.micro_ir().read(image,at.ip,at.length);
        };
        const auto checked=[&](unsigned successor,const FunctionCFG::Block &b,ZydisRegister reg) {
            if (!b.split() || b.taken==b.fall || b.last<=b.first || cfg.external(successor)) return false;
            const auto branch=read(b.last),test=read(b.last-1);
            if (!branch || branch.ins->mnemonic!=(successor==b.fall ? ZYDIS_MNEMONIC_JZ : ZYDIS_MNEMONIC_JNZ) ||
                !test || test.ins->mnemonic!=ZYDIS_MNEMONIC_TEST) return false;
            for (auto n:{0u,1u})
                if (test.operands[n].type!=ZYDIS_OPERAND_TYPE_REGISTER || test.operands[n].reg.value!=reg)
                    return false;
            return true;
        };
        if (!checked(id,guard,v.reg.value)) return false;
        for (unsigned j=cfg.blocks[id].first;j<i;++j) {
            const auto op=read(j);
            if (!op || micro::opaque(*op.ins) || cfg.instructions[j].flow!=Flow::Next || op.gpr(r).written)
                return false;
        }
        for (auto j=guard.last-1;j>guard.first;) {
            const auto op=read(--j);
            if (!op || micro::opaque(*op.ins) || cfg.instructions[j].flow!=Flow::Next) return false;
            if (!op.gpr(r).written) continue;
            if (op.ins->operand_count_visible!=2) return false;
            const auto &src=op.operands[1];
            if (op.ins->mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins->address_width!=64 ||
                (op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT) ||
                op.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.operands[0].reg.value!=v.reg.value ||
                src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.index!=ZYDIS_REGISTER_NONE ||
                src.mem.disp.value<=0 || (src.mem.disp.value&7)) return false;
            if (src.mem.base==v.reg.value) return true;
            const int base=gpr_number(src.mem.base);
            const auto prior=cfg.predecessors(preds.front());
            return j==guard.first && base>=0 && base!=4 && prior.size()==1 &&
                checked(preds.front(),cfg.blocks[prior.front()],src.mem.base);
        }
        return false;
    }

    // A dispatch slot and a distinct subobject passed as RCX have
    // the same intact receiver. This only qualifies a restored child
    // frame under the ABI assumption. It does not resolve a target.
    bool object_exit(const Entry &s,unsigned i,const Ins &ins,const Operand &v) {
        if (!work || ins.address_width!=64 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=64 ||
            v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.disp.value<=0 || (v.mem.disp.value&7)) return false;
        const int base=gpr_number(v.mem.base);
        if (base<0 || base==4 || base==1 || s.relative[base]!=none) return false;
        const auto &cfg=graph();
        if (!std::has_single_bit(s.copies[base].full)) {
            // At a direct tail the receiving object need not itself
            // be one of the enclosing function's incoming values.
            if (!level || !work) return false;
            const auto src=BraunSSA(cfg,first,i,work,image,
                {SSARegister::Bank::Gpr,unsigned(base),UINT64_MAX}).sources();
            if (src.unresolved || src.from_entry || src.writers.size()!=1) return false;
            const auto &a=cfg.instructions[src.writers.front()];
            if (a.ip!=first || !work) return false;
            --work;
            const auto op=cfg.micro_ir().read(image,a.ip,a.length);
            if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_MOV ||
                op.operands[0].reg.value!=v.mem.base || op.operands[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                op.operands[1].reg.value!=ZYDIS_REGISTER_RCX) return false;
        }
        if (i==cfg.blocks[cfg.owner[i]].first) return false;
        --work;
        const auto &row=cfg.instructions[i-1];
        const auto prev=cfg.micro_ir().read(image,row.ip,row.length);
        if (!prev || prev.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || prev.ins->address_width!=64 ||
            prev.operands[0].reg.value!=ZYDIS_REGISTER_RCX ||
            !image.loader_unchanged(row.ip,row.length+ins.length)) return false;
        const auto &m=prev.operands[1].mem;
        return m.base==v.mem.base && m.index==ZYDIS_REGISTER_NONE && m.disp.value>0 &&
            (m.disp.value>=v.mem.disp.value+8 || m.disp.value<v.mem.disp.value);
    }

    // A scalar comparison may exclude an arm of this one frame
    // check. Never publish the resulting restriction as an entry fact.
    std::optional<bool> scalar_arm(unsigned i,const Ins &branch) {
        auto *f=bounds();
        if (!f || f->current || level || f->floats.empty() || !branch.raw.imm[0].is_relative) return {};
        const auto take=xref::conditions::floating_set(xref::conditions::jump_code(branch.mnemonic));
        const auto &cfg=graph();
        unsigned id=cfg.owner[i];
        if (!take || !cfg.blocks[id].split() || i==cfg.blocks[id].first || !work) return {};
        --work;
        const auto decode=[&](unsigned n) {
            const auto &op=cfg.instructions[n];
            return cfg.micro_ir().read(image,op.ip,op.length);
        };
        const auto compare=decode(--i);
        if (!compare || scalar_compare_width(compare.ins->mnemonic)!=32 || compare.ins->avx.has_sae ||
            compare.ins->operand_count_visible!=2) return {};
        unsigned pending=3;
        U32 keys[2]{};
        for (;;) {
            const auto &block=cfg.blocks[id];
            while (i>block.first) {
                if (!work) return {};
                --work;
                const auto op=decode(--i);
                const auto &where=cfg.instructions[i];
                if (!op || micro::opaque(*op.ins) || where.flow==Flow::Call ||
                    restores_vector_state(op.ins->mnemonic)) return {};
                for (unsigned n=0;n<2;++n) {
                    if (!(pending&(1u<<n))) continue;
                    const auto &v=compare.operands[n];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
                    const int r=xmm_id(v.reg.value);
                    if (r<0 || r>=16) return {};
                    if (!(op.low_vector(r).written&1)) continue;
                    const auto *p=op.operands.data();
                    if (op.ins->mnemonic!=ZYDIS_MNEMONIC_MOVSS || op.ins->address_width!=64 ||
                        p[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || p[1].size!=32 ||
                        (op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || !image.loader_unchanged(where.ip,where.length)) return {};
                    U32 bits;
                    if (p[1].mem.base==ZYDIS_REGISTER_RIP) {
                        const auto cell=xref::static_address(image,where.ip,*op.ins,p[1]);
                        if (!cell || !image.readonly_section(*cell,4) || !image.loader_unchanged(*cell,4)) return {};
                        const auto bytes=image.at(*cell);
                        if (bytes.size()<4) return {};
                        std::memcpy(&bits,bytes.data(),4);
                    } else {
                        const auto it=std::ranges::lower_bound(f->floats,i,{},&IntegerInputs::Load::position);
                        if (it==f->floats.end() || it->position!=i) return {};
                        bits=it->value;
                    }
                    // Binary32 normals and signed zeros give the same
                    // ordering independent of the host or guest DAZ bit.
                    const auto magnitude=bits&0x7fffffffu;
                    if (magnitude>=0x7f800000u || (magnitude && magnitude<0x800000u)) return {};
                    keys[n]=bits>>31 ? 0x80000000u-magnitude : 0x80000000u+magnitude;
                    pending&=~(1u<<n);
                }
                if (!pending) return bool(take&(keys[0]<keys[1] ? 1u : keys[0]==keys[1] ? 2u : 4u));
            }
            const auto from=cfg.predecessors(id);
            if (!id || cfg.external(id) || from.size()!=1 || from.front()>=id) return {};
            id=from.front();
            i=cfg.blocks[id].last+1;
        }
    }

    // Every incoming edge of a skipped block must be accounted for.
    // Unseen cycles, interior roots and incomplete blocks stay open.
    bool excluded(unsigned count) {
        const auto &cfg=graph();
        if (!count || pruned.empty()) return !count;
        std::vector<bool> dead(cfg.blocks.size());
        for (unsigned id=0;id<cfg.blocks.size();++id) {
            const auto &b=cfg.blocks[id];
            if (seen[b.first]!=Unseen) continue;
            const auto edges=cfg.predecessors(id);
            if (!id || cfg.external(id) || edges.empty() || b.last-b.first+1>count) return false;
            for (auto pred:edges) {
                if (!work) return false;
                --work;
                if (!dead[pred] && pruned[pred]!=id) return false;
            }
            dead[id]=true;
            count-=b.last-b.first+1;
        }
        return !count;
    }

    Route instruction(unsigned i,Entry &s,ScalarExponent &test,bool &fixed) {
        const auto &cfg=graph();
        const auto &op=cfg.instructions[i];
        const auto ip=op.ip;
        if (ip<first || ip>=end || op.length>end-ip) return Route::Reject;
        // This endpoint is positive-only. Stop before leaving the
        // entry block. walk() still charges every discovered row.
        if (check && check->kind==EntryCheck::Kind::Operand &&
            (reads.relay_operand || cfg.owner[i] || op.flow!=Flow::Next)) {
            reads.complete=false;
            return Route::Done;
        }
        const auto operation=cfg.micro_ir().read(image,ip,op.length);
        if (!operation || operation.ins->meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) {
            reads.conflict=true;
            return Route::Reject;
        }
        const auto &ins=*operation.ins;
        const auto *v=operation.operands.data();
        if (bounds() && (ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)))
            return Route::Reject;
        const bool initial=!owner && seen[i]==Unseen;
        if (initial) {
            if (bounds() && !cfg.owner[i] && cfg.predecessors(0).empty() &&
                ((ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].size==32) || ins.mnemonic==ZYDIS_MNEMONIC_MOVSS)) {
                if (const auto val=input_word(s,ins,v)) {
                    auto &loads=ins.mnemonic==ZYDIS_MNEMONIC_MOV ? bounds()->actual.loads : bounds()->floats;
                    loads.push_back({i,*val});
                }
            }
            seen[i]=Visited;
            --unseen;
            if (untouched && !other_transfer && !path) inspect_bank(ins,v,s);
        }
        const auto next=ip+ins.length;
        const auto kind=ins.meta.category;
        if (s.pending_results && kind!=ZYDIS_CATEGORY_RET) bounds()->observe(s,operation);
        if (bounds() && bounds()->required)
            s.changed|=operation.gprs().written&bounds()->required;
        if (s.return_call && (kind==ZYDIS_CATEGORY_CALL || operation.gpr(0).written)) s.return_call=0;
        if (unframed) {
            // The inferred limit is not an exit. An anonymous helper
            // must return directly without stack, outgoing calls,
            // implicit memory writes or preserved register clobbers.
            const auto &block=cfg.blocks[cfg.owner[i]];
            if (op.interrupt || op.no_return || op.flow==Flow::Call || op.flow==Flow::IndirectJump ||
                (op.flow==Flow::Conditional && (!block.split() || block.taken==block.fall)) ||
                (op.flow==Flow::Stop && (kind!=ZYDIS_CATEGORY_RET || ins.operand_width!=64 ||
                 (ins.attributes&ZYDIS_ATTRIB_HAS_OPERANDSIZE))) ||
                ((op.flow==Flow::Jump || op.flow==Flow::Conditional) && (op.target<first || op.target>=end)) ||
                micro::opaque(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic) ||
                (kind!=ZYDIS_CATEGORY_RET && (operation.memory().writes ||
                 (operation.gprs().written&~win64_abi.volatile_gpr)))) return Route::Reject;
            for (const auto &arg:operation.operands)
                if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    xmm_id(arg.reg.value)>=6) return Route::Reject;
        }
        if (fixed && next==end && ins.mnemonic==ZYDIS_MNEMONIC_NOP) {
            padded_import=true;
            return Route::Done;
        }
        fixed=false;
        const auto classified=test.step(operation,[&](unsigned x,unsigned width) {
            return x<4 && s.lanes.scalar_origin(x,width)==(1u<<(4*x));
        });
        if (classified.precision) {
            const auto &block=cfg.blocks[cfg.owner[i]];
            if (block.last==i && block.split() && block.taken!=block.fall)
                reads.exponent[classified.position]|=classified.precision;
        }
        if ((kind==ZYDIS_CATEGORY_RET && s.extra_xmm.returned()) ||
            (kind==ZYDIS_CATEGORY_CALL && s.extra_xmm.transferred())) {
            reads.conflict=true;
            return Route::Reject;
        }
        if (s.receiver_exit && kind!=ZYDIS_CATEGORY_RET) test_receiver(s,operation);
        if (kind==ZYDIS_CATEGORY_RET) {
            if ((bounds() && !bounds()->returns(s)) || s.relative[4]!=0 || ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible) {
                reads.conflict=true;
                return Route::Reject;
            }
            s.copies[0].consume(reads,255);
            reads.tested_receiver_exit|=(s.receiver_exit&Entry::Tested)!=0;
            reads.return_lanes|=static_cast<std::uint16_t>(VectorOrigins::read(s.lanes.regs[0],15));
            reads.return_kinds|=s.lanes.kinds[0];
            // A recursive result or a copy of an incoming
            // position cannot witness a local status return.
            if (s.before_self)
                base_status=(!reads.independent_return || base_status) &&
                    (s.scalar&1u) && s.copies[0].source==Copies{}.source;
            reads.independent_return|=s.before_self;
            reads.prior_contents|=s.prior_contents;
            reads.modified|=s.modified;
            returning(static_cast<Byte>(s.result_alias[0]&s.modified&~s.prior_contents),
                      (s.allocator&1u)!=0,s.accumulator,s.return_call);
            reads.scalar_result|=(s.scalar&1u)!=0;
            return Route::Done;
        }
        if (path) {
            // No concrete execution or external memory reads.
            // Only take a branch if the tracked facts prove its
            // outcome. A call invalidates this specialization.
            if (kind==ZYDIS_CATEGORY_CALL) {reads.complete=false;return Route::Reject;}
            path->step(ins,v,s.relative[4]);
        }
        if (kind==ZYDIS_CATEGORY_CALL) {
            pointer.split();
            if (ins.raw.imm[0].is_relative && !ins.raw.imm[0].value.s) {
                reads.conflict=true;
                return Route::Reject;
            }
            if (ins.raw.imm[0].is_relative && std::int64_t(next)+ins.raw.imm[0].value.s==first) {
                s.before_self=false;
                if (!bounds() || !bounds()->nested()) {
                    reads.self_call=true;
                    const auto [it,added]=recursive.emplace(ip,s.relative[4]);
                    if (!added && it->second!=s.relative[4]) recursive_conflict=true;
                }
            } else other_transfer=true;
            if (prologue_probe(s,ip,ins)) {
                s.accumulator=0;
                s.image_loads=0;
                s.reset_outgoing();
                s.stack_values={};
                s.staged_pointer={};
                s.imports.call(false);
                s.repetitions.reset();
                // The size in RAX and the argument bank survive
                // this helper. Decode the checked SUB normally.
                return Route::Fall;
            }
            // An indirect memory target is itself an address
            // read. Its home slot must not be mistaken for an
            // otherwise narrow argument or go unnoticed.
            if (ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                int indirect=none;
                access(s,ins,v,0,s.address(ins,v[0]),indirect);
            }
            WinImportResult result{};
            const bool trusted=imported(s,ins,v,next,result);
            if (private_path && (!trusted || s.frame_exposed || s.escaped ||
                std::ranges::any_of(EntryReads::win,[&](int r){return s.relative[r]!=none;})))
                return Route::Done;
            if (auto *frames=bounds();frames && frames->list) {
                const auto sp=s.relative[4];
                if (!win64_abi.call_frame(sp) || s.escaped || reads.conflict || level)
                    return Route::Reject;
                const auto name=ordinary_call(image,ip,ins,v,first,end);
                if (frames->list->submitted(s,name,work)) return Route::Done;
                const bool relative=name.empty() && ins.raw.imm[0].is_relative &&
                    op.target!=first && op.target!=UINT32_MAX && abi_at(image,op.target).id==AbiId::Win64;
                const bool stack=relative && frames->list->slot==4 && !frames->list->supplied;
                if (stack && frames->list->relay(image,s,op.target,work)) return Route::Done;
                // A disjoint leaf, or a preceding print of exactly
                // one register integer with a constant format. Neither
                // may receive the cursor or a caller-frame alias.
                if (!name.empty()) return Route::Reject;
                if (!win64_private_call_mask(image,ip,work)) {
                    if (!stack || !s.pointers.empty() ||
                        std::ranges::any_of(EntryReads::win,[&](int id){return s.relative[id]!=none;}))
                        return Route::Reject;
                    bool plain=false;
                    for (unsigned arg=1;arg<4 && work && !plain;++arg)
                        plain=format_read(image,op.target,arg,graph(),first,ip,work,true)!=0;
                    if (!plain) return Route::Reject;
                }
                for (const auto &[slot,value]:s.pointers)
                    if (slot<sp+int(win64_abi.shadow)) return Route::Reject;
            } else if (frames) {
                const auto sp=s.relative[4];
                const auto waiting=frames->pending.size();
                if (!frames->submit(image,s,trusted ? UINT32_MAX : op.target,work,ip)) return Route::Reject;
                // An isolated recursive activation has already paid
                // for a fresh frame. A borrowed recursion is open.
                if (op.target==first && waiting!=frames->pending.size()) return Route::Reject;
                if (!trusted) {
                    // A real frame is required for an ABI-qualified
                    // conclusion. A tail has no fresh stack allocation.
                    const auto frame=win64_frame_prefix(image,first,end);
                    const auto cost=frame.body>first ? frame.body-first : 1u;
                    work-=std::min(work,cost);
                    if (!work || frame.body<=first || frame.begin!=first || frame.end!=end ||
                        frame.body>op.ip || frame.probe_call || frame.stack_pointer()!=sp ||
                        frame.outgoing()<win64_abi.shadow || (ins.raw.imm[0].is_relative && op.target==UINT32_MAX))
                        return Route::Reject;
                    if (op.target==UINT32_MAX) frames->conditional=true;
                }
            }
            // Borrow only a nonvolatile value across an import
            // verified on every visit to this same frozen graph.
            if (!owner && (initial || !trusted)) seen[i]=trusted ? Imported : Visited;
            if (!trusted && i<previous.size() && previous[i]==Imported) {
                reads.conflict=true;
                return Route::Reject;
            }
            fixed=trusted && !level && !path && !owner && next<end &&
                end-next<=ZYDIS_MAX_INSTRUCTION_LENGTH && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                v[0].mem.base==ZYDIS_REGISTER_RIP;
            if (!trusted) {
                forward(s,ins,next);
                for (auto id:EntryReads::win) s.copies[id].consume(reads,255,false);
            }
            consume(s,ins,v);
            const bool terminal=stops(s,i,ins,next);
            reads.buffer_exclusions=3;
            const auto saved=preserve_inputs(s,ip,ins,!terminal && !trusted,trusted);
            // A tail helper can call back into the root.
            // For a returning execution, its result is either
            // another nonrecursive root exit or its own echo
            // argument. Add the latter as a width constraint
            // only. Never count a recursive setter as the
            // required independent arithmetic exit.
            Byte recurrence=0;
            if (return_entry && level && !terminal && !trusted && ins.length==5 &&
                ins.raw.imm[0].is_relative &&
                std::int64_t(next)+ins.raw.imm[0].value.s==return_entry &&
                s.relative[4]!=unknown && s.relative[4]!=none && s.relative[4]<=-base_slot &&
                (s.relative[4]&15)==8)
                recurrence=s.lanes.kinds[echo_position]&~VectorOrigins::Arithmetic;
            if (!terminal && !trusted && (s.image_loads&1) && ins.length==5 && ins.raw.imm[0].is_relative)
                s.return_call=next;
            if (check && !direct_first() && !check->frames && !terminal) check->cross(image,s,op.target,work);
            s.call(trusted,trusted && result==WinImportResult::Allocation,saved,
                   bounds() && !trusted && op.target!=UINT32_MAX,private_path);
            if (recurrence) s.lanes.kinds[0]=recurrence;
            reads.escaped|=s.escaped;
            reads.local_escape|=s.escaped;
            reads.nonhome_escape|=s.nonhome_escape;
            if (terminal) {
                reads.terminated=true;
                terminal_pad|=end-next==1 && i+2==cfg.instructions.size() && cfg.instructions.back().ip==next;
                return Route::Done;
            }
        } else if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            if (kind==ZYDIS_CATEGORY_COND_BR) s.imports.step(image,ip,ins,v);
            consume(s,ins,v);
            if (path) {
                const auto take=kind==ZYDIS_CATEGORY_COND_BR ? path->branch(ins) : std::optional{true};
                const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                if (!take || !ins.raw.imm[0].is_relative || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                    (*take && (target<first || target>=end))) {
                    reads.complete=false;
                    return Route::Reject;
                }
                return *take ? Route::Taken : Route::Fall;
            }
            const auto id=cfg.owner[i];
            const auto &block=cfg.blocks[id];
            if (kind==ZYDIS_CATEGORY_COND_BR && bounds() && block.split() && block.fall!=block.taken) {
                if (const auto arm=scalar_arm(i,ins)) {
                    if (pruned.empty()) pruned.assign(cfg.blocks.size(),FunctionCFG::absent);
                    pruned[id]=*arm ? block.fall : block.taken;
                    selected=*arm ? block.taken : block.fall;
                    s.track(ins,v);
                    stopped=false;
                    return Route::Done;
                }
            }
            WinImportResult result{};
            if (auto *frames=bounds();frames && frames->nested() && ins.mnemonic==ZYDIS_MNEMONIC_JMP &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_count_visible==1 &&
                (block.exit==FunctionCFG::Exit::Unresolved || block.exit==FunctionCFG::Exit::Tail) &&
                (AbiBody::callback_cell(image,{first,end},ip,ins,v[0]) ||
                 object_exit(s,i,ins,v[0]) || checked_method(s,i,ins,v[0])) &&
                frames->callback(s,work)) {
                returning(0,false);
                return Route::Done;
            }
            if (!check && kind==ZYDIS_CATEGORY_UNCOND_BR && imported(s,ins,v,next,result)) {
                reads.vector_operand=reads.touches_xmm0=other_vector=true;
                reads.independent_return|=s.before_self;
                reads.prior_contents|=s.prior_contents;
                reads.modified|=s.modified;
                returning(0,result==WinImportResult::Allocation);
                reads.return_kinds|=VectorOrigins::Unknown;
                reads.scalar_result|=result==WinImportResult::Scalar;
                return Route::Done;
            }
            if (!ins.raw.imm[0].is_relative || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) {
                if (kind!=ZYDIS_CATEGORY_UNCOND_BR || !dispatch(id,ip,s)) reads.complete=false;
                return Route::Done;
            }
            const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
            s.track(ins,v);
            if (target<first || target>=end) {
                if (bounds() && bounds()->nested() && target>0 && target<=UINT32_MAX &&
                    cold_stop(U32(target),s)) reads.terminated=true;
                else follow(s,target,level);
                if (kind==ZYDIS_CATEGORY_UNCOND_BR) return Route::Done;
                selected=block.fall;
            } else if (block.taken==FunctionCFG::absent) {
                if (!missing(static_cast<U32>(target))) return Route::Reject;
            }
            if (kind==ZYDIS_CATEGORY_COND_BR) {
                if (block.fall==FunctionCFG::absent && !missing(next)) return Route::Reject;
            }
            stopped=false;
            return Route::Done;
        } else if (terminal_instruction(ins,image.pe.subsystem) || !transfer(s,ip,ins,v,cfg.owner[i]==0)) {
            reads.complete=false;
            return reads.conflict ? Route::Reject : Route::Done;
        } else s.track(ins,v);
        return Route::Fall;
    }

    // A literal-guided visit has no join. Follow the selected edge
    // including repeated trips through the same block with a new value.
    bool specialize(Entry s) {
        const auto &cfg=graph();
        ScalarExponent test;
        bool fixed=false;
        return cfg.project(first,work,[&](const FlowInstruction &op) {
            return instruction(cfg.index_at(op.ip),s,test,fixed);
        });
    }

    bool operator()(unsigned id,Entry &s) {
        if (++visits>1536 || !work || reads.conflict) return false;
        const auto &cfg=graph();
        const auto &block=cfg.blocks[id];
        if (!aliases.empty()) {
            aliases[id]=0;
            for (unsigned i=0;i<4;++i)
                if (s.result_alias[EntryReads::win[i]]==(1u<<i)) aliases[id]|=static_cast<Byte>(1u<<i);
        }
        if (visits==1)
            s.table_inputs=!level && tables && !local->switches.empty() && s.pristine ? 65535u : 0;
        selected=FunctionCFG::absent;
        pointer.split();
        stopped=true;
        ScalarExponent test;
        bool fixed=false;
        for (unsigned i=block.first;i<=block.last;++i) {
            if (!work) return false;
            --work;
            const auto route=instruction(i,s,test,fixed);
            if (private_path && (s.frame_exposed || s.escaped || reads.conflict)) {
                stopped=true;
                return !reads.conflict;
            }
            if (pointer.wanted && !pointer.written) {
                if (pointer.seen==pointer.wanted) pointer.block=id;
                if (pointer.block!=FunctionCFG::absent && work && work<=unseen) check_pointers();
            }
            if (route!=Route::Fall) return route==Route::Done;
        }
        if (block.fall==FunctionCFG::absent) {
            const auto &last=cfg.instructions[block.last];
            return missing(last.ip+last.length);
        }
        stopped=false;
        return true;
    }

    void walk(const Entry &start,unsigned depth=0) {
        level=depth;
        const auto credit=work;
        if (!owner) {
            const FlowRange range{first,end};
            if (!local) {
                const auto limit=tables ? tables->left :
                    (unframed || (depth && !(bounds() && bounds()->nested())) || path ? 0u : Tables::limit);
                local=AbiBody::read(image,range,credit,unframed ? LocalBody::Leaf : LocalBody::Direct,limit);
                if (tables) tables->left-=std::min(tables->left,unsigned(local->switches.size()));
            }
            unseen=unsigned(local->ops.size());
            table_tail=depth && !local->switches.empty();
            const bool open=local->resume || local->malformed || local->truncated ||
                local->apx || !local->call_entries.empty();
            const bool check_tails=bounds() && bounds()->nested();
            if (check_tails && !local->switches.empty()) fixed_tables=true;
            if (!local->graph || (check && (!local->ordinary(image,check_tails,fixed_tables) ||
                                            !local->graph->partition_valid)) ||
                (unframed && (open || !local->partial.empty())) ||
                (table_tail && (open || !local->graph->partition_valid || local->switch_limited))) {
                work-=std::min(work,std::max(1u,unseen));
                reads.conflict=true;
                return;
            }
            if (tables && (open || !local->partial.empty() || !local->graph->partition_valid ||
                           local->switch_limited)) tables=nullptr;
            seen.resize(unseen);
        }
        const auto &cfg=graph();
        if (!previous.empty()) {
            // Batch only uses observed on the first walk. The slot
            // remains a demand, even if the subscript repeats in a loop.
            std::ranges::sort(indices,{},&IntegerDemand::position);
            windows.resize(indices.size());
            const auto preserves=[this](unsigned i,unsigned reg,const Ins &) {
                return i<previous.size() && previous[i]==Imported &&
                    (win64_abi.preserved_gpr()&(1u<<reg));
            };
            if (!entered_registers(image,cfg,indices,{},work,preserves,windows)) return;
        }
        if (!owner && !path && !depth) aliases.resize(cfg.blocks.size());
        reads.complete=true;
        const auto solved=path ? specialize(start) :
            abi_inputs<Entry>(cfg,cfg.block_at(first),unsigned(cfg.blocks.size()),start,credit,
                             *this,nullptr,{},nullptr,fixed_tables ? 2048 : 512);
        // The first transfer pays for discovery, including cache hits.
        // A stopped prefix also owes every decoded but unvisited row.
        work-=std::min(work,unseen);
        reads.complete&=solved && !reads.conflict && (!(check || fixed_tables) || excluded(unseen)) && work;
        // stops() verified the call and its single padding byte.
        // Another entrance into that byte, or any other unseen row,
        // cannot supply a closed table in a tail target.
        if (table_tail && (unseen || !local->partial.empty()))
            reads.complete&=terminal_pad && unseen==1 && !seen.back() && !joins(end-1) &&
                (local->partial.empty() || cfg.instructions.back().interrupt);
        if (padded_import) {
            // A CRT assertion can return. Do not close the graph at
            // that call, even if all other paths returned normally.
            if (reads.complete && !reads.conflict && reads.self_call && base_status && !late_index &&
                !prefix && deferred.empty() && (!local || local->switches.empty()) && work>=64) {
                work-=64;
                const auto piece=image.runtime_piece(first);
                reads.padded_import=piece && piece->win64_unwind && !piece->handler_flags &&
                    piece->entry_end==end && padded_runtime_exit(image,first,end);
            }
            reads.complete=false;
        }
        if (links && reads.complete && !reads.conflict) {
            auto &edges=links->edges;
            for (const auto &[pc,submission]:submissions) {
                const auto it=std::ranges::lower_bound(edges,submission.target,{},&WinReadLinks::Edge::target);
                if (it==edges.end() || it->target!=submission.target) continue;
                for (unsigned i=0;i<4;++i)
                    if (const auto slot=submission.slots[i]) it->scalar_slots[i]|=1u<<(slot-1);
            }
        }
        if (late_index && !(depth && fixed_tables && !check)) {
            reads.registers_only=reads.complete && !depth && !owner && !path && !prefix &&
                !reads.conflict && deferred.empty() && ((local->switches.empty() && !reads.saved_home) ||
                (fixed_tables && !possible_input_read && !reads.nonhome_escape));
            reads.complete=false;
        }
        check_tables();
        if (!depth && !owner && !path) check_recursive();
    }
};
} // namespace

unsigned WinEntryReads::returned_scalar(unsigned i) const {
    // XMM0 can simply be live through a void function. Only a
    // separate input copied unchanged into XMM0 counts here.
    if (!i || i>=4 || return_lanes!=(15u<<(4*i)) || consumed[i] || xmm[i]!=15 ||
        (through&(16u<<i))) return 0;
    const auto original=(1u<<i)|VectorOrigins::Arithmetic;
    if (return_kinds==(original|VectorOrigins::Single)) return 32;
    if (return_kinds==(original|VectorOrigins::Double)) return 64;
    return 0;
}

static void consumed_lanes(WinEntryReads &out) {
    for (unsigned i=0;i<4;++i) {
        if (!out.consumed[i]) continue;
        // An upper lane or a second, incompatible numeric use is a
        // real conflict. Never infer float from an arbitrary shuffle.
        const auto bytes=out.consumed[i];
        out.xmm[i]=bytes;
        const auto bit=static_cast<Byte>(1u<<i);
        if ((bytes==1 && out.numeric[i]==1) || (bytes==3 && out.numeric[i]==2))
            out.typed|=bit;
        else out.typed&=static_cast<Byte>(~bit);
    }
}

// Win64 permits a genuine leaf to have no unwind row. Verify the
// instruction footprint independently of any exported function name.
// The general ABI proof must still authorize a zero-input trial.
WinEntryReads win64_unframed_return(const Image &image,U32 target,unsigned &work) {
    if (image.symbols || image.sysv_abi() || image.runtime_piece(target)) return {};
    const auto bytes=image.at(target,true);
    const auto limit=image.inferred_length(target,std::min<std::size_t>(bytes.size(),3*ZYDIS_MAX_INSTRUCTION_LENGTH));
    if (!limit || limit>bytes.size() || limit>UINT32_MAX-target) return {};
    MicroIR ir;
    unsigned used=0;
    const auto next=[&]() -> MicroOp {
        if (!work || used>=limit) return {};
        --work;
        auto op=ir.read(image,target+used);
        if (!op || op.ins->length>limit-used ||
            (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
        used+=op.ins->length;
        return op;
    };
    auto def=next();
    if (def && def.ins->mnemonic==ZYDIS_MNEMONIC_ENDBR64) def=next();
    if (!def || def.ins->operand_count_visible!=2) return {};
    const auto *v=def.operands.data();
    if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (v[0].reg.value!=ZYDIS_REGISTER_RAX && v[0].reg.value!=ZYDIS_REGISTER_EAX)) return {};
    const auto &ins=*def.ins;
    const bool global=(ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_MOV) &&
        ins.address_width==64 && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        v[1].mem.base==ZYDIS_REGISTER_RIP && v[1].mem.index==ZYDIS_REGISTER_NONE;
    if (!global && !direct_gpr_literal(ins,v)) return {};
    const auto ret=next();
    if (!ret || ret.ins->mnemonic!=ZYDIS_MNEMONIC_RET || ret.ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ret.ins->operand_count_visible || ret.ins->operand_width!=64 || !image.contiguous_code(target,used) ||
        !image.readonly_section(target,used,true) || !image.loader_unchanged(target,used)) return {};
    WinEntryReads out;
    out.unframed_return=out.complete=out.normal=out.independent_return=true;
    return out;
}

static WinEntryReads inspect_reads(const Image &image,U32 target,unsigned &work,
                                   const FunctionCode *owner,WinCallPath *path,PrivateCopies *copies,
                                   EntryFlow *retry=nullptr,Byte classify=0,U32 leaf_end=0,
                                   EntryCheck *check=nullptr,AbiBody::Ptr fixed={}) {
    if (!work) return {};
    bool plain=false;
    const auto end=leaf_end ? std::optional{leaf_end} : audit_end(image,target,plain);
    if (!end) return {};
    auto steps=check && check->frames && check->frames->nested() ? work :
        std::min(work,(fixed || (retry && retry->fixed_tables)) ? 8*win64_read_limit : win64_read_limit);
    const auto allowance=steps;
    if (owner && (owner->ops.empty() || owner->ops.begin()->first!=target || owner->bound!=*end ||
        owner->windowed || owner->fragment || owner->overlap || owner->inferred ||
        !owner->partial.empty() || owner->resume_rva || owner->switch_limited)) return {};
    EntryFlow::Tables tables;
    EntryFlow audit{image,target,*end,steps,owner};
    if (plain && !check && !path && !copies && !owner && !classify) audit.tables=&tables;
    if (fixed) {
        audit.fixed_tables=true;
        audit.local=std::move(fixed);
    }
    audit.path=path;
    audit.check=check;
    audit.private_copies=copies;
    audit.unframed=leaf_end!=0;
    if (classify) {
        audit.return_entry=target;
        audit.echo_position=classify;
    }
    Entry start;
    if (!owner && !path && !copies && !classify) start.receiver_exit=Entry::Clean;
    if (retry) {
        audit.fixed_tables=retry->fixed_tables;
        audit.local=std::move(retry->local);
        audit.previous=retry->seen;
        audit.indices=std::move(retry->indices);
        start.writes=Entry::Private;
    }
    start.live=audit.registers.initial();
    start.lanes.start(classify);
    start.live[0]=start.live[10]=start.live[11]=255;
    start.relative.fill(none);
    start.relative[4]=0;
    if (auto *frames=audit.bounds()) {
        frames->active().observed=frames->inherited();
        start.pointers=std::move(frames->active().pointers);
        start.relative=frames->active().registers;
    }
    for (unsigned i=0;i<4;++i) {
        auto &copy=start.copies[EntryReads::win[i]];
        copy.load(16+i,255);
        copy.full=copy.low=static_cast<Byte>(1u<<i);
        copy.intact_copy=i==audit.relay_position();
    }
    start.result_alias[1]=1;
    start.result_alias[2]=2;
    start.bytes.fill(255);
    audit.walk(start);
    auto &out=audit.reads;
    out.table_body=audit.local && !audit.local->switches.empty();
    if (audit.fixed_tables && !retry && !check && out.table_body && out.complete && out.normal &&
        !out.conflict && !out.returned_storage && audit.private_sources && steps>audit.local->ops.size()) {
        // Positive witness only. The ordinary walk must cover every
        // arm. Replay its graph along paths that never form a private
        // alias, using the same frame copies and the remaining credit.
        auto wanted=audit.private_sources;
        for (unsigned i=0;i<4;++i)
            if (out.gpr[i]!=255 || out.demanded[i] || out.xmm[i] || out.consumed[i])
                wanted&=Byte(~(1u<<i));
        if (wanted) {
            EntryFlow branch{image,target,*end,steps};
            branch.local=std::move(audit.local);
            branch.fixed_tables=branch.private_path=true;
            branch.walk(start);
            audit.local=std::move(branch.local);
            if (steps && !branch.reads.conflict) for (unsigned i=0;i<4;++i)
                if ((wanted&(1u<<i)) && branch.reads.demanded[i]==255) out.demanded[i]=255;
        }
    }
    if (audit.links) {
        if (check && check->kind==EntryCheck::Kind::Relay) audit.links->relay=static_cast<Byte>(check->mask);
        audit.links->frame_vector=audit.vector_load && audit.frame_store && !audit.other_vector;
        out.links=std::move(audit.links);
    }
    consumed_lanes(out);
    if (audit.first_address && !audit.other_transfer && !out.self_call && !owner && !path)
        out.pointer_leaf=out.complete && out.independent_return && !out.terminated && !out.conflict &&
            !out.escaped && !out.indexed && !out.saved_home && !out.through && !out.links &&
            !out.untraced && !out.returned_storage && out.gpr[0]==255 && out.demanded[0]==255;
    if (!owner && !path && !classify && !copies && audit.untouched && !audit.other_transfer &&
        out.complete && out.normal && !out.terminated && !out.escaped && !out.indexed &&
        !out.conflict && !out.modified && !out.returned_storage && !out.return_lanes &&
        out.independent_return && out.touches_xmm0 && (!out.self_call || out.self_scalar)) {
        const auto frame=image.runtime_piece(target);
        if (frame && !frame->handler_flags) out.untouched=audit.untouched;
    }
    work-=allowance-steps;
    if (leaf_end) {
        if (!audit.local || !audit.local->graph || audit.unseen || audit.graph().may_repeat ||
            !out.normal || !out.complete || !out.independent_return || out.conflict ||
            out.escaped || out.self_call || out.indexed || out.through || out.untraced || out.modified ||
            out.returned_storage || out.saved_home || out.links || audit.other_transfer ||
            std::ranges::any_of(out.bytes,[](Byte mask){return mask!=0;})) return {};
        return out;
    }
    if (check || (retry && audit.fixed_tables)) return audit.reads;
    if (retry) {
        // An unrelated open edge cannot erase a directly consumed
        // intact slot on a proven arm. Do not borrow completeness.
        auto &prior=retry->reads;
        if (!out.complete && steps && !audit.unseen && out.normal && !out.conflict &&
            !out.escaped && !out.self_call && !out.returned_storage && !audit.entry_write &&
            !out.scalar_slots && !out.floating && out.bytes==out.needed) {
            for (auto bits=audit.consumers&~audit.unresolved;bits;bits&=bits-1) {
                const auto i=std::countr_zero(bits);
                if (!prior.bytes[i] && !prior.needed[i]) prior.bytes[i]=prior.needed[i]=out.bytes[i];
            }
        }
        return out;
    }
    if (!classify && !owner && !path && !copies && out.indexed && !out.complete &&
        !out.conflict && steps && steps>=allowance-steps && !audit.indices.empty() && audit.local && audit.local->graph &&
        audit.local->graph->partition_valid && audit.local->ordinary(image,false,audit.fixed_tables)) {
        // Reuse only the remaining allowance. A cache hit pays for
        // both walks, even when this optional pass fails.
        const auto before=steps;
        auto refined=inspect_reads(image,target,steps,nullptr,nullptr,nullptr,&audit);
        work-=before-steps;
        if (!refined.conflict && (refined.complete ||
            (audit.fixed_tables && refined.registers_only && !out.registers_only))) return refined;
    }
    if (audit.fixed_tables) return out; // never replace a scoped table with an ordinary retry
    audit.local.reset();
    // Precision adds states to the fixed point. Never charge an
    // unrelated integer proof for them or let a second cutoff erase
    // a completed entry walk. The cache bills both inspections.
    if (!classify && !owner && !path && !copies && out.complete && out.normal &&
        out.typed && !out.conflict && !out.self_call && !out.escaped && !out.indexed && !out.modified &&
        !out.returned_storage && !out.untraced && steps && steps>=allowance-steps &&
        (out.return_lanes==0x00f0 || out.return_lanes==0x0f00 || out.return_lanes==0xf000)) {
        const auto before=steps;
        const auto ordinal=static_cast<Byte>(std::countr_zero(out.return_lanes)/4);
        auto refined=inspect_reads(image,target,steps,nullptr,nullptr,nullptr,nullptr,ordinal);
        work-=before-steps;
        if (refined.complete && !refined.conflict) return refined;
    }
    return audit.reads;
}

WinEntryReads win64_table_reads(const Image &image,U32 target,unsigned &work,const WinPathInputs &bounds) {
    bool plain=false;
    const auto end=audit_end(image,target,plain);
    if (!end || !plain || !work) return {};
    FlowListing listing;
    bool closed=close_input_tables(image,listing,target,*end,UINT32_MAX,0,work);
    for (unsigned i=0;!closed && work && i<4;++i)
        if (bounds.mask&(1u<<i))
            closed=close_input_tables(image,listing,target,*end,EntryReads::win[i],U32(bounds.values[i]),work);
    if (!closed || !work) return {};
    return inspect_reads(image,target,work,nullptr,nullptr,nullptr,nullptr,0,0,nullptr,
                         AbiBody::scoped(std::move(listing),{target,*end}));
}

// Only an actual ordinary exit can witness a register relay. A
// missing body, an overwrite (including a partial one) or a call
// beyond the inspected leaf cannot justify keeping the carrier.
void EntryCheck::cross(const Image &image,Entry &s,U32 target,unsigned &work) const {
    unsigned carriers=mask;
    if (kind==Kind::Relay) {
        carriers=0;
        for (auto m=win64_abi.preserved_gpr();m;m&=m-1) {
            const auto id=std::countr_zero(m);
            if (s.copies[id].intact_copy) carriers|=1u<<id;
        }
        if (!carriers) return;
    } else if (!s.before_self) return;
    if (kind!=Kind::Leaf && target!=UINT32_MAX && abi_at(image,target).id==AbiId::Win64) {
        EntryCheck child{kind==Kind::Relay ? Kind::Helper : Kind::Leaf,carriers};
        const auto cap=std::min(work,kind==Kind::Relay ? win64_relay_limit : win64_helper_limit);
        auto left=cap;
        const auto r=inspect_reads(image,target,left,nullptr,nullptr,nullptr,nullptr,0,0,&child);
        work-=cap-left;
        if (r.complete && r.normal && r.independent_return && !r.self_call &&
            !r.conflict && !(r.written_gpr&carriers)) return;
    }
    if (kind==Kind::Relay) {
        for (auto m=carriers;m;m&=m-1) s.copies[std::countr_zero(m)]={};
    } else s.before_self=false;
}

WinExtent win64_stack_extent(const Image &image,U32 target,unsigned slots,unsigned &work,
                             const WinFrameInputs &inputs) {
    // A tail reuses the interval through EntryFlow::follow. A child
    // CALL starts one word below the current stack allocation.
    EntryCheck::Frames frames;
    frames.inputs=&inputs;
    frames.pending.push_back({target,int(win64_abi.entry_stack(slots))});
    auto &root=frames.active();
    root.registers.fill(none);
    root.registers[4]=0;
    if (inputs.limit>span-8 || inputs.first>inputs.limit ||
        slots>WinStackWidths{}.size() || inputs.first<win64_abi.caller_stack(slots)) return WinExtent::Open;
    frames.caller_first=int(inputs.first)+8;
    frames.caller_end=int(inputs.limit)+8;
    for (unsigned i=0;i<4+slots;++i) {
        const auto at=inputs.offsets[i];
        if (!at) continue;
        if (at<inputs.first || at>=inputs.limit || !work) return WinExtent::Open;
        --work;
        if (i<4) root.registers[EntryReads::win[i]]=int(at)+8;
        else root.pointers.emplace_back(int(win64_abi.entry_stack(i-4)),int(at)+8);
    }
    EntryCheck check{EntryCheck::Kind::Frame,0,&frames};
    const bool ok=abi_work(frames.pending,[&](const auto &next) {
        const auto pc=next.target; // pending can grow during a transfer
        if (!work) return false;
        --work;
        if (abi_at(image,pc).id!=AbiId::Win64) return false;
        const auto need=frames.obligations.find(frames.active().site);
        frames.required=need==frames.obligations.end() ? 0 : need->second;
        const auto audit=inspect_reads(image,pc,work,nullptr,nullptr,nullptr,nullptr,0,0,&check);
        ++frames.current;
        return audit.complete && audit.normal && !audit.conflict && !audit.indexed &&
            !audit.nonhome_escape && !audit.escaped && !audit.self_call;
    });
    if (!ok) return WinExtent::Open;
    return frames.conditional ? WinExtent::Assumed : WinExtent::Bounded;
}

bool EntryCheck::Frames::List::inspect(const Image &image,U32 target,unsigned &work) {
    if (!work || !image.import_directory.present || abi_at(image,target).id!=AbiId::Win64) return false;
    --work;
    EntryCheck::Frames frames;
    frames.list=this;
    auto &root=frames.pending.emplace_back(EntryCheck::Frames::Window{target,base_slot});
    root.registers.fill(none);
    root.registers[4]=0;
    EntryCheck check{EntryCheck::Kind::Frame,0,&frames};
    const auto audit=inspect_reads(image,target,work,nullptr,nullptr,nullptr,nullptr,0,0,&check);
    return work && format && !audit.conflict && !audit.nonhome_escape && !audit.indexed;
}

bool EntryCheck::Frames::List::relay(const Image &image,const Entry &s,U32 target,unsigned &work) {
    if (s.bytes[0]!=255) return false;
    for (unsigned i=1;i<4;++i) {
        if (s.relative[EntryReads::win[i]]!=base_slot) continue;
        List child{i};
        child.supplied=true;
        if (!child.inspect(image,target,work)) return false;
        const auto source=s.copies[EntryReads::win[std::countr_zero(child.format)]].full;
        if (!std::has_single_bit(source)) return false;
        format=source;
        wide=child.wide;
        return true;
    }
    return false;
}

// A home, a spill, or the address of the fifth word is not a use.
// Require an unbroken va_list and an immutable consuming format.
static unsigned format_read(const Image &image,U32 target,unsigned slot,const FunctionCFG &cfg,
                            U32 entry,U32 site,unsigned &work,bool single) {
    if (!slot || slot>4 || !work) return 0;
    const auto pos=cfg.index_at(site);
    if (pos==FunctionCFG::absent) return 0;
    EntryCheck::Frames::List list{slot};
    if (!list.inspect(image,target,work)) return 0;
    const SSARegister reg{SSARegister::Bank::Gpr,unsigned(EntryReads::win[std::countr_zero(list.format)]),UINT64_MAX};
    const auto origin=BraunSSA(cfg,entry,pos,work,image,reg).sources();
    if (!work || origin.from_entry || origin.unresolved || origin.writers.size()!=1) return 0;
    --work;
    const auto &row=cfg.instructions[origin.writers.front()];
    const auto op=cfg.micro_ir().read(image,row.ip,row.length);
    if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || op.operands[0].size!=64 ||
        !image.loader_unchanged(row.ip,row.length)) return 0;
    const auto rva=xref::static_address(image,row.ip,*op.ins,op.operands[1]);
    if (!rva) return 0;
    const auto bytes=image.at(*rva);
    const unsigned unit=list.wide ? 2 : 1;
    std::array<char,256> buffer;
    unsigned count=0;
    for (;count<buffer.size();++count) {
        if (!work || (count+1)*unit>bytes.size()) return 0;
        --work;
        if (unit==2 && bytes[2*count+1]) return 0;
        if (!(buffer[count]=char(bytes[unit*count]))) break;
    }
    if (count==buffer.size() || !image.readonly_section(*rva,(count+1)*unit) ||
        !image.loader_unchanged(*rva,(count+1)*unit)) return 0;
    std::string_view fmt(buffer.data(),count);
    while (true) {
        const auto mark=fmt.find('%');
        if (mark==fmt.npos) return 0;
        fmt.remove_prefix(mark+1);
        if (!fmt.starts_with('%')) break;
        fmt.remove_prefix(1);
    }
    const auto skip=[&](std::string_view set) {
        while (!fmt.empty() && set.find(fmt.front())!=set.npos) fmt.remove_prefix(1);
    };
    skip("-+ #0");
    skip("0123456789");
    if (fmt.starts_with('.')) {fmt.remove_prefix(1);skip("0123456789");}
    const auto has=[&](std::string_view set){return !fmt.empty() && set.find(fmt.front())!=set.npos;};
    if (single && (slot!=std::bit_width(list.format) || !has("cCdiouxX") ||
                   fmt.find('%',1)!=fmt.npos)) return 0;
    if (has("pSs")) return 255;
    if (has("cCdiouxX")) return 15;
    if (fmt.starts_with("ll") || fmt.starts_with("I64")) {
        fmt.remove_prefix(fmt.front()=='I' ? 3 : 2);
        return has("diouxX") ? 255 : 0;
    }
    if (has("lhw")) {
        const bool string_only=fmt.front()=='w';
        fmt.remove_prefix(1);
        if (has("Ss")) return 255;
        if (has("cC") || (!string_only && has("diouxX"))) return 15;
    }
    return 0;
}

unsigned win64_format_read(const Image &image,U32 target,unsigned slot,const FunctionCFG &cfg,
                           U32 entry,U32 site,unsigned &work) {
    return format_read(image,target,slot,cfg,entry,site,work,false);
}

WinEntryReads win64_stack_reads(const Image &image,U32 target,unsigned &work,const FunctionCode *owner,Byte relay) {
    if (relay && (!std::has_single_bit(relay) || relay>8 || owner)) return {};
    EntryCheck check{EntryCheck::Kind::Relay,relay};
    return inspect_reads(image,target,work,owner,nullptr,nullptr,nullptr,0,0,relay ? &check : nullptr);
}

Byte win64_residual_inputs(const Image &image,U32 ip,const Ins &ins,const Operand *ops,Byte pending) {
    const auto name=ordinary_call(image,ip,ins,ops);
    if (!name.empty()) return fixed_win64_rax_result(name) ? 0 : 255;
    // Only a direct, separately framed ordinary call may intervene.
    // It cannot create a new proof or pass a concrete register value
    // through to the next site. In particular an unknown indirect call
    // or a possible multi-register return must invalidate the boundary.
    if (pending==255 || ins.operand_count_visible!=1 || ins.length!=5 ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !ops[0].imm.is_relative) return 255;
    const auto dest=std::int64_t(ip)+ins.length+ops[0].imm.value.s;
    if (dest<=0 || dest>UINT32_MAX) return 255;
    const auto target=static_cast<U32>(dest);
    const auto owner=image.runtime_piece(target);
    if (!owner || !owner->win64_unwind || owner->begin!=target || owner->entry!=target ||
        owner->end!=owner->entry_end || owner->handler_flags || (ip>=target && ip<owner->end) ||
        (image.has_entry() && target==image.pe.entry_rva) || image.vectorcall_entry(target) ||
        image.go_code(target)) return 255;
    return pending;
}

namespace {
// Chase a missing positive witness through a direct call chain. All
// mappings refer to original physical byte lanes. A helper with an
// open exit can witness a consumption, never absence. A cycle without
// a concrete consumer contributes nothing, even after a permutation.
using Origins=WinReadLinks::Integers;

// Each column is a byte mask in one original GPR. The row tells
// which physical input sees those bytes at a call. No width, ordinal
// or type can be inferred merely from moving them.
struct Demand : AbiEquation<Demand> {
    struct Route {
        Origins bytes{};
        bool checked=false;
    };
    struct Facts {
        std::array<Byte,4> read{},checked{};
        Origins restored{};
        bool operator==(const Facts &) const=default;
    } facts;
    std::vector<Route> routes;
    void connect(Demand &child,Route route) {
        depends(child);
        routes.push_back(route);
    }
    static bool update(Demand &row) {
        const auto before=row.facts;
        for (std::size_t k=0;k<row.routes.size();++k) {
            const auto &route=row.routes[k];
            const auto &next=row.dependencies[k]->facts;
            for (unsigned i=0;i<4;++i) for (unsigned j=0;j<4;++j) {
                const auto bytes=route.bytes[i][j];
                if (!bytes) continue;
                row.facts.read[j]|=bytes&next.read[i];
                if (route.checked) row.facts.checked[j]|=bytes&next.checked[i];
                for (unsigned p=0;p<4;++p)
                    row.facts.restored[p][j]|=bytes&next.restored[p][i];
            }
        }
        return row.facts!=before;
    }
};

// A register audit may begin below an already inspected direct call.
// The adjacent transfer can be open, in which case only a positive
// read can cross it. A checked request may cross closed transfers only.
struct DemandStart {
    std::shared_ptr<const WinReadLinks> links;
    Origins bytes;
    bool closed=false;
};

// Recover the caller CFG only for a disputed first stack word.
// Charge discovery even when the shared listing was already cached.
bool format_word(const Image &image,const WinReadLinks &links,const WinReadLinks::Edge &edge,unsigned &work) {
    if (!edge.first_word_site || edge.first_word_site==UINT32_MAX || !image.import_directory.present || !work)
        return false;
    --work;
    bool plain=false;
    const auto end=audit_end(image,links.owner,plain);
    if (!plain || !end) return false;
    const auto listing=AbiBody::read(image,{links.owner,*end},std::min(work,win64_read_limit),LocalBody::Direct,0);
    work-=std::min(work,std::max(1u,unsigned(listing->ops.size())));
    if (!work || !listing->ordinary(image) || !listing->graph->partition_valid) return false;
    const auto &cfg=*listing->graph;
    const auto i=cfg.index_at(edge.first_word_site);
    if (i==FunctionCFG::absent || cfg.instructions[i].flow!=Flow::Call ||
        cfg.instructions[i].target!=edge.target) return false;
    return win64_format_read(image,edge.target,4,cfg,links.owner,edge.first_word_site,work)==255;
}

// A missing first argument may have stopped only because another
// ordinal's home address escaped. Report that boundary separately.
bool consumed_bytes(const Image &image,WinEntryReads &out,std::span<const DemandStart> starts,
                    unsigned &work,Byte checked=0,WinConsumer mode=WinConsumer::Closed) {
    if (starts.empty() || !out.links || work<win64_relay_limit) return false;
    unsigned slots=static_cast<unsigned>(out.demanded.size());
    const bool pointer=mode==WinConsumer::FirstLoad;
    const bool direct=pointer && !out.gpr[0];
    const bool observed=mode==WinConsumer::Observed;
    const bool physical=mode==WinConsumer::Physical;
    Byte need=checked;
    if (!checked) {
        while (slots && !out.gpr[slots-1] && !out.demanded[slots-1] && !out.xmm[slots-1]) --slots;
        for (unsigned i=0;i<slots;++i)
            if ((out.through&(1u<<i)) && !out.demanded[i] && !out.xmm[i]) need|=static_cast<Byte>(1u<<i);
    }
    // 'need' already excludes unused trailing slots. Index the physical
    // arrays by their own extent, keeping 'slots' for the last-input rule.
    if (!need) return false;
    bool home=false;
    Demand root;
    struct Body : Demand {
        std::shared_ptr<const WinReadLinks> links;
        bool closed=false,valid=false,cursor=false;
        std::uint16_t stack_reads=0;
    };
    std::map<AbiTarget,Body> bodies;
    std::vector<Body *> expand;
    // A high-fanout relay can have many disjoint first-hop
    // consumers. Reserve one helper inspection per distinct edge,
    // bounded by the caller's charged review allowance.
    const auto reserve_rows=observed ? std::clamp(unsigned(out.links->edges.size())*win64_relay_limit,
                                                    win64_read_limit,4*win64_read_limit) : win64_relay_limit;
    const auto allowance=std::min(work,win64_read_limit+reserve_rows);
    AbiBudget budget{allowance};
    unsigned reserve=1; // One evaluation per row and one visit per edge.
    const auto follow=[&](Demand &row,const WinReadLinks &links,const DemandStart *start) {
        for (const auto &edge:links.edges) {
            if (budget.remaining<=win64_relay_limit+reserve) return;
            budget.spend();
            // Spend the shared caller budget only on stack routes
            // carrying one of the requested ordinals.
            bool stack=false;
            if (observed) for (auto mask=unsigned(links.stack_relays);mask;mask&=mask-1) {
                const auto i=std::countr_zero(mask);
                if (!edge.integer_slots[i]) continue;
                if (!start) {stack=true;break;}
                for (unsigned j=0;j<out.demanded.size();++j)
                    stack|=(need&(1u<<j)) && start->bytes[i][j];
                if (stack) break;
            }
            if (!(edge.possible&15) && !stack) continue;
            Demand::Route route{edge.integer,true};
            if (start) {
                route={{},start->closed};
                for (unsigned j=0;j<out.demanded.size();++j) if (need&(1u<<j))
                    for (unsigned i=0;i<4;++i) for (unsigned p=0;p<4;++p)
                        route.bytes[i][j]|=edge.integer[i][p]&start->bytes[p][j];
            } else {
                // A checked full-width consumer has satisfied this
                // input. Its outgoing copies need no further evidence.
                for (unsigned j=0;j<4;++j) if (row.facts.checked[j]==255)
                    for (auto &input:route.bytes) input[j]=0;
            }
            if (physical) {
                const auto j=std::countr_zero(need);
                if (!edge.intact_copy || edge.integer[j][j]!=255 || (!start && !(edge.whole[j]&need))) continue;
                route.checked=true;
                route.bytes={};
                route.bytes[j][j]=edge.integer[j][j];
            } else if (pointer) {
                if (!edge.intact_copy || route.bytes[0][0]!=255 || (direct && !(edge.whole[0]&1))) continue;
                route.bytes={};
                route.bytes[0][0]=edge.integer[0][0];
            }
            if ((route.bytes==Origins{} && !stack) || abi_at(image,edge.target).id!=AbiId::Win64) continue;
            const auto [it,first]=bodies.try_emplace(AbiTarget{edge.target,AbiId::Win64});
            auto &node=it->second;
            if (first) {
                const auto limit=checked && budget.remaining>win64_read_limit+reserve ?
                    win64_read_limit : win64_relay_limit;
                auto left=limit;
                const bool endpoint=physical && !start;
                EntryCheck check{endpoint ? EntryCheck::Kind::Operand : EntryCheck::Kind::Direct,need};
                const auto child=(direct || endpoint) ? inspect_reads(image,edge.target,left,nullptr,nullptr,nullptr,nullptr,0,0,&check) :
                    physical ? win64_stack_reads(image,edge.target,left,nullptr,need) : cached_stack_reads(image,edge.target,left);
                budget.spend(limit-left);
                // A recursive or incomplete body can still contain an
                // actual consumer. Only positive byte facts may leave it.
                if (child.conflict || (!observed && child.self_call) || child.returned_storage) continue;
                if (checked==1 && mode==WinConsumer::Closed && !out.gpr[0] && out.bytes[0] &&
                    child.normal && child.complete && child.escaped && !child.nonhome_escape && !child.indexed &&
                    !child.gpr[0] && (child.through&1) && edge.intact_copy && (edge.whole[0]&1))
                    home=true;
                node.closed=!observed && child.normal && !child.escaped &&
                    ((child.complete && !child.indexed) || (checked && child.registers_only));
                node.cursor=observed && child.nonhome_escape;
                if (observed) for (unsigned p=0;p<child.local_stack.size();++p)
                    if (child.local_stack[p]==255) node.stack_reads|=static_cast<std::uint16_t>(1u<<p);
                bool propagate=(child.through&15) || (observed && child.links && child.links->stack_relays);
                if (physical) {
                    if (!endpoint && (!child.complete || !child.normal || child.indexed)) continue;
                    const auto j=std::countr_zero(need);
                    const bool integer=child.gpr[j]==255 && !child.xmm[j] && !child.consumed[j];
                    if (integer && child.relay_operand && left) {
                        node.facts.checked[j]=node.facts.read[j]=255;
                        propagate=false;
                    } else {
                        if (endpoint) continue;
                        node.facts.read[j]=child.demanded[j];
                        propagate=integer && (child.through&need) && !(child.untraced&need);
                    }
                } else if (pointer) {
                    // Only an actual dereference is a positive endpoint.
                    // A later escape or terminal exit cannot erase it,
                    // but cannot authorize another transfer either.
                    if (child.xmm[0] || child.consumed[0] || (child.saved_home&1)) continue;
                    if (direct) {
                        if (!child.complete || !child.normal || child.indexed || child.nonhome_escape ||
                            ((child.modified|child.untraced)&1)) continue;
                    } else if (child.gpr[0]!=255) continue;
                    node.closed&=child.complete && !child.indexed && !(child.untraced&1);
                    if (child.first_load && child.gpr[0]==255 && child.demanded[0]==255) node.facts.read[0]=255;
                    else if (!direct && !node.closed) continue;
                    propagate&=(direct || node.closed) && !node.facts.read[0];
                } else {
                    if (checked && !observed && !node.closed) continue;
                    node.facts.read=child.demanded;
                    for (unsigned i=0;i<4;++i) node.facts.restored[i][i]=child.restored[i];
                }
                ++reserve;
                node.valid=true;
                if (!physical && node.closed) node.facts.checked=node.facts.read;
                if (propagate && child.links) {
                    node.links=child.links;
                    expand.push_back(&node);
                }
            }
            if (!node.valid) continue;
            auto words=node.stack_reads;
            // The same target can receive a different format at
            // another site. Never publish this bit in the shared node.
            if (stack && start && node.cursor && !(words&1) && edge.first_word_site &&
                budget.remaining>reserve+win64_relay_limit) {
                const auto cap=std::min(win64_read_limit,budget.remaining-reserve-win64_relay_limit);
                auto left=cap;
                if (format_word(image,links,edge,left)) words|=1;
                budget.spend(cap-left);
            }
            if (stack && words) for (unsigned i=0;i<4;++i) {
                if (!(edge.integer_slots[i]&words)) continue;
                if (start) {
                    for (unsigned j=0;j<row.facts.read.size();++j) if (need&(1u<<j))
                        row.facts.read[j]|=start->bytes[i][j];
                } else row.facts.read[i]=255;
            }
            if (route.bytes==Origins{}) continue;
            ++reserve;
            if (!physical) route.checked&=node.closed;
            row.connect(node,route);
        }
    };
    // Prioritize closed arms. Each distinct body is decoded once.
    // A bounded, unexpanded edge contributes no positive witness.
    for (bool closed:{true,false}) for (const auto &start:starts)
        if (start.closed==closed) follow(root,*start.links,&start);
    abi_work(expand,[&](Body *node){follow(*node,*node->links,nullptr);return true;});
    const bool solved=solve_abi(root,budget,Demand::update);
    work-=allowance-budget.remaining;
    if (!solved) return false;
    for (unsigned j=0;j<out.demanded.size();++j) {
        if (!(need&(1u<<j))) continue;
        out.demanded[j]|=root.facts.read[j];
        if (physical) out.relay_operand=root.facts.checked[j]==255;
        else if (root.facts.checked[j]) out.downstream|=static_cast<Byte>(1u<<j);
        if (!checked && j+1<slots)
            for (unsigned i=0;i<4;++i) if (i!=j) out.routed[j]|=root.facts.restored[i][j];
    }
    return home && !out.demanded[0];
}
} // namespace

// A caller can hand a still-pristine incoming stack slot to a helper
// by address. Supply positive evidence for an already proposed width
// only. A helper never supplies a slot count or closes an open exit.
bool win64_addressed_reads(const Image &image,WinEntryReads &out,const WinStackWidths &expected,
                           unsigned &work,unsigned relay) {
    if (!out.links || out.self_call || !out.normal || !out.escaped || out.conflict ||
        out.returned_storage) return false;
    unsigned wanted=0;
    for (unsigned i=0;i<expected.size();++i)
        if (!out.bytes[i] && (expected[i]==32 || expected[i]==64)) wanted|=1u<<i;
    if (!wanted) return false;
    bool changed=false;
    for (const auto &edge:out.links->edges) {
        if (!wanted || work<=win64_helper_limit) break;
        --work;
        if (!std::ranges::any_of(edge.addressed,[&](unsigned mask){return mask&wanted;}) ||
            edge.target==out.links->owner || image.vectorcall_entry(edge.target)) continue;
        unsigned budget=win64_helper_limit;
        const auto child=cached_stack_reads(image,edge.target,budget);
        work-=win64_helper_limit-budget;
        if (!child.complete || !child.normal || child.escaped || child.indexed || child.conflict ||
            child.self_call || child.returned_storage) continue;
        if (relay) {
            // The helper must read the slot at that same ordinal
            // without writing the register used to preserve its value.
            const auto piece=image.runtime_piece(edge.target);
            if (!piece || piece->handler_flags || !std::has_single_bit(relay) || relay>8) continue;
            const auto index=std::countr_zero(relay);
            const auto saved=edge.resubmitted[index];
            if (!saved || (saved&child.written_gpr) || edge.address_site==UINT32_MAX ||
                !std::has_single_bit(edge.addressed[index])) continue;
            AbiBudget frame{work};
            const bool ok=win64_allocated_frame(image,edge.target,piece->end,frame);
            work=frame.remaining;
            if (!ok) continue;
        }
        for (unsigned i=0;i<4;++i) {
            if (relay && relay!=(1u<<i)) continue;
            for (auto mask=wanted&edge.addressed[i];mask;mask&=mask-1) {
                const auto j=std::countr_zero(mask);
                if (child.pointed_bits[i]!=expected[j]) continue;
                out.bytes[j]=out.needed[j]=expected[j]==64 ? 255 : 15;
                wanted&=~(1u<<j);
                changed=true;
            }
        }
    }
    return changed;
}

void win64_integer_consumers(const Image &image,WinEntryReads &out,unsigned required,unsigned &work,WinConsumer mode) {
    if (mode==WinConsumer::FirstLoad && required!=1) return;
    const bool physical=mode==WinConsumer::Physical;
    const bool observed=mode==WinConsumer::Observed;
    if (!out.links || out.links->relay!=(physical ? required : 0u) || out.conflict || out.returned_storage) return;
    if (!observed && (!out.complete || !out.normal || out.self_call || out.indexed ||
        (out.escaped && (!physical || out.initial!=out.bytes)))) return;
    Byte pending=0;
    Origins original{};
    const auto routed=out.through|(observed ? out.links->stack_relays : 0u);
    for (unsigned i=0;i<4;++i) {
        const auto bit=1u<<i;
        if (!(required&routed&bit) || out.xmm[i] || out.consumed[i] || out.demanded[i]) continue;
        pending|=static_cast<Byte>(bit);
        original[i][i]=255;
    }
    if (!pending || (physical && !std::has_single_bit(pending))) return;
    DemandStart start{out.links,original,!observed && !physical && !(mode==WinConsumer::FirstLoad && !out.gpr[0])};
    if (consumed_bytes(image,out,{&start,1},work,pending,mode)) {
        // Spend only the remaining allowance on the stricter, unchanged
        // RCX path. Only an actual load can contribute a positive read.
        start.closed=false;
        consumed_bytes(image,out,{&start,1},work,1,WinConsumer::FirstLoad);
    }
}

// Only a real consumer of a transported low scalar can use an
// inferred leaf. Preserve the possible-through mask. Neither anonymous
// code nor a cached observation can settle an absent argument here.
static WinEntryReads scalar_helper(const Image &image,U32 target,unsigned &work) {
    if (image.runtime_piece(target)) return cached_stack_reads(image,target,work);
    const auto n=win64_leaf_window(image,target,work);
    if (!n) return {};
    return inspect_reads(image,target,work,nullptr,nullptr,nullptr,nullptr,0,target+n);
}

// Local evidence only. The caller must supply a same-precision
// numeric witness. Require a complete direct consumer of the
// original low lanes and of every otherwise transported integer.
// The ordinary callee analysis, never this transfer, fixes the extent.
bool win64_scalar_relay(const Image &image,const WinEntryReads &in,WinStackUse &use,unsigned &work) {
    const auto fp=unsigned(use.vectors);
    if (!in.links || !in.normal || (!in.complete && !in.registers_only) || !in.independent_return ||
        in.conflict || in.self_call || in.indexed || in.returned_storage || in.saved_home ||
        in.bytes!=in.needed || in.typed || in.floating || in.scalar_slots ||
        fp>8 || !std::has_single_bit(fp) || use.untyped!=fp ||
        use.open || use.physical || use.check_return ||
        use.declared || use.gaps || use.discover || use.setters || use.floating || !use.recheck) return false;
    const auto arg=std::countr_zero(fp);
    const auto forwarding=unsigned(use.relayed)|(fp<<4);
    if (use.bits[arg] || in.xmm[arg]!=15 || in.gpr[arg] || in.demanded[arg] || in.consumed[arg] ||
        (in.through&fp) || (in.untraced&forwarding) || (in.through&forwarding)!=forwarding) return false;
    if (in.return_lanes&(15u<<(4*arg))) return false;
    // Multiple possible consumers or an untraced transfer can see
    // different lanes. Resolve only the unique traced scalar transfer.
    const WinReadLinks::Edge *site=nullptr;
    for (const auto &edge:in.links->edges) {
        if (!work) return false;
        --work;
        if (!(edge.possible&(fp<<4))) continue;
        if (site) return false;
        site=&edge;
    }
    if (!site || (site->possible&forwarding)!=forwarding || work<win64_helper_limit ||
        abi_at(image,site->target).id!=AbiId::Win64 || image.vectorcall_entry(site->target) ||
        site->target==in.links->owner) return false;
    unsigned left=win64_helper_limit;
    const auto child=scalar_helper(image,site->target,left);
    work-=win64_helper_limit-left;
    if (!child.complete || !child.normal || !child.independent_return || child.indexed || child.escaped ||
        child.conflict || child.returned_storage || child.self_call || child.through || child.untraced ||
        std::ranges::any_of(child.bytes,[](Byte b){return b!=0;})) return false;
    auto evidence=in;
    auto verified=use;
    unsigned precision=0,lanes=0;
    for (unsigned i=0;i<4;++i) {
        if (child.xmm[i] || child.consumed[i]) {
            if (precision || (child.exponent[i]!=1 && child.exponent[i]!=2)) return false;
            precision=child.exponent[i];
            lanes=precision==1 ? 1u : 3u;
            if ((site->fragmented&(1u<<i)) || site->scalar_origin(i,lanes)!=unsigned(arg) ||
                child.xmm[i]!=lanes || child.consumed[i]!=lanes || child.gpr[i] || child.demanded[i] ||
                child.numeric[i]) return false;
            continue;
        }
        if (!child.demanded[i] || child.demanded[i]!=child.gpr[i]) continue;
        const auto bits=WinEntryReads::physical_width(child.demanded[i]);
        if (bits!=32 && bits!=64) continue;
        const auto exact=bits==32 ? site->low[i] : site->whole[i];
        if (!(exact&verified.relayed) || !std::has_single_bit(exact)) continue;
        const auto j=std::countr_zero(exact);
        if (use.bits[j]!=bits || site->integer[i][j]!=child.demanded[i]) continue;
        evidence.demanded[j]|=child.demanded[i];
        verified.relayed&=static_cast<Byte>(~exact);
    }
    if (!precision || verified.relayed) return false;
    for (unsigned i=0;i<4;++i) if (i!=unsigned(arg)) {
        const auto bits=use.bits[i];
        if ((bits!=32 && bits!=64) || evidence.gpr[i]!=evidence.demanded[i] ||
            WinEntryReads::physical_width(evidence.demanded[i])!=bits) return false;
    }
    verified.bits[arg]=static_cast<Byte>(32*precision);
    verified.untyped=0;
    evidence.exponent[arg]|=static_cast<Byte>(precision);
    evidence.closed_classifier|=static_cast<Byte>(fp);
    VectorOrigins::use(evidence,lanes<<(4*arg),0);
    consumed_lanes(evidence);
    if (!evidence.observed_positions(verified,15,false,fp)) return false;
    use=verified;
    return true;
}

void win64_forwarded_reads(const Image &image,WinEntryReads &out,unsigned &work,bool check_void) {
    if (!out.links || !out.through || out.self_call || out.escaped || out.conflict ||
        out.returned_storage || std::ranges::any_of(out.bytes,[](Byte v){return v!=0;})) return;
    Byte pending=out.untraced;
    std::vector<DemandStart> successors;
    for (const auto &edge:out.links->edges) {
        // A short prefix can prove consumption. Only a complete,
        // ordinary return can rule out forwarding. This read never
        // asks for the transitive summary of the same target.
        // With no receiver on this edge, the declaration may close
        // the caller without the separate sibling audit. Never miss a
        // late contradiction by paying only for a short helper prefix.
        const bool direct=check_void && !(edge.possible&1);
        if (work<=(direct ? win64_read_limit : win64_helper_limit) || image.vectorcall_entry(edge.target)) {
            if (direct) {
                out.conflict=true;
                return;
            }
            pending|=edge.possible;
            continue;
        }
        --work;
        // A scalar use and a possible forwarded GPR at the same
        // ordinal are a real ambiguity. A short prefix can confirm
        // the GPR, but only the closed helper can rule it out. Spend
        // the existing relay allowance here if it can resolve that
        // conflict. A cached walk is charged its full logical cost.
        const bool dual=out.complete && out.normal && !out.indexed &&
                        (edge.possible&out.typed) && work>=win64_relay_limit;
        const bool scalar=out.complete && out.normal && !out.indexed && work>=win64_read_limit &&
            std::ranges::any_of(edge.scalar_slots,[](U32 v){return v!=0;});
        const unsigned limit=direct || scalar ? win64_read_limit : dual ? win64_relay_limit : win64_helper_limit;
        unsigned budget=limit;
        unsigned whole=0;
        if (out.complete && out.normal && !out.indexed && !image.runtime_piece(edge.target)) {
            pending|=edge.possible;
            for (unsigned i=0;i<4;++i)
                if ((edge.possible&(16u<<i)) && out.xmm[i]==15 && !out.gpr[i] &&
                    !out.demanded[i] && !out.consumed[i]) whole|=1u<<i;
        }
        const auto child=whole ? scalar_helper(image,edge.target,budget) :
                                 cached_stack_reads(image,edge.target,budget);
        work-=limit-budget;
        if (direct && (!budget || child.conflict || child.self_call || child.returned_storage ||
            std::ranges::any_of(child.bytes,[](Byte b){return b!=0;}))) {
            out.conflict=true;
            return;
        }
        if (whole) {
            bool linked=false;
            for (unsigned i=0;i<4;++i) if (((child.typed&(1u<<i)) || child.exponent[i]) &&
                (whole&(1u<<edge.scalar_origin(i,child.consumed[i])))) linked=true;
            if (!linked) continue;
        }
        if (child.conflict || child.self_call || child.returned_storage) {
            auto remaining=edge.possible;
            // A result buffer at a different position cannot establish
            // a positive relay. A closed child can still discharge the
            // unused integer alternative of an observed scalar. Require
            // it to arrive at exactly one position, with a numeric
            // consumer of the opposite bank at that same position.
            if (out.complete && out.normal && !out.indexed && !child.conflict &&
                !child.self_call && child.complete && child.normal && !child.escaped &&
                !child.indexed && !child.through) {
                for (unsigned j=0;j<4;++j) {
                    const auto bit=1u<<j;
                    if (!(remaining&bit) || !(child.typed&bit) || !out.consumed[j] ||
                        ((child.returned_storage|child.saved_home)&bit) || child.gpr[j] ||
                        child.demanded[j] || child.restored[j] || child.routed[j] ||
                        edge.integer[j][j]!=255) continue;
                    bool alias=false;
                    for (unsigned i=0;i<4;++i) alias|=i!=j && edge.integer[i][j];
                    if (!alias) remaining&=static_cast<Byte>(~bit);
                }
            }
            pending|=remaining;
            continue;
        }
        const auto closed=child.complete && child.normal && !child.escaped && !child.indexed;
        // Only a closed transfer from the exact same low lanes to a
        // numeric stack consumer establishes a scalar. A raw load,
        // a second width or a store with no consumer cannot do so.
        for (unsigned i=0;i<4;++i) if (const auto routes=edge.scalar_slots[i]) {
            const auto bit=static_cast<Byte>(16u<<i);
            if (!scalar || !closed || !std::has_single_bit(routes)) {
                pending|=bit;
                continue;
            }
            const auto slot=std::countr_zero(routes)%16;
            const auto width=routes>>16 ? 64u : 32u;
            const auto bytes=width==32 ? 15u : 255u;
            if (child.bytes[slot]!=bytes || child.needed[slot]!=bytes ||
                (child.scalar_conflict&(1u<<slot)) ||
                (child.scalar_slots&(0x10001u<<slot))!=routes) {
                pending|=bit;
                continue;
            }
            VectorOrigins::use(out,(width==32 ? 1u : 3u)<<(4*i),width);
            out.downstream|=bit;
        }
        if (child.links && (edge.possible&15))
            successors.push_back({child.links,edge.integer,closed});
        for (unsigned i=0;i<4;++i) {
            const auto from=child.demanded[i];
            const auto mask=child.consumed[i];
            const auto bit=1u<<i;
            const bool gpr=!closed || (child.through&bit) || child.gpr[i] || from;
            if (closed && (child.stored_inputs&bit) && from==255 && !child.xmm[i])
                out.stored_inputs|=edge.whole[i];
            const bool xmm=!closed || (child.through&(bit<<4)) || child.xmm[i] || mask ||
                           (child.return_lanes&(15u<<(4*i)));
            for (unsigned j=0;j<4;++j) {
                const auto origin=edge.integer[i][j];
                if (!origin) continue;
                if (gpr) pending|=static_cast<Byte>(1u<<j);
                out.demanded[j]|=static_cast<Byte>(from&origin);
                if (closed && (from&origin)) out.downstream|=static_cast<Byte>(1u<<j);
            }
            const auto &v=edge.vector[i];
            if (xmm) {
                auto origins=VectorOrigins::read(v,15);
                for (unsigned j=0;origins;++j,origins>>=4)
                    if (origins&15) pending|=static_cast<Byte>(16u<<j);
            }
            if (mask) {
                const auto width=(child.typed&bit) ? 32u*std::popcount(unsigned(mask)) : 0u;
                // A scalar double needs both adjacent original lanes,
                // in order. A shuffle may only carry raw bytes.
                const auto sources=VectorOrigins::read(v,mask);
                const bool ordered=edge.ordered(i,mask);
                VectorOrigins::use(out,sources,ordered ? width : 0u);
                // An exact relay into a classifier is positive evidence
                // even on a bounded path. It cannot close that path,
                // exclude other inputs or supply a numeric type alone.
                if (const auto j=edge.scalar_origin(i,mask); j<4 && child.exponent[i]) {
                    out.exponent[j]|=child.exponent[i];
                    if (closed && !child.through && !child.untraced)
                        out.closed_classifier|=static_cast<Byte>(1u<<j);
                }
                if (ordered && width && closed)
                    for (unsigned j=0,remaining=sources;remaining;++j,remaining>>=4)
                        if (remaining&15) out.downstream|=static_cast<Byte>(16u<<j);
            }
        }
    }
    out.through=pending;
    consumed_lanes(out);
    consumed_bytes(image,out,successors,work);
}

static bool consumes_accumulator(const Ins &ins,const Operand *v) {
    if (ins.operand_count_visible!=2 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
        return false;
    const auto accumulator=[](const Operand &a) {
        return a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.actions&ZYDIS_OPERAND_ACTION_READ) &&
            (a.reg.value==ZYDIS_REGISTER_EAX || a.reg.value==ZYDIS_REGISTER_RAX);
    };
    if (ins.mnemonic==ZYDIS_MNEMONIC_TEST || ins.mnemonic==ZYDIS_MNEMONIC_CMP) {
        if (accumulator(v[0]) && accumulator(v[1])) return ins.mnemonic==ZYDIS_MNEMONIC_TEST;
        if (ins.mnemonic==ZYDIS_MNEMONIC_TEST && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            !v[1].imm.value.u) return false;
        return accumulator(v[0]) || accumulator(v[1]);
    }
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY)
        return accumulator(v[1]);
    const int id=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(v[0].reg.value) : -1;
    if (id<=0 || id==4) return false;
    if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY)
        return v[1].mem.base==ZYDIS_REGISTER_RAX || v[1].mem.index==ZYDIS_REGISTER_RAX;
    return (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD) &&
        accumulator(v[1]);
}

// A register exchange transports a value. Its use as an address, or
// an unconditional store through memory, observes that value. Keep
// this evidence distinct from an unambiguous integer result channel.
static bool observes_result(const MicroOp &op,const FunctionOp &row,Flow flow) {
    const auto &ins=*op.ins;
    if (!op.gpr(0).read) return false;
    if (flow!=Flow::Next)
        return !row.direct && !row.linked() && ins.operand_count_visible==1 &&
            (ins.mnemonic==ZYDIS_MNEMONIC_CALL || ins.mnemonic==ZYDIS_MNEMONIC_JMP) &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
    if (address_hint(ins) || !visible_data(ins)) return false;
    const auto operands=op.operands.first(ins.operand_count_visible);
    if (operands.size()==2 && operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        operands[0].reg.value==operands[1].reg.value &&
        (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_CMP ||
         ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB)) return false;
    for (const auto &v:operands) {
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (gpr_number(v.mem.base)==0 || gpr_number(v.mem.index)==0)) return true;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(v.reg.value)!=0) continue;
        if (v.reg.value!=ZYDIS_REGISTER_AH && (v.actions&ZYDIS_OPERAND_ACTION_READ) &&
            !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return true;
        if (ins.mnemonic==ZYDIS_MNEMONIC_XCHG && v.size>=32 && op.memory().writes) return true;
    }
    return false;
}

// Follow one unbroken part of the frozen block. Both questions stop
// on the first clobber, including partial or conditional changes.
// A scalar identity requires stricter corroboration than a getter.
WinResultUse win64_result_use(const Image &image,const FunctionCode &code,U32 call,unsigned &work) {
    const auto &cfg=function_cfg(image,code);
    const auto at=cfg.index_at(call);
    if (at==FunctionCFG::absent || cfg.instructions[at].stops()) return {};
    auto row=code.ops.find(call);
    if (row==code.ops.end()) return {};
    const auto &block=cfg.blocks[cfg.owner[at]];
    bool integer=true;
    for (unsigned i=at+1;i<=block.last && work && (integer || i-at<=16);++i) {
        --work;
        const auto &flow=cfg.instructions[i];
        if (++row==code.ops.end() || row->first!=flow.ip || row->second.incoming ||
            row->second.non_branch_entry || row->second.remote_label ||
            cfg.instructions[i-1].ip+cfg.instructions[i-1].length!=flow.ip) break;
        const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
        if (!op || micro::opaque(*op.ins)) break;
        const auto &ins=*op.ins;
        const bool data=flow.flow==Flow::Next;
        integer&=data && !row->second.indirect_entry;
        if (integer && consumes_accumulator(ins,op.operands.data()))
            return {i-at<=16 && observes_result(op,row->second,flow.flow),true};
        if (i-at<=16 && observes_result(op,row->second,flow.flow)) return {true,false};
        if (!data || (!address_hint(ins) && !visible_data(ins))) break;
        const auto rax=op.gpr(0),xmm=op.low_vector(0);
        if (rax.read || rax.written) break;
        if (ins.operand_count_visible!=2 || ins.address_width!=64 || xmm.read || xmm.written ||
            op.gpr(4).written || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA)) integer=false;
        if (integer && op.operands[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto &dst=op.operands[0];
            if (dst.mem.base!=ZYDIS_REGISTER_RSP || dst.mem.index!=ZYDIS_REGISTER_NONE ||
                dst.mem.disp.value<0) integer=false;
        }
    }
    return {};
}

namespace {
// An incoming XMM0 can be preserved by a branch of an integer
// function. The consumer must actually see RAX, and no continuation
// may read that same vector result. A reference before this call is
// relevant only if a back edge can still reach it with the value live.
enum class Scope { Entry, Site, Continuation, Receiver, RepeatedReceiver, ScalarCaller };
bool unused_bank(const Image &,U32,const WinEntryReads &,Byte,bool,unsigned &,Scope=Scope::Entry,
                 const FunctionCode *code=nullptr,U32 next=0);

bool status_pair(const MicroOp &test,const MicroOp &jump) {
    return test && jump && test.ins->mnemonic==ZYDIS_MNEMONIC_TEST &&
        jump.ins->raw.imm[0].is_relative && jump.ins->raw.imm[0].value.s &&
        (jump.ins->mnemonic==ZYDIS_MNEMONIC_JZ || jump.ins->mnemonic==ZYDIS_MNEMONIC_JNZ) &&
        test.ins->operand_count_visible==2 && test.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        test.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        test.operands[0].reg.value==ZYDIS_REGISTER_AL && test.operands[1].reg.value==ZYDIS_REGISTER_AL;
}

bool status_test(const Image &image,U32 owner,U32 next,unsigned &work) {
    if (!next || next==UINT32_MAX || work<2) return false;
    const auto frame=image.runtime_piece(next);
    if (!frame || frame->entry!=owner || frame->begin!=owner || frame->begin==next || frame->handler_flags)
        return false;
    work-=2;
    const MicroIR ir;
    const auto test=ir.read(image,next);
    if (!test || test.ins->length>=frame->end-next) return false;
    const auto jump=ir.read(image,next+test.ins->length);
    if (!status_pair(test,jump)) return false;
    const unsigned length=test.ins->length+jump.ins->length;
    return length<=frame->end-next && image.loader_unchanged(next,length) &&
        image.readonly_section(next,length,true);
}

bool status_test(const Image &image,const FunctionCFG &cfg,unsigned i,unsigned &work) {
    if (work<2 || i+2>=cfg.instructions.size()) return false;
    const auto &call=cfg.instructions[i],&use=cfg.instructions[i+1],&branch=cfg.instructions[i+2];
    if (use.ip!=call.ip+call.length || use.flow!=Flow::Next || branch.ip!=use.ip+use.length ||
        branch.flow!=Flow::Conditional || cfg.owner[i]!=cfg.owner[i+1] || cfg.owner[i+2]!=cfg.owner[i+1]) return false;
    work-=2;
    const auto test=cfg.micro_ir().read(image,use.ip,use.length);
    const auto jump=cfg.micro_ir().read(image,branch.ip,branch.length);
    return status_pair(test,jump);
}

bool fresh_ecx(const Image &image,const FunctionCFG &cfg,unsigned i,unsigned &work) {
    if (!work || !i || cfg.owner[i]!=cfg.owner[i-1]) return false;
    const auto &prev=cfg.instructions[i-1];
    if (prev.flow!=Flow::Next || prev.ip+prev.length!=cfg.instructions[i].ip) return false;
    --work;
    const auto mov=cfg.micro_ir().read(image,prev.ip,prev.length);
    if (!mov || mov.ins->operand_count_visible!=2 || mov.ins->address_width!=64 ||
        (mov.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
        mov.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || mov.operands[0].reg.value!=ZYDIS_REGISTER_ECX)
        return false;
    const auto ecx=mov.gpr(1);
    return ecx.zero==UINT64_MAX || (!ecx.read && mov.ins->mnemonic==ZYDIS_MNEMONIC_MOV &&
        (mov.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE || mov.operands[1].type==ZYDIS_OPERAND_TYPE_MEMORY));
}

// A local ECX use alone cannot exclude a forwarded XMM0. Audit
// every such route as well as the submitted integer and any status.
bool consumes_first(const Image &image,const FunctionCFG &cfg,unsigned i,const WinEntryReads &child,
                    unsigned &work) {
    if (child.touches_xmm0 || child.terminated || child.returned_storage || child.gpr[0]!=15 ||
        !child.demanded[0] || child.demanded[0]>15 || !fresh_ecx(image,cfg,i,work)) return false;
    if (child.return_lanes && (child.return_lanes!=15 || child.demanded[0]!=15 ||
        !child.status_bytes || !status_test(image,cfg,i,work))) return false;
    return unused_bank(image,cfg.instructions.front().ip,child,16,false,work,Scope::Continuation);
}

enum class VectorUse { Integer, Copy, AfterCall };
bool ignores_vector(const Image &image,const FunctionCFG &cfg,U32 next,U32 target,AbiBudget &budget,
                    VectorUse use=VectorUse::Integer) {
    const auto at=cfg.index_at(next);
    if (at==FunctionCFG::absent || cfg.exceptions || cfg.has_extra_entry(cfg.instructions.front().ip))
        return false;
    // Do not model a call as an unconditional vector overwrite.
    // Reject unknown continuations and keep following the actual
    // lanes even across an ordinary direct ABI boundary.
    const auto step=[&](LiveInput<unsigned> &lanes,unsigned i,unsigned &work) {
        const auto &flow=cfg.instructions[i];
        const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
        if (!op || flow.interrupt || flow.no_return || micro::opaque(*op.ins) ||
            restores_vector_state(op.ins->mnemonic) ||
            (flow.flow==Flow::Stop && (use==VectorUse::Copy || op.ins->mnemonic!=ZYDIS_MNEMONIC_RET))) {
            return lanes.unknown();
        }
        const auto v=op.low_vector(0);
        lanes.apply(static_cast<unsigned>(v.read),static_cast<unsigned>(v.replaced));
        auto &live=lanes.live;
        // Another call of this very target is checked by the same
        // bank proof. Its return may still carry the old XMM0.
        const bool tail=use==VectorUse::AfterCall && flow.flow==Flow::Jump &&
            cfg.blocks[cfg.owner[i]].exit==FunctionCFG::Exit::Tail;
        if (!live || (!tail && flow.flow!=Flow::Call) || (target && flow.target==target)) return;
        if (flow.target && flow.target!=UINT32_MAX && abi_at(image,flow.target).id==AbiId::Win64 &&
            work>=win64_read_limit) {
            const auto child=cached_stack_reads(image,flow.target,work);
            if (child.complete && child.normal && !child.conflict && !child.escaped &&
                !child.self_call && !child.indexed && !child.xmm[0] && !child.consumed[0]) {
                // Even a verified integer call may leave XMM0
                // physically unchanged. Reject an explicit read before
                // the next independently prepared call, RET or overwrite.
                if (use==VectorUse::AfterCall) {
                    if (child.gpr[0] && !(child.untraced&16) && (tail ?
                        child.demanded[0] && !(child.through&16) : fresh_ecx(image,cfg,i,work))) live=0;
                    else lanes.unknown();
                    return;
                }
                if (child.through&16) {
                    if (use==VectorUse::Copy && consumes_first(image,cfg,i,child,work) &&
                        ignores_vector(image,cfg,flow.ip+flow.length,target,budget,VectorUse::AfterCall))
                        live=0;
                    else lanes.unknown();
                    return;
                }
                live&=child.return_lanes;
                // An internal caller with no vector use may test a
                // narrow integer predicate. The consumed first GPR,
                // complete status on every exit and immediate branch
                // rule out a second simultaneous scalar return.
                if (live && !target && child.status_bytes && child.gpr[0]==255 &&
                    child.demanded[0]==255 && !child.touches_xmm0 && !child.returned_storage &&
                    child.return_lanes==15 && status_test(image,cfg,i,work)) live=0;
                return;
            }
        }
        lanes.unknown();
    };
    return unused_bits(cfg,at,15u,budget,budget,step);
}

// Local corroboration cannot spend another site's relay allowance.
// Both cached and cold child inspections debit this same budget.
bool ignores_vector(const Image &image,const FunctionCode &code,U32 next,U32 target,VectorUse use,unsigned &work) {
    if (!next || !code.bound || code.windowed || code.fragment || code.inferred || code.overlap ||
        code.switch_limited || code.resume_rva || !code.partial.empty() ||
        code.ops.size()>win64_read_limit) return false;
    const auto allowance=std::min(work,3*win64_read_limit);
    AbiBudget budget{allowance};
    const auto dead=ignores_vector(image,function_cfg(image,code),next,target,budget,use);
    work-=allowance-budget.remaining;
    return dead;
}

bool ignores_vector(const Image &image,U32 entry,U32 next,unsigned &work) {
    const auto piece=image.runtime_piece(entry);
    if (!piece || piece->entry!=entry || piece->begin!=entry || piece->end!=piece->entry_end ||
        piece->handler_flags || !piece->win64_unwind || next>=piece->end ||
        piece->end-entry>std::min(4096u,work) || !image.loader_unchanged(entry,piece->end-entry) ||
        !image.contiguous_code(entry,piece->end-entry) || !image.readonly_section(entry,piece->end-entry,true))
        return false;
    const FlowRange range{entry,piece->end};
    const auto listing=peer_listing(image,range,nullptr);
    AbiBudget budget{work};
    const auto ok=budget.spend(static_cast<unsigned>(listing.ops.size())) && !listing.ops.empty() &&
        listing.ops.front().ip==entry && !listing.overlapping && listing.partial.empty() &&
        listing.switches.empty() && listing.jumps.empty() &&
        ignores_vector(image,FunctionCFG(listing,{},range),next,0,budget);
    work=budget.remaining;
    return ok;
}

Byte forwarded_bank(const WinReadLinks::Edge &edge,Byte mask) {
    Byte forwarded=0;
    for (unsigned i=0;i<4;++i) for (unsigned j=0;j<4;++j) {
        if ((mask&(1u<<j)) && edge.integer[i][j]) forwarded|=static_cast<Byte>(1u<<i);
        if ((mask&(16u<<j)) && (VectorOrigins::read(edge.vector[i],15)&(15u<<(4*j))))
            forwarded|=static_cast<Byte>(16u<<i);
    }
    return forwarded;
}

bool integer_path(const WinEntryReads &r) {
    return r.integer_exits && !r.touches_xmm0 && !r.returned_storage &&
        (!r.return_lanes || r.return_lanes==15);
}

bool carries_vector(const WinEntryReads &r,Byte mask) {
    for (unsigned i=0;i<4;++i)
        if ((mask&(16u<<i)) && (r.return_lanes&(15u<<(4*i)))) return true;
    return false;
}

// An integer caller can leave XMM0 untouched right through its own
// RET. A child may do the same, but only a unique direct edge with a
// real accumulator use can disambiguate that child's result. Retain
// every other return alias, including a partial low-lane merge.
bool returned_vector(const Image &image,const WinEntryReads &r,Byte mask,bool integer,
                     U32 next,unsigned &work) {
    if (!carries_vector(r,mask)) return false;
    if (!integer || !integer_path(r) || r.return_lanes!=15 || !next || next==UINT32_MAX || !work)
        return true;
    // With no frozen caller only the first in-range instruction can
    // corroborate the integer channel.
    --work;
    const auto frame=image.runtime_piece(next);
    const auto op=MicroIR{}.read(image,next);
    return !frame || frame->begin==next || !op || !op.ins->length || op.ins->length>frame->end-next ||
        !image.loader_unchanged(next,op.ins->length) || !image.readonly_section(next,op.ins->length,true) ||
        !consumes_accumulator(*op.ins,op.operands.data());
}

// A row proves that a particular bank dies on every direct relay.
// The graph shares joins even across callers with different predecessor
// counts. A cycle with no killing edge stays at bottom. No such result
// can escape the current site or supply an argument count on its own.
struct BankProof : AbiEquation<BankProof> {
    std::shared_ptr<const WinReadLinks> links;
    Byte mask=0;
    bool integer=false,proven=false,internal=false;
    // Positions outside a verified declaration never prove absence.
    // Still follow every directly traced carrier to veto true reads.
    Byte veto=0;
    // XMM0 can remain physically unchanged through a leaf with an
    // actual pointer as its first parameter. Require a local address
    // in RCX on every visit and a complete parent register audit
    // showing no use or further return of that vector. Never use a
    // bare RET or an opaque helper to disambiguate a scalar identity.
    bool local_pointer(const Image &image,const WinReadLinks::Edge &edge,const WinEntryReads &leaf,unsigned &work) const {
        return internal && edge.private_first && edge.next && edge.next!=UINT32_MAX &&
            leaf.pointer_leaf && !leaf.touches_xmm0 && leaf.return_lanes==15 && !leaf.typed &&
            ignores_vector(image,links->owner,edge.next,work);
    }
    static bool update(BankProof &row) {
        if (row.proven || !std::ranges::all_of(row.dependencies,[](auto n){return n->proven;}))
            return false;
        row.proven=true;
        return true;
    }
};

bool unconsumed(const WinEntryReads &r,Byte bank,bool site) {
    for (unsigned i=0;i<4;++i) {
        if ((bank&(1u<<i)) && (r.gpr[i] || r.demanded[i] || r.restored[i] || (!site && r.routed[i])))
            return false;
        if ((bank&(16u<<i)) && (r.xmm[i] || r.consumed[i])) return false;
    }
    return true;
}

bool unread(const WinEntryReads &r,Byte bank,Scope scope,bool root=false) {
    const bool site=scope==Scope::Site;
    if ((!r.complete || r.indexed) && (site || !r.registers_only)) return false;
    if (!r.normal || r.conflict || r.self_call || r.returned_storage ||
        (r.escaped && (!root || site || r.local_escape || r.nonhome_escape))) return false;
    return (site || !((r.untraced|r.saved_home)&bank)) && unconsumed(r,bank,site);
}

bool unused_bank(const Image &image,U32 owner,const WinEntryReads &out,Byte bank,bool integer,
                 unsigned &work,Scope scope,const FunctionCode *code,U32 next_ip) {
    const bool receiver=scope==Scope::Receiver || scope==Scope::RepeatedReceiver;
    const bool replaced=receiver && out.local_receiver();
    const auto remaining=receiver && !replaced ? bank : static_cast<Byte>(out.through&bank);
    bool value=!receiver || out.scalar_result;
    if (!out.complete || out.indexed || !out.links || owner==out.links->owner || (!remaining && !replaced))
        return false;
    const auto eligible=[&](U32 target) {
        const auto piece=image.runtime_piece(target);
        return piece && !piece->handler_flags && abi_at(image,target).id==AbiId::Win64 &&
            (scope==Scope::Site || !image.has_entry() || target!=image.pe.entry_rva);
    };
    const bool site=scope==Scope::Site;
    if (!site && (!unread(out,bank,scope,true) || !eligible(out.links->owner))) return false;
    integer=integer && integer_path(out) && (site || work>=win64_read_limit);
    if (integer && !site) {
        const auto caller=cached_stack_reads(image,owner,work);
        unsigned local=3*win64_read_limit;
        integer=caller.complete && caller.normal && !caller.indexed && !caller.conflict &&
            !caller.return_lanes && !caller.self_call && (!caller.touches_xmm0 ||
            (code && ignores_vector(image,*code,next_ip,out.links->owner,VectorUse::Integer,local)));
    }
    const bool continuation=scope==Scope::Continuation;
    // A direct call may return through an arm which skipped a
    // whole-vector copy. The possible identity must have no local
    // consumer or relay and die before this caller reads it or
    // returns. Never publish this as an entry fact.
    // A fully resubmitted integer bank and an observed accumulator
    // result can leave XMM0 untouched on the way out. An unused
    // volatile return carrier is not itself a vector argument.
    const bool scalar=scope==Scope::ScalarCaller;
    if (scalar && ((bank&15) || out.vector_operand || out.touches_xmm0 ||
        (out.return_lanes && out.return_lanes!=15))) return false;
    const bool copy=!scalar && !continuation && !integer && carries_vector(out,bank);
    if (copy && (site || !code || bank!=255 || out.return_lanes!=15 || !out.links->frame_vector ||
        out.scalar_result || out.terminated || (out.through&16) ||
        !ignores_vector(image,*code,next_ip,out.links->owner,VectorUse::Copy,work))) return false;

    BankProof root{{},out.links,remaining,integer};
    if (receiver) root.veto=static_cast<Byte>(~bank);
    std::vector<BankProof *> pending{&root};
    std::map<std::tuple<AbiTarget,Byte,bool,Byte>,BankProof> graph;
    const unsigned limit=site ? win64_relay_limit : win64_read_limit;
    const auto expand=[&](BankProof *node) {
        auto &row=*node;
        const bool first=node==&root;
        Byte covered=0;
        for (const auto &edge:row.links->edges) {
            if (!work) return false;
            --work;
            if (first && copy && (edge.possible&16)) return false;
            const bool direct=receiver && first;
            if (!(edge.possible&(row.mask|row.veto))) continue;
            const auto mask=forwarded_bank(edge,row.mask);
            const Byte extra=row.veto ? forwarded_bank(edge,row.veto) : 0;
            if ((!mask && ((edge.possible&row.mask) || !extra)) || edge.target==owner || edge.target==out.links->owner ||
                work<limit || !eligible(edge.target)) return false;
            unsigned allowance=limit;
            const auto child=cached_stack_reads(image,edge.target,allowance);
            work-=limit-allowance;
            // For an empty bank a child reading the stack could
            // reach into its parent. A register relay alone cannot
            // discharge that obligation.
            if ((bank==255 || receiver) && !site &&
                std::ranges::any_of(child.bytes,[](Byte b){return b!=0;})) return false;
            if (scalar) {
                // A GPR home exposed to a CRT helper cannot contain
                // an incoming vector if neither level ever names one.
                // Do not follow further vector relays or an open edge.
                if ((mask&15) || !child.complete || !child.normal || child.indexed ||
                    child.conflict || child.self_call || child.returned_storage ||
                    child.vector_operand || child.touches_xmm0 || !unconsumed(child,mask,false) ||
                    ((child.untraced|child.through)&mask) ||
                    (child.return_lanes && child.return_lanes!=15)) return false;
                covered|=edge.possible;
                continue;
            }
            if (receiver && mask && (!child.complete || child.indexed)) return false;
            // A non-scalar wrapper needs its own local context. Check
            // its actual recipient or the exact producer of the exit
            // accumulator while auditing the same unresolved edges.
            if (direct && child.complete && child.normal && !child.returned_storage &&
                ((out.return_call && edge.next==out.return_call && child.independent_return &&
                  child.scalar_result && !child.modified) || (replaced && child.demanded[0]==255))) value=true;
            if (extra) {
                if (!unconsumed(child,extra,false) || !child.normal || child.conflict ||
                    child.self_call || child.returned_storage || child.indexed ||
                    (direct && (child.saved_home&extra))) return false;
                if (!child.complete || child.escaped) {
                    // A downstream helper may expose its own upper
                    // homes. This route cannot establish non-use. It
                    // must be disjoint from both hidden positions,
                    // and two independent reset owners must agree.
                    if (scope!=Scope::RepeatedReceiver || mask || direct || !child.escaped ||
                        child.links || (extra&3) || !(extra&12) || ((extra&15)&~child.saved_home) ||
                        (extra&child.through&~child.untraced)) return false;
                    continue;
                }
            }
            if (!unread(child,mask,scope) ||
                (returned_vector(image,child,mask,row.integer,edge.next,work) &&
                 !row.local_pointer(image,edge,child,work) &&
                 !(continuation && first && !out.return_lanes && mask==16 && child.complete &&
                   !child.terminated && !child.indexed && !child.through && !child.links &&
                   child.return_lanes==15 && integer_path(child) &&
                   status_test(image,row.links->owner,edge.next,work)))) return false;
            // A known external boundary in the caller can rule out
            // residuals behind two consumed lower arguments only at
            // this site. Never propagate this as an entry summary.
            if ((child.untraced&mask) && (!site || first || (mask&3) ||
                !child.demanded[0] || !child.demanded[1])) return false;
            covered|=edge.possible;
            const auto more=static_cast<Byte>(mask&child.through);
            const auto veto=static_cast<Byte>(extra&child.through&~mask);
            if (!more && (!veto || (!child.links && !(veto&~child.untraced)))) continue;
            if (!child.links) {
                if (site && !(more&~child.untraced)) continue;
                return false;
            }
            const bool result=row.integer && integer_path(child);
            const auto [it,added]=graph.try_emplace({AbiTarget{edge.target,AbiId::Win64},more,result,veto});
            auto &next=it->second;
            if (added) {
                next.links=child.links;
                next.mask=more;
                next.veto=veto;
                next.integer=result;
                next.internal=(continuation || (integer && bank==255)) && !site && !child.touches_xmm0 &&
                    !child.return_lanes && !child.untraced && !child.saved_home;
                pending.push_back(&next);
            }
            row.depends(next);
        }
        return site || !(row.mask&~covered);
    };
    if (!abi_work(pending,expand)) return false;
    AbiBudget budget{work};
    const auto complete=solve_abi(root,budget,BankProof::update);
    work=budget.remaining;
    return complete && root.proven && value;
}
} // namespace

// With a declared void list the only remaining input can be an
// implicit object or return buffer. Recheck both lower slots even
// after a short helper audit. Require a complete read of every direct
// helper too: a conflicting use outside the declaration vetoes it.
bool win64_no_receiver(const Image &image,U32 owner,const WinEntryReads &out,bool repeated,unsigned &work) {
    if ((!out.scalar_result && (!repeated || out.return_lanes ||
        (!out.local_receiver() && !out.return_call))) ||
        !out.independent_return || out.modified || out.prior_contents || out.escaped ||
        !unread(out,255,Scope::Entry) ||
        std::ranges::any_of(out.bytes,[](Byte b){return b!=0;})) return false;
    const auto scope=repeated ? Scope::RepeatedReceiver : Scope::Receiver;
    return !out.downstream && unused_bank(image,owner,out,3,false,work,scope);
}

bool win64_unused_bank(const Image &image,U32 owner,const WinEntryReads &out,Byte bank,unsigned &work,
                       bool scalar_caller) {
    return unused_bank(image,owner,out,bank,false,work,scalar_caller ? Scope::ScalarCaller : Scope::Entry);
}

// Local preparation can establish a prefix, but it cannot exclude
// an older input still live at an opaque transfer. Look down the
// ordinary call edges before offering that shorter trial. In
// particular, both arms of a branch can share one distant reader.
void win64_check_suffix(const Image &image,U32 target,CallInputs &in) {
    if (in.count && (!in.caller_trial || in.count>=4 || !in.closed_stack || !in.unresolved ||
        in.resolved || in.encoded || in.required || in.alternatives || in.bounded_body ||
        in.vectors || in.stack[0] || in.entry_reads || in.trial || in.stack_use)) return;
    const auto first=in.count;
    const auto pending=static_cast<Byte>(in.unresolved&~((1u<<first)-1));
    if (!pending && first) return;
    const auto piece=image.runtime_piece(target);
    if (!piece || piece->handler_flags || image.vectorcall_entry(target)) return;
    // This refinement is part of the per-target summary. Neither
    // sibling callers nor cache history share its work allowance.
    unsigned work=4*win64_read_limit+win64_relay_limit;
    auto reads=cached_stack_reads(image,target,work);
    if (!first) {
        // A qualified void list does not excuse physical uses of the
        // surviving upper arguments. Only veto an empty projection,
        // without inferring a width, count or replacement signature.
        if (!reads.links || !reads.through || reads.gpr[0] || reads.demanded[0]) return;
        win64_forwarded_reads(image,reads,work,true);
        if (reads.conflict || !unconsumed(reads,254,false)) in.ambiguous_empty=true;
        return;
    }
    if (!(pending&reads.through) || !reads.links || !reads.complete || !reads.normal ||
        reads.conflict || reads.indexed || reads.escaped || reads.self_call || reads.returned_storage ||
        std::ranges::any_of(reads.bytes,[](Byte v){return v!=0;})) return;
    win64_integer_consumers(image,reads,pending,work);
    if (!(reads.downstream&pending)) return;
    // Withdraw the short trial even for a sparse or mixed bank.
    // A known third argument does not imply a second. Preserve only
    // actual low-byte uses and leave every hole unfilled.
    in.caller_trial=false;
    for (auto i=first;i<4;++i) {
        const auto bit=1u<<i;
        if (!(pending&reads.downstream&bit) || reads.xmm[i] || reads.consumed[i]) continue;
        const auto used=unsigned(reads.demanded[i]);
        if (used!=1 && used!=3 && used!=15 && used!=255) continue;
        in.bits[i]=8u*std::bit_width(used);
        in.count=i+1;
        in.unresolved&=~bit;
    }
    // An unknown higher position or scalar return can forbid a
    // signature while the observed register still matters. Expose
    // an unchanged incoming full GPR only after caller verification.
    for (auto i=first;i<in.count;++i)
        if (in.bits[i]==64) in.entry_reads|=1u<<i;
    const auto filled=(1u<<in.count)-1;
    if (in.count==first || (in.unresolved&filled) ||
        !std::all_of(in.bits.begin(),in.bits.begin()+in.count,[](unsigned n){return n!=0;})) return;
    // Demand separate proof of absence for every competing XMM
    // position and residual GPR. A cycle, return alias or unexamined
    // branch can never establish the shorter count.
    if (!win64_unused_bank(image,0,reads,static_cast<Byte>(255u&~filled),work)) return;
    in.resolved=in.corroborate=true;
    in.entry_reads=in.unresolved=0;
}

bool win64_empty_chain(const Image &image,U32 owner,const WinEntryReads &out,bool integer,unsigned &work,
                       const FunctionCode *code,U32 next) {
    if ((out.through&3) || !out.independent_return || out.modified || out.escaped ||
        out.prior_contents || std::ranges::any_of(out.bytes,[](Byte b){return b!=0;})) return false;
    if (out.through || !out.links)
        return unused_bank(image,owner,out,255,integer,work,Scope::Entry,code,next);
    // The short positive-witness pass may have cleared every through
    // bit. Recheck the original routes before claiming absence even
    // when the first child looked dead at its own entry.
    auto entry=out;
    for (const auto &edge:out.links->edges) {
        if (!work) return false;
        --work;
        entry.through|=edge.possible;
    }
    return unused_bank(image,owner,entry,255,integer,work,Scope::Entry,code,next);
}

// Site-local only. The caller has supplied no post-call argument
// setters, and no residual inputs across an ABI boundary. Check
// that those positions were never incoming values here either. Keep
// all physical reads separate, even ones hidden behind a permutation.
bool win64_empty_at_owner(const Image &image,U32 owner,const WinEntryReads &out,bool integer,unsigned &work) {
    if (!out.through || (out.through&3) || !out.links || out.untraced || !out.scalar_result ||
        !out.complete || !out.normal || out.escaped || out.conflict || out.indexed ||
        out.returned_storage || out.self_call || !out.independent_return ||
        owner==out.links->owner || work<=win64_read_limit) return false;
    const auto frame=image.runtime_piece(owner);
    if (!frame || frame->handler_flags || image.vectorcall_entry(owner)) return false;
    --work;
    const auto caller=cached_stack_reads(image,owner,work);
    if (!unread(caller,out.through,Scope::Site) || (caller.through&out.through) ||
        returned_vector(image,caller,out.through,false,0,work)) return false;
    integer=integer && integer_path(out) && !caller.touches_xmm0 && !caller.return_lanes;
    if (out.return_lanes && !integer) return false;
    return unused_bank(image,owner,out,out.through,integer,work,Scope::Site);
}

WinEntryReads win64_path_reads(const Image &image,U32 target,unsigned &work,const WinPathInputs &inputs) {
    if (!work || !inputs.mask) return {};
    auto steps=std::min(work,384u);
    const auto allowance=steps;
    WinCallPath path(inputs);
    PrivateCopies copies;
    const auto result=inspect_reads(image,target,steps,nullptr,&path,&copies);
    work-=allowance-steps;
    if (result.indexed || !result.complete || !result.normal || result.escaped || result.conflict) return {};
    return result;
}
} // namespace dfa::native
