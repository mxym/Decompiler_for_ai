#include "native_abi_body.hpp"
#include "native_abi_inputs.hpp"
#include "native_abi_arm.hpp"
#include "native_abi_returns.hpp"
#include "native_abi_scalar.hpp"
#include "native_stack_calls.hpp"
#include "native_call_predecessors.hpp"
#include "native_local.hpp"
#include "native_liveness.hpp"
#include "native_micro_ir.hpp"
#include "native_memory_ssa.hpp"
#include "native_pe_runtime.hpp"
#include "native_xmm.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
#include "native_register_calls.hpp"
#include "native_winapi.hpp"
#include <algorithm>
#include <bit>
#include <climits>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <iterator>
#include <vector>

namespace dfa::native {
Win64Setup::Store Win64Setup::store(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (!ins.operand_count_visible || ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY) return Store::Unknown;
    if (fixed_memory_assignment(ins,ops)) return Store::Fixed;
    if (ops[0].actions!=ZYDIS_OPERAND_ACTION_WRITE) return Store::Unknown;
    if (stack_setcc(ins,ops[0])) return Store::Flag;
    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) return Store::Move;
    return xmm_store_copy(ins,ops) ? Store::Vector : Store::Unknown;
}

namespace {
using U32=std::uint32_t;
using U64=std::uint64_t;
using Byte=std::uint8_t;
using Reg=ZydisRegister;
using Operand=ZydisDecodedOperand;
using Ins=ZydisDecodedInstruction;
using Known=FunctionCode::KnownCall;
using Value=Known::PreparedValue;

constexpr auto &bank=AbiDescriptor::win;
constexpr unsigned slots=WinStackWidths{}.size();
constexpr unsigned first=win64_abi.caller_stack();
constexpr unsigned limit=first+8*(slots+1); // Keep a possible extra argument as well.
constexpr int outside=INT_MIN,unknown=INT_MIN+1;
constexpr int ceiling=INT_MAX/4;

U64 frame_operand(Reg reg) {
    if (const auto id=gpr_number(reg);id>=0) return 1u<<id;
    const auto lane=xmm_id(reg);
    return lane>=0 ? U64{1}<<(16+lane) : 0;
}

// Frame addresses spill beyond the outgoing area too. Use one
// word of state, sharing its top veto bit for all higher offsets.
U64 frame_words(int at,unsigned bits) {
    constexpr unsigned bytes=63*8;
    constexpr U64 other=U64{1}<<63;
    if (at==outside || at==unknown) return 0;
    if (at<0 || at>=int(bytes)) return other;
    if (!bits) return ~U64{};
    const auto end=unsigned(at)+(bits+7)/8;
    const auto high=(std::min(end,bytes)+7)/8;
    return ((~U64{}<<(at/8))&((U64{1}<<high)-1))|(end>bytes ? other : 0);
}

int offset(int base,std::int64_t delta) {
    if (base==outside || base==unknown) return base;
    if (delta < -ceiling || delta > ceiling || base+delta < -ceiling || base+delta > ceiling) return unknown;
    return base+static_cast<int>(delta);
}

bool high_byte(Reg reg) {return reg>=ZYDIS_REGISTER_AH && reg<=ZYDIS_REGISTER_BH;}

U64 truncate(U64 value,unsigned bits) {
    return bits>=64 ? value : value&((U64{1}<<bits)-1);
}

// Facts which must hold on every path are intersected. A possibly
// competing assignment in the other bank is a union instead.
struct Integer {
    Byte bits=0;                 // available low bits, including zero extension
    Byte fresh=0;                // independently defined at this site
    Byte written=0;              // operand width before zero extension
    Byte entry=0;                // original Win64 ordinal + 1, zero if changed
    Byte adjusted=0;             // original ordinal plus a single pointer bias
    Byte copied=0;               // full MOV from an unmodified incoming ordinal
    Byte extracted=0;            // width of a bounded field of an incoming value
    bool integer_live=false;
    bool operator==(const Integer &) const = default;
    bool prepared() const {return fresh==64 && written>=32;}
    void merge(const Integer &other) {
        bits=std::min(bits,other.bits);
        fresh=std::min(fresh,other.fresh);
        written=std::min(written,other.written);
        if (entry!=other.entry) entry=0;
        if (adjusted!=other.adjusted) adjusted=0;
        if (copied!=other.copied) copied=0;
        if (extracted!=other.extracted) extracted=0;
        integer_live|=other.integer_live;
    }
};

struct Register : Integer {
    // Keep the disjunction across a loop join. A repeated load
    // proves a physical pointer only after an actual dereference;
    // its value need not equal the incoming pointer on other arms.
    enum : Byte { Incoming=1, Reload=2, Address=4 };
    Byte carrier=0;
    bool partial_live=false;
    U32 load=0;
    Byte xmm=0,typed=0;          // 1: float, 2: double
    // Widths compatible with every *pending* vector definition.
    // Unlike xmm, this never proves a setup on every path.
    Byte pending_lanes=0;
    // Each path either kept this incoming scalar or supplied a new
    // definition covering its low lanes. This does not prove freshness.
    Byte xmm_cover=0;
    // A possible scalar definition on just one arm still opposes an
    // integer proof. Unlike typed it is a union over pending writes.
    bool vector_live=false,inherited=false,possible_scalar=false;
    bool operator==(const Register &) const = default;
    void merge(const Register &other) {
        carrier=carrier && other.carrier ? Byte(carrier|other.carrier) : 0;
        partial_live=(integer_live && partial_live) || (other.integer_live && other.partial_live) ||
                     integer_live!=other.integer_live;
        if (!integer_live) load=other.integer_live ? other.load : 0;
        else if (other.integer_live && other.load!=load) load=0;
        Integer::merge(other);
        xmm&=other.xmm;
        typed&=other.typed;
        xmm_cover&=other.xmm_cover;
        if (other.vector_live)
            pending_lanes=vector_live ? pending_lanes&other.pending_lanes : other.pending_lanes;
        possible_scalar=(vector_live && possible_scalar) || (other.vector_live && other.possible_scalar);
        vector_live|=other.vector_live;
        inherited&=other.inherited;
    }
};

// One union for the entire caller, including reads reached through
// branches after a call. Only an otherwise unread trailing position
// needs this test. All offsets use the frame after its allocation.
struct LocalSlots {
    unsigned space=0,mask=0,exposed=0;
    void touch(unsigned room,int at,unsigned bytes=0,bool address=false) {
        if (at==outside || at==unknown || !space) return;
        const auto pos=std::int64_t(at)+space-room;
        if (pos>=limit) return;
        const auto lo=pos<first ? 0u : static_cast<unsigned>(pos-first)/8;
        if (address || !bytes) exposed|=~0u<<lo;
        if (!bytes) { // exposed base of a possibly larger object
            mask|=~0u<<lo;
            return;
        }
        const auto end=pos+bytes;
        if (end<=first) return;
        const auto hi=static_cast<unsigned>(std::min<std::int64_t>(slots,(end-first+7)/8));
        mask|=(~0u<<lo)&((1u<<hi)-1);
    }
    bool available(unsigned room,unsigned i) const {return space==room && !(mask&(1u<<i));}
};

// A copied low value can still corroborate forwarding after a register
// move or a join of different input slots. Only a direct, same-slice
// load preserves the physical ordinal needed for an identity wrapper.
struct StackInput {
    Byte bits=0;
    Byte ordinal:7=0,high:1=0;
    bool operator==(const StackInput &) const = default;
    void merge(const StackInput &other) {
        if (*this!=other) ordinal=high=0;
        bits=std::min(bits,other.bits);
    }
    StackInput copy(unsigned width) const {
        return {static_cast<Byte>(std::min(width,unsigned(bits)))};
    }
    bool matches(unsigned i,Reg reg,unsigned width) const {
        return i>=first/8 && ordinal==i-first/8+1 && high==high_byte(reg) && bits==width;
    }
};

struct Slot {
    U64 value=0;
    U32 writer=0;
    int pointer=unknown;
    Byte bits=0,source=0,literal=0; // literal is the common low width
    Byte entry=0; // original Win64 ordinal saved without conversion
    bool possible:1=false,used:1=false,mixed:1=false,aliased:1=false,forwarded:1=false,scalar:1=false,same_input:1=false;
    // Different instructions can submit the same width on all paths.
    bool staged:1=false;
    // Address used as a frame object since the last setup boundary.
    // This is a historical use, never a surviving pointer or value.
    bool referenced:1=false,fixed_write:1=false;
    bool operator==(const Slot &) const = default;
    bool matches(unsigned width) const {return bits==width && !mixed && !used && !aliased;}
    bool exact(unsigned width) const {return writer && matches(width);}
    bool submitted(unsigned width) const {return staged && matches(width);}

    void clobber(bool low=false) {
        const bool prior=possible,alias=aliased,object=referenced,fixed=fixed_write;
        *this={};
        possible=prior || low;
        aliased=alias || low;
        referenced=object && !low;
        fixed_write=fixed || low;
    }
    void merge(const Slot &other) {
        staged&=other.staged;
        referenced&=other.referenced;
        fixed_write|=other.fixed_write;
        possible|=other.possible;
        aliased|=other.aliased;
        forwarded&=other.forwarded;
        same_input&=other.same_input;
        scalar&=other.scalar;
        used|=other.used;
        mixed|=other.mixed || bits!=other.bits;
        bits=std::min(bits,other.bits);
        // The callee may consume only the low byte of a slot whose
        // upper bytes differ between arms. Do not publish a dword at
        // the focused call site from that narrower proof.
        literal=std::min({literal,other.literal,bits,
            static_cast<Byte>(std::countr_zero(value^other.value))});
        value=truncate(value,literal);
        if (writer!=other.writer) writer=0;
        if (source!=other.source) source=0;
        if (entry!=other.entry) entry=0;
        if (pointer!=other.pointer) pointer=unknown;
    }
};

constexpr U64 frame_arguments=win64_abi.arguments();
struct CallProof {
    DirectLeafCache leaves;
    AbiFrameReturns returns;
    unsigned leaf_work,frame_work,return_work;
    // Return origins charge both decoding and component visits,
    // including the original work on repeated requests.
    explicit CallProof(unsigned ops):leaf_work(ops*16+256),frame_work(ops*32+256),return_work(ops*32+2048) {}
};

// Record the same frame coordinates used by the submission analysis.
// Unreached instructions, unknown writes and changes in stack epoch
// cannot rule out an overlap with an earlier spill.
struct SubmissionWrite {
    int at=unknown;
    unsigned bytes=0;

    MemoryDef definition() const {
        if (at==unknown || !bytes) return MemoryDef::barrier();
        if (at==outside) return {};
        return {at,bytes};
    }
};

// A bit test is only a candidate. Keep the exact, still-live XMM
// identities at a join. The numeric witness and the callee's use are
// checked separately when an otherwise complete submission needs one.
struct TestedScalar {
    U32 branch=0;
    std::uint16_t live=0;
    Byte source=0,precision=0;

    bool operator==(const TestedScalar &) const=default;
    void merge(const TestedScalar &other) {
        if (branch!=other.branch || source!=other.source || precision!=other.precision) *this={};
        else if (!(live&=other.live)) *this={};
    }
    void step(ScalarExponent &classifier,U32 ip,const MicroOp &op) {
        const auto &ins=*op.ins;
        const auto m=ins.mnemonic;
        if (!live && !classifier.active() && !ScalarExponent::extract(m)) return;
        if (micro::opaque(ins) || m==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(m) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
            classifier={};
            *this={};
            return;
        }
        unsigned written=0;
        for (const auto &v:op.operands)
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                if (const auto x=xmm_id(v.reg.value);x>=0 && x<16) written|=1u<<x;
        if (written) {
            classifier={};
            const auto *v=op.operands.data();
            unsigned copied=0;
            if (live && ins.operand_count_visible==2 && xmm_full_copy(ins) &&
                v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==128 &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==128) {
                const auto dst=xmm_id(v[0].reg.value),src=xmm_id(v[1].reg.value);
                if (dst>=0 && dst<16 && src>=0 && src<16 && (live&(1u<<src)) &&
                    written==(1u<<dst) && op.low_vector(dst).replaced==15) copied=written;
            }
            live=static_cast<std::uint16_t>((live&~written)|copied);
            if (!live) *this={};
        }
        const auto checked=classifier.step(op,[](unsigned x,unsigned){return x<16;});
        if (checked.precision)
            *this={ip,static_cast<std::uint16_t>(1u<<checked.position),checked.position,checked.precision};
    }
};

// In this local analysis addresses are relative to the *current* SP.
// Outside means known independent of this private frame. Unknown must
// be allowed to alias it. A static value has a separate validity bit.
struct State {
    // Include the four home slots. An intervening SP adjustment
    // can move a live submission across the home/outgoing boundary.
    std::array<Slot,first/8+slots+1> stack{};
    const Slot &argument(unsigned slot) const {return stack[first/8+slot];}
    bool above=false;
    // Earliest byte an unresolved store might have overwritten.
    // An indexed access within a later local array cannot clobber
    // the preceding contiguous group of arguments.
    int clobber_from=outside;
    bool unplaced(unsigned count) const {
        return clobber_from!=outside && clobber_from<=static_cast<int>(first+8*count);
    }
    std::array<Register,4> regs{};
    // An exchange can move an ordinal into a temporary and back.
    // The integer and XMM banks have independent destinations.
    std::array<Integer,16> temporaries{};
    Integer &integer(unsigned id) {
        const auto i=win64_abi.ordinal(id);
        return i<0 ? temporaries[id] : static_cast<Integer &>(regs[i]);
    }
    Byte original() const {
        Byte result=0;
        for (unsigned i=0;i<4;++i) if (regs[i].entry==i+1) result|=static_cast<Byte>(1u<<i);
        return result;
    }
    std::array<int,16> address{};
    std::array<U64,16> constant{},scalar{};
    std::array<Byte,16> scalar_bits{};
    // A known precision is independent of a known value. Scalar
    // producers in nonvolatile XMMs often reach an argument register
    // through a full-width MOVAPS. Keep only path-common precision.
    std::array<Byte,16> scalar_types{};
    TestedScalar tested_scalar;
    unsigned constants=0,room=0,skew=8,sources=0;
    // Additional veto at an unresolved store. Keep positive frame
    // derivations even when different addresses meet or the frame
    // escapes. No mask here establishes non-aliasing or preserves
    // a stack value, including across a call.
    U64 frame_sources=1u<<4,frame_spills=0;
    int frame_base=outside,frame_limit=outside;
    // Keep the entry coordinate separate from the outgoing capacity.
    // Spills and nonvolatile saves reduce capacity without moving SP.
    int entry_sp=0;
    std::array<StackInput,32> incoming{};
    U32 zero_extended=0;
    // Peer projection only. Every path has passed this exact call
    // with an unchanged stack coordinate and no intervening call.
    U32 previous=0;
    Byte guard=0,duplicates=0,assigned=0,accessed=0;
    // Positions that could have been written since the last verified
    // external call with no return in either argument bank. Unknown
    // calls cannot establish this boundary.
    Byte residual=255;
    Byte recent=0,common=0,continuous=0;
    struct Condition {
        ZyanU32 flags=0;
        Reg copy=ZYDIS_REGISTER_NONE;
        Byte slot=0,compared=0;
        bool operator==(const Condition &) const = default;
    } condition;
    Byte tested=0,predicates=0,compared=0,dereferenced=0;
    bool unset_arm=true;
    WinPreservedInputs prior;
    void prepare(Byte bit,bool definite=true) {
        if (bit&15) regs[std::countr_zero(bit)].load=0;
        unset_arm=false;
        dereferenced&=static_cast<Byte>(~bit);
        assigned|=bit;
        residual|=bit;
        tested&=static_cast<Byte>(~bit);
        compared&=static_cast<Byte>(~bit);
        predicates&=static_cast<Byte>(~bit);
        recent|=bit;
        common=static_cast<Byte>(definite ? common|bit : common&~bit);
        continuous=static_cast<Byte>(definite ? continuous|bit : continuous&~bit);
    }
    bool reset=false,saved_input=false,saved_memory=false,unbounded_store=false,rbp_defined=false;
    bool frame_unknown=false,unknown_submission=false;
    // Eligibility for a consumed zero-input result after an opaque
    // update. Carry only negative evidence between calls.
    bool clear_call=false,relayed_address=false;
    bool non_home_save=false;
    bool escaped=false,closed=true,direction_unknown=false;
    bool operator==(const State &) const = default;

    State() {
        address.fill(outside);
        address[4]=0;
        Byte ordinal=0;
        for (auto &arg:regs) {
            arg.bits=64;
            arg.inherited=true;
            arg.xmm_cover=3;
            arg.entry=++ordinal;
            arg.carrier=Register::Incoming;
        }
    }
    AbiChange merge(const State &other) {
        auto before=*this;
        room=std::min(room,other.room);
        frame_sources|=other.frame_sources;
        frame_spills|=other.frame_spills;
        clear_call&=other.clear_call;
        relayed_address|=other.relayed_address;
        if (entry_sp!=other.entry_sp) entry_sp=unknown;
        for (unsigned i=0;i<incoming.size();++i) incoming[i].merge(other.incoming[i]);
        if (previous!=other.previous) previous=0;
        guard&=other.guard;
        if (condition!=other.condition) condition={};
        // This mask qualifies a *pending* definition. A predecessor
        // without one imposes no condition. On every predecessor with
        // a definition the same register must actually have been used.
        Byte left=0,right=0;
        for (unsigned i=0;i<4;++i) {
            if (regs[i].integer_live) left|=static_cast<Byte>(1u<<i);
            if (other.regs[i].integer_live) right|=static_cast<Byte>(1u<<i);
        }
        const auto on_live_arms=[&](Byte a,Byte b) {
            return static_cast<Byte>((left|right)&(a|~left)&(b|~right));
        };
        tested=on_live_arms(tested,other.tested);
        dereferenced=on_live_arms(dereferenced,other.dereferenced);
        unset_arm|=other.unset_arm;
        predicates&=other.predicates;
        compared&=other.compared;
        assigned|=other.assigned;
        accessed&=other.accessed;
        residual|=other.residual;
        prior.merge(other.prior);
        tested_scalar.merge(other.tested_scalar);
        recent|=other.recent;
        common&=other.common;
        continuous&=other.continuous;
        reset&=other.reset;
        saved_input|=other.saved_input;
        saved_memory|=other.saved_memory;
        non_home_save|=other.non_home_save;
        unbounded_store|=other.unbounded_store;
        frame_unknown|=other.frame_unknown;
        unknown_submission|=other.unknown_submission;
        rbp_defined&=other.rbp_defined;
        duplicates|=other.duplicates;
        if (frame_base!=other.frame_base) frame_base=unknown;
        if (frame_limit!=other.frame_limit) frame_limit=unknown;
        closed&=other.closed && skew==other.skew;
        escaped|=other.escaped;
        direction_unknown|=other.direction_unknown;
        above|=other.above;
        zero_extended&=other.zero_extended;
        if (other.clobber_from!=outside)
            clobber_from=clobber_from==outside ? other.clobber_from : std::min(clobber_from,other.clobber_from);
        for (unsigned i=0;i<regs.size();++i) regs[i].merge(other.regs[i]);
        // The outgoing area is commonly untouched throughout a
        // loop. Equal representations need no per-slot meet. A
        // difference, including any padding, uses the normal merge.
        if (std::memcmp(stack.data(),other.stack.data(),sizeof(stack))!=0)
            for (unsigned i=0;i<stack.size();++i) stack[i].merge(other.stack[i]);
        for (unsigned i=0;i<address.size();++i) {
            temporaries[i].merge(other.temporaries[i]);
            if (address[i]!=other.address[i]) address[i]=unknown;
            const auto bits=std::min(scalar_bits[i],other.scalar_bits[i]);
            scalar_bits[i]=truncate(scalar[i],bits)==truncate(other.scalar[i],bits) ? bits : 0;
            scalar[i]=truncate(scalar[i],scalar_bits[i]);
            scalar_types[i]&=other.scalar_types[i];
        }
        sources|=other.sources;
        constants&=other.constants;
        for (auto bits=constants;bits;bits&=bits-1) {
            const auto mask=bits&(0u-bits);
            const auto i=std::countr_zero(mask);
            if (constant[i]!=other.constant[i]) constants&=~mask;
        }
        if (before.frame_sources==frame_sources && before.frame_spills==frame_spills &&
            before.clear_call==clear_call && before.relayed_address==relayed_address) return before!=*this;
        before.clear_call=clear_call;
        before.relayed_address=relayed_address;
        before.frame_sources=frame_sources;
        before.frame_spills=frame_spills;
        return {true,before==*this};
    }

    void overwrite(unsigned id) {
        if (id>=32) return;
        if (id<16) {
            if (const auto i=win64_abi.ordinal(id);i>=0) {
                regs[i].carrier=0;
                regs[i].partial_live=false;
            }
        }
        incoming[id]={};
        if (!(sources&(1u<<id))) return;
        for (auto &cell:stack) if (cell.source==id+1) cell.source=0;
        sources&=~(1u<<id);
    }
    // Comparisons leave their inputs intact. A branch spends those
    // inputs only while both the flags and operands remain available.
    // An arithmetic predicate or CMOV is weaker evidence, restricted
    // to a separate closed getter proof. Keep its actual value live.
    bool observe_flags(const Ins &ins,const Operand *v) {
        const auto before=condition;
        condition={};
        const auto n=ins.operand_count_visible;
        const auto m=ins.mnemonic;
        const MicroOp op{&ins,{v,n},{}};
        const auto flags=op.flags();
        const auto produced=flags.replaced&~(flags.zero|flags.one|flags.undefined);
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (!flags.read) return false;
            if (!(flags.read&~before.flags)) {
                tested|=before.slot;
                if ((m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ) && ins.raw.imm[0].value.s)
                    compared|=before.compared;
            }
            for (unsigned i=0;i<4;++i) {
                if (duplicates&(1u<<i)) continue;
                if (guard&(1u<<i)) {
                    regs[i].integer_live=false;
                    regs[i].load=0;
                }
                if (guard&(16u<<i)) {
                    regs[i].vector_live=false;
                    regs[i].pending_lanes=0;
                }
            }
            continuous&=static_cast<Byte>(~guard);
            guard=0;
            return false;
        }
        if (flags.read && (ins.meta.category==ZYDIS_CATEGORY_CMOV ||
                           ins.meta.category==ZYDIS_CATEGORY_SETCC))
            tested|=static_cast<Byte>(guard&15);
        if (flags.written) guard=0;
        if (!n) return false;
        switch (m) {
        case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
        case ZYDIS_MNEMONIC_COMISS: case ZYDIS_MNEMONIC_COMISD:
        case ZYDIS_MNEMONIC_UCOMISS: case ZYDIS_MNEMONIC_UCOMISD:
        case ZYDIS_MNEMONIC_VCOMISS: case ZYDIS_MNEMONIC_VCOMISD:
        case ZYDIS_MNEMONIC_VUCOMISS: case ZYDIS_MNEMONIC_VUCOMISD:
            for (unsigned j=0;j<n;++j) {
                if (v[j].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto g=win64_abi.ordinal(gpr_number(v[j].reg.value)),x=xmm_id(v[j].reg.value);
                if (g>=0) {
                    guard|=static_cast<Byte>(1u<<g);
                    if (m==ZYDIS_MNEMONIC_CMP && n==2 && v[j].size==32 &&
                        v[1-j].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1-j].size==32 &&
                        ins.address_width==64 && !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
                        condition={produced,ZYDIS_REGISTER_NONE,0,static_cast<Byte>(1u<<g)};
                }
                if (x>=0 && x<4) guard|=static_cast<Byte>(16u<<x);
            }
            // Some guarded paths copy a result before testing the original.
            if (before.copy!=ZYDIS_REGISTER_NONE && n==2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[0].reg.value==before.copy &&
                ((m==ZYDIS_MNEMONIC_TEST && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                  v[1].reg.value==before.copy) ||
                 (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)))
                condition={produced,ZYDIS_REGISTER_NONE,before.slot};
            return true;
        default: break;
        }
        if (n==1 && v[0].size>=32 && (m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL))
            condition={ZYDIS_CPUFLAG_OF|ZYDIS_CPUFLAG_CF,ZYDIS_REGISTER_NONE,2};
        if (n!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto arg=win64_abi.ordinal(gpr_number(v[0].reg.value));
        if (arg<0) return false;
        const auto slot=static_cast<Byte>(1u<<arg);
        if (v[0].size<32) {
            // SETcc can start a byte-sized condition, but a late
            // partial overwrite of a real setter cannot erase it.
            if (v[0].size==8 && (predicates&slot) && !high_byte(v[0].reg.value) &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND))
                condition={produced,ZYDIS_REGISTER_NONE,slot};
        } else if (v[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (m==ZYDIS_MNEMONIC_MOV && gpr_number(v[1].reg.value)==0)
                condition={0,v[1].reg.value,slot};
            else if (v[0].reg.value!=v[1].reg.value &&
                     (m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_ADD ||
                      m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR))
                condition={produced,ZYDIS_REGISTER_NONE,slot};
        } else if (m==ZYDIS_MNEMONIC_AND && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                   std::has_single_bit(truncate(v[1].imm.value.u,v[0].size)) &&
                   !regs[arg].integer_live && regs[arg].fresh==64 && !(constants&(1u<<bank[arg]))) {
            // An already consumed index can double as the loop parity
            // predicate. Require a full definition and an immediate ZF
            // branch. Other flags may just be constants set by AND.
            const auto access=op.gpr(bank[arg]);
            if (access.read && access.replaced==~U64{})
                condition={produced&ZyanU32{ZYDIS_CPUFLAG_ZF},ZYDIS_REGISTER_NONE,slot};
        }
        return false;
    }
    void forget_stack(int lower=unknown,bool unbased=false,bool indirect=false) {
        // A possible clobber is not evidence of an additional
        // argument. Drop values and aliases to their sources, but
        // keep any real competing assignments on the path.
        clobber_from=clobber_from==outside ? lower : std::min(clobber_from,lower);
        if (!unbased) frame_unknown=true;
        if (!indirect) unknown_submission=true;
        // Clobbering the slot below must not hide a high-only write
        // or a previous escape of the frame address in this setup.
        if (relayed_address || argument(0).mixed) clear_call=false;
        if (entry_sp>=0 && lower<entry_sp+40+int(slots*8)) entry_sp=unknown;
        if (lower<=0) sources=0;
        for (auto i=static_cast<unsigned>(std::max(0,lower))/8;i<stack.size();++i) stack[i].clobber();
    }
    void dynamic_base() {
        previous=0;
        if (frame_spills) frame_spills=~U64{};
        // RAX is a verified multiple of 16, but its magnitude is
        // unknown. Old addresses still point above the new base.
        // They must never denote a known byte in a new submission.
        stack={};
        room=0;
        for (auto &r:regs) r.load=0;
        condition={};
        guard=recent=common=continuous=tested=predicates=compared=0;
        above=true;
        sources=0;
        clobber_from=outside;
        entry_sp=frame_base=frame_limit=unknown;
        for (auto &a:address) if (a!=outside) a=unknown;
        address[4]=0;
    }
    void clobber(const Image &image,U32 ip,const Ins &ins,const Operand *ops,bool named,bool no_return,CallProof &proof) {
        const bool direct=closed && !skew && room>=first && ins.length==5 &&
            ins.raw.imm[0].is_relative && !named && !no_return;
        WinPreservedInputs candidates;
        clear_call=direct && !duplicates;
        if (direct) for (unsigned i=0;i<4;++i) {
            const auto bit=static_cast<Byte>(1u<<i);
            const auto &r=regs[i];
            // Only full, path-common definitions can be audited for
            // preservation. A pending setter on one arm still competes.
            if ((r.integer_live && !(continuous&bit)) ||
                (r.vector_live && !(continuous&(bit<<4)))) clear_call=false;
            if (duplicates&bit) continue;
            if (!r.vector_live && ((r.fresh==64 && r.written>=32) ||
                prior.covers(bit,64,false,assigned,duplicates))) candidates.gpr|=bit;
            if (r.integer_live) continue;
            if ((r.typed&1) || prior.covers(bit,32,true,assigned,duplicates)) candidates.f32|=bit;
            if ((r.typed&2) || prior.covers(bit,64,true,assigned,duplicates)) candidates.f64|=bit;
        }
        // A stale integer from before a guard can share an ordinal
        // with a full bank of four freshly typed scalar definitions.
        // Keep its opposite lane separately, solely for an exact SSE
        // declaration at a later use. A MOVD/Q duplicate, conditional
        // setup, stack alternative or newer integer setter forbids it.
        const auto missing=15u&~(candidates.f32|candidates.f64);
        if (direct && std::has_single_bit(missing) && !duplicates && !(recent&15) &&
            !frame_unknown && !unbounded_store && !argument(0).possible &&
            std::ranges::all_of(regs,[](const Register &r) { return r.typed==1 || r.typed==2; })) {
            const auto &r=regs[std::countr_zero(missing)];
            if (r.integer_live) {
                candidates.competing=static_cast<Byte>(missing);
                if (r.typed==1) candidates.f32|=candidates.competing;
                else candidates.f64|=candidates.competing;
            }
        }
        // Check at the transfer itself. The stack, register, recursive
        // and peer views all project from this same meet, irrespective
        // of which site is requested first.
        prior={};
        unsigned pending=0,kept=0;
        if (direct) for (unsigned i=6;i<scalar_types.size();++i)
            if (scalar_types[i] || scalar_bits[i]) pending|=1u<<i;
        const bool volatile_inputs=candidates.gpr || candidates.f32 || candidates.f64;
        if (volatile_inputs || pending) {
            kept=proof.leaves.lookup(image,ip,ins,volatile_inputs ? proof.leaf_work : proof.frame_work);
            // A stale or partial setter can also survive a helper. It
            // competes even if it cannot establish a preserved value.
            if (assigned&(kept>>12)&0xf0) clear_call=false;
            for (unsigned i=0;i<4;++i) if (kept&(1u<<bank[i])) {
                if (assigned&(1u<<i)) clear_call=false;
                prior.gpr|=static_cast<Byte>(candidates.gpr&(1u<<i));
            }
            prior.f32=static_cast<Byte>(candidates.f32&(kept>>16));
            prior.f64=static_cast<Byte>(candidates.f64&(kept>>16));
            prior.competing=static_cast<Byte>(candidates.competing&(prior.f32|prior.f64));
        }
        constexpr unsigned volatile_regs=win64_abi.volatile_gpr;
        if (direct && (frame_sources&(volatile_regs|frame_arguments))) {
            U64 killed=0;
            const auto initial=proof.returns.result(image,ip,ins,frame_sources,proof.return_work,killed,proof.leaves);
            frame_sources&=~killed;
            if (initial.value_or((frame_sources&(frame_arguments|1u))!=0)) frame_sources|=1;
            else frame_sources&=~U64{1};
        }
        residual=closed && !skew && room>=first && !no_return ?
            win64_residual_inputs(image,ip,ins,ops,residual) : 255;
        clear_call&=!prior.gpr && !prior.f32 && !prior.f64 &&
            (!assigned || (volatile_inputs && proof.leaf_work));
        relayed_address=false;
        // A subsequent call owns its home area and may use every
        // outgoing slot. No stack or literal facts pass through it.
        stack={};
        entry_sp=unknown;
        condition={};
        guard=duplicates=assigned=recent=common=continuous=tested=predicates=compared=accessed=0;
        reset=unset_arm=true;
        dereferenced=0;
        saved_input=saved_memory=non_home_save=unbounded_store=frame_unknown=unknown_submission=false;
        incoming={};
        temporaries={};
        above=false;
        clobber_from=outside;
        sources=0;
        regs={};
        constants&=~volatile_regs;
        zero_extended&=~volatile_regs;
        // The callee may have consumed or changed every volatile input.
        // For later copies from XMM6..15, a verified save and restore
        // can establish the low scalar even when the callee used it.
        unsigned saved=pending&(kept>>16);
        if (pending!=saved && ins.raw.imm[0].value.s) {
            const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
            if (target>0 && target<image.pe.image_size) {
                const auto budget=std::min(proof.frame_work,win64_read_limit);
                auto left=budget;
                saved|=win64_restored_scalars(image,static_cast<U32>(target),left);
                proof.frame_work-=budget-left;
            }
        }
        for (unsigned i=0;i<scalar_types.size();++i)
            if (!(saved&(1u<<i))) scalar_types[i]=scalar_bits[i]=0;
        for (auto mask=volatile_regs;mask;mask&=mask-1)
            address[std::countr_zero(mask)]=escaped ? unknown : outside;
    }
    void uncertain() {
        previous=0;
        frame_spills=frame_sources=~U64{};
        constants=room=zero_extended=0;
        scalar_bits={};
        scalar_types={};
        tested_scalar={};
        address.fill(unknown);
        address[4]=0;
        condition={};
        guard=duplicates=recent=common=continuous=tested=predicates=compared=0;
        assigned=residual=255;
        accessed=dereferenced=0;
        prior={};
        reset=unset_arm=false;
        incoming={};
        temporaries={};
        regs={};
        escaped=direction_unknown=true;
        rbp_defined=false;
        closed=false;
        forget_stack();
    }
    void adjust(int delta) {
        if (delta) previous=0;
        if (delta && frame_spills) frame_spills=~U64{};
        if (delta < -ceiling || delta > ceiling || delta%8) return uncertain();
        if (delta>0 && static_cast<unsigned>(delta)>room) closed=false;
        // Stale memory that moves out of the live range cannot be
        // resurrected on a later inverse adjustment.
        if (delta) {
            skew=(skew+static_cast<unsigned>(delta))&15u;
            const auto n=static_cast<unsigned>(std::abs(delta)/8);
            const auto count=std::min<std::size_t>(n,stack.size());
            if (delta<0) {
                for (auto i=stack.size()-count;i<stack.size();++i) above|=stack[i].possible;
                std::move_backward(stack.begin(),stack.end()-count,stack.end());
                std::fill_n(stack.begin(),count,Slot{});
            } else {
                std::move(stack.begin()+count,stack.end(),stack.begin());
                Slot entering;
                entering.possible=above;
                std::fill_n(stack.end()-count,count,entering);
            }
            clobber_from=offset(clobber_from,-delta);
            entry_sp=offset(entry_sp,-delta);
            frame_base=offset(frame_base,-delta);
            frame_limit=offset(frame_limit,-delta);
            for (auto &s:stack) {
                s.pointer=offset(s.pointer,-delta);
                s.staged=s.referenced=false;
                s.fixed_write|=s.possible;
            }
            for (auto &a:address) a=offset(a,-delta);
            address[4]=0;
            room=static_cast<unsigned>(std::clamp(std::int64_t(room)-delta,std::int64_t{0},std::int64_t{ceiling}));
        }
    }
    int memory(const Ins &ins,const Operand &v) const {
        const auto &m=v.mem;
        if (ins.address_width!=64 || m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS)
            return unknown;
        if (m.base==ZYDIS_REGISTER_RIP) return outside;
        const auto base=gpr_number(m.base);
        auto at=base<0 ? unknown : address[base];
        if (m.index!=ZYDIS_REGISTER_NONE) {
            const auto i=gpr_number(m.index);
            if (i<0) return unknown;
            if (m.base==ZYDIS_REGISTER_NONE &&
                (m.scale==1 || (ins.mnemonic==ZYDIS_MNEMONIC_LEA && address[i]==outside)))
                at=address[i];
            else if ((constants&(1u<<i)) && constant[i]<=unsigned(ceiling)/8 && m.scale<=8)
                at=offset(at,static_cast<int>(constant[i])*m.scale);
            else if (at!=outside || address[i]!=outside) return unknown;
        }
        return offset(at,m.disp.value);
    }
    // A spill can carry the low half of a frame pointer through
    // integer arithmetic. This cannot prove an exact address, even
    // if a later load of the same slot sign-extends those bits.
    bool partial_alias(int at,unsigned bytes) const {
        if (at<0 || at>=int(limit)) return false;
        const unsigned end=std::min<unsigned>(limit,static_cast<unsigned>(at)+bytes);
        for (unsigned i=static_cast<unsigned>(at)/8;8*i<end;++i) {
            const auto &s=stack[i];
            if (s.bits>=32 && s.pointer!=outside && !s.literal && 8*int(i)+int(s.bits/8)>at)
                return true;
        }
        return false;
    }
    // A 32-bit index has a known non-negative minimum even at
    // the head of a loop. Derive a lower bound, never the address
    // of a particular argument, from that fact.
    int lowest_address(const Ins &ins,const Operand &v) const {
        const auto &m=v.mem;
        if (ins.address_width!=64 || m.segment==ZYDIS_REGISTER_FS || m.segment==ZYDIS_REGISTER_GS ||
            !v.size || v.size%8 || !m.scale || m.scale>8 || ins.mnemonic==ZYDIS_MNEMONIC_BTS ||
            ins.mnemonic==ZYDIS_MNEMONIC_BTR || ins.mnemonic==ZYDIS_MNEMONIC_BTC) return unknown;
        const auto i=gpr_number(m.index),b=gpr_number(m.base);
        if (b<0 || address[b]==outside || i<0 || !(zero_extended&(1u<<i))) return unknown;
        return offset(address[b],m.disp.value);
    }
    // Widening a memory write or creating an alias is separate from
    // actually writing an argument. Never infer a store from an LEA.
    void stack_access(U32 ip,const Ins &ins,const Operand *ops,bool named,unsigned operand,const Operand &v,int at);
    struct Pushed {
        U64 value=0;
        unsigned remaining=0;
    };
    bool repeat_transfer(const Ins &);
    void step(const Image &image,const FlowInstruction &flow,const FunctionOp *row,const MicroOp &physical,
              Pushed &top,LocalSlots &locals,CallProof &proof,SubmissionWrite *write=nullptr);
    void define_xmm(const Image &,U32 ip,const Ins &ins,const Operand *ops,int id,bool direct);
    void exchange(int a,int b,unsigned width);
    void define_gpr(const Ins &ins,const Operand *ops,Byte width,bool conditional,int id,bool direct,
                    int pointer,std::optional<U64> literal,bool full_result=false);
};

void State::stack_access(U32 ip,const Ins &ins,const Operand *ops,bool named,unsigned operand,const Operand &v,int at) {
    const bool write=(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
    const bool read=(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)!=0;
    // A real dereference before the call can verify an incoming
    // pointer in its original position. Neither LEA nor a copied
    // argument counts. The must-read bit meets across all paths.
    if (v.actions==ZYDIS_OPERAND_ACTION_READ && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
        (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_MOVSX ||
         ins.mnemonic==ZYDIS_MNEMONIC_MOVZX || ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD ||
         ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST) &&
        ins.address_width==64 && v.mem.index==ZYDIS_REGISTER_NONE &&
        !named && !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
        const auto arg=win64_abi.ordinal(gpr_number(v.mem.base));
        if (arg>=0 && regs[arg].entry==arg+1 && !(assigned&(1u<<arg)))
            accessed|=static_cast<Byte>(1u<<arg);
    }
    const bool frame_store=write && v.mem.base==ZYDIS_REGISTER_RBP && frame_base!=outside;
    // Without an established base an RBP store cannot prove an
    // empty outgoing area. Nor can an access straddling the end of
    // the allocation. Keep the distinction from a positive setter.
    if (write && ((v.mem.base==ZYDIS_REGISTER_RBP && !rbp_defined && frame_base==outside && at==outside) ||
                  (frame_limit>=0 && at>=0 && at<frame_limit && at+int(v.size/8)>frame_limit)))
        unbounded_store=true;
    if (frame_store && (frame_base==unknown || frame_limit==unknown ||
        address[5]!=frame_base || (at<frame_limit && at+int(v.size/8)>frame_limit))) {
        // A reused base or a write crossing into the saved frame
        // cannot prove that an earlier outgoing assignment survived.
        forget_stack();
        return;
    }
    if (at==outside) return;
    if (at==unknown || !v.size || v.size%8 || ins.mnemonic==ZYDIS_MNEMONIC_BTS ||
        ins.mnemonic==ZYDIS_MNEMONIC_BTR || ins.mnemonic==ZYDIS_MNEMONIC_BTC) {
        if (write) {
            // A possible alias through an unknown scalar pointer
            // still invalidates every affected slot and literal.
            // Keep this separate from an unplaced SP-relative or
            // indexed store, which can itself be an argument setter.
            const auto base=gpr_number(v.mem.base);
            const bool indirect=base>=0 && !(frame_sources&(1u<<base));
            const bool unbased=at==unknown && escaped && indirect && base!=4 && base!=5 &&
                address[base]==unknown && v.mem.index==ZYDIS_REGISTER_NONE &&
                v.mem.segment!=ZYDIS_REGISTER_FS && v.mem.segment!=ZYDIS_REGISTER_GS &&
                !operand && ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.address_width==64 &&
                v.actions==ZYDIS_OPERAND_ACTION_WRITE && (v.size==32 || v.size==64);
            // A scalar update through an opaque pointer destroys
            // exactly the same stack facts. Separately remember if
            // a *frame* assignment might have gone unplaced. This
            // distinction can support an independently witnessed
            // recursive register bank, never a stack value.
            const bool scalar=at==unknown && indirect && base!=4 &&
                (base!=5 || (rbp_defined && frame_base==outside)) &&
                address[base]==unknown && v.mem.index==ZYDIS_REGISTER_NONE &&
                !operand && (v.size==8 || v.size==16 || v.size==32 || v.size==64) && ins.address_width==64 &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
                (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_ADD ||
                 ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_AND ||
                 ins.mnemonic==ZYDIS_MNEMONIC_OR || ins.mnemonic==ZYDIS_MNEMONIC_XOR ||
                 ins.mnemonic==ZYDIS_MNEMONIC_INC || ins.mnemonic==ZYDIS_MNEMONIC_DEC);
            forget_stack(lowest_address(ins,v),unbased,scalar);
        }
        return;
    }
    const int end=at+v.size/8;
    if (write && entry_sp>=0 && end>entry_sp+40 && at<entry_sp+40+int(slots*8)) entry_sp=unknown;
    if (write && end>int(limit)) above=true;
    if (end<=0 || at>=int(limit)) return;
    const auto low=static_cast<unsigned>(std::max(at,0))/8;
    const auto high=(static_cast<unsigned>(std::min(end,int(limit)))+7)/8;
    using Store=Win64Setup::Store;
    const auto store=operand ? Store::Unknown : Win64Setup::store(ins,ops);
    const bool fixed=store==Store::Fixed;
    const bool ordinary=store!=Store::Unknown && !(at%8) && at>=0 && end<=int(limit) && !named &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
        (v.size<=64 ? std::has_single_bit(unsigned(v.size)) :
            !(v.size%64) && store==Store::Vector && ops[1].size==v.size);
    for (unsigned i=low;i<high;++i) {
        auto &s=stack[i];
        if (write) {
            s.referenced=false;
            s.fixed_write|=v.mem.index==ZYDIS_REGISTER_NONE;
            if (read && !fixed) s.used=true;
            if (at>int(8*i)) {
                s.same_input=false;
                // A store above the low field cannot invalidate an
                // already established narrower read. Do not retain the
                // old full-width literal or pointer after an overlap.
                // The low byte is also necessary for a new
                // candidate. A high-only spill is not a submission,
                // but a later wider read can depend on those bytes.
                if (!s.bits) {
                    s.mixed=true;
                    continue;
                }
                const auto keep=8u*std::bit_floor(static_cast<unsigned>(at)-8*i);
                if (s.bits>keep) {
                    s.bits=static_cast<Byte>(keep);
                    s.writer=0;
                    s.source=0;
                    s.same_input=s.forwarded=false;
                    s.pointer=unknown;
                    s.mixed=true;
                    s.literal=std::min(s.literal,s.bits);
                    s.value=truncate(s.value,s.literal);
                }
                continue;
            }
            const bool competing=frame_store && s.bits && s.bits!=v.size;
            const bool initial=!s.possible && !s.mixed && !s.aliased;
            const bool fixed_write=s.fixed_write;
            s={};
            s.fixed_write=fixed_write;
            s.possible=true;
            s.used=read && !fixed;
            // Only a store through an alias can contradict the direct
            // store check. An unrelated temporary does not turn an
            // older RSP/RBP spill into an extra argument.
            s.aliased=v.mem.index!=ZYDIS_REGISTER_NONE ||
                (v.mem.base!=ZYDIS_REGISTER_RSP && !frame_store);
            if (!ordinary || competing) continue;
            s.bits=static_cast<Byte>(std::min<unsigned>(v.size,64));
            s.staged=!read && !s.aliased && v.mem.base==ZYDIS_REGISTER_RSP &&
                at>=int(first) && unsigned(end)<=room && v.size>=32 &&
                (store==Store::Move || (store==Store::Vector && v.size<=128));
            if (v.size>64) continue;
            s.writer=ip;
            if (ins.operand_count_visible<2) continue;
            const auto &src=ops[1];
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                s.literal=s.bits;
                s.value=truncate(src.imm.value.u,v.size);
            } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto base=gpr_number(src.reg.value);
                if (base<0) {
                    const auto x=xmm_id(src.reg.value);
                    if (x>=0 && x<16 && (v.size==32 || v.size==64)) {
                        if (scalar_bits[x]>=v.size) {
                            s.literal=s.bits;
                            s.value=truncate(scalar[x],s.bits);
                        }
                        s.forwarded=incoming[16+x].bits>=v.size;
                        s.source=static_cast<Byte>(17+x);
                        const auto m=ins.mnemonic;
                        s.scalar=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                            m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD;
                        sources|=1u<<(16+x);
                    }
                    continue;
                }
                s.same_input=initial && base!=4 && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE &&
                    src.size==v.size && incoming[base].matches(i,src.reg.value,v.size);
                if (base!=4 && !high_byte(src.reg.value) && src.size==v.size) {
                    if (v.size==64 && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        win64_abi.ordinal(base)>=0 && integer(base).entry==win64_abi.ordinal(base)+1)
                        s.entry=integer(base).entry;
                    if (v.size>=32) s.forwarded=incoming[base].bits>=v.size;
                    s.source=static_cast<Byte>(base+1);
                    sources|=1u<<base;
                }
                if (v.size==64) s.pointer=address[base];
                else if (v.size==32 && address[base]==outside) s.pointer=outside;
                if ((constants&(1u<<base)) && !high_byte(src.reg.value)) {
                    s.literal=s.bits;
                    s.value=truncate(constant[base],v.size);
                }
            }
        } else if (read && (s.possible || s.mixed)) {
            s.used=true;
            if (!s.bits && at<=int(8*i)) s.possible=true;
        }
    }
}

void State::define_gpr(const Ins &ins,const Operand *ops,Byte width,bool conditional,int id,bool direct,
                       int pointer,std::optional<U64> literal,bool full_result) {
    const auto bit=1u<<id;
    // A register CMOV is the meet of the old destination and the
    // selected source. It cannot turn a missing assignment, a
    // partial write or an unmodified input into a definite setter.
    // Do not carry a literal, pointer alias or ordinal through it.
    const bool bias=direct && !conditional && width==64 && address[id]==outside &&
        ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        ops[1].imm.value.s &&
        (ins.mnemonic==ZYDIS_MNEMONIC_ADD || ins.mnemonic==ZYDIS_MNEMONIC_SUB);
    const auto selected=conditional && direct && (width==32 || width==64) &&
        ins.meta.category==ZYDIS_CATEGORY_CMOV && ins.operand_count_visible==2 &&
        ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].size==width ?
        gpr_number(ops[1].reg.value) : -1;
    const auto supplied=[&](int reg) {
        const auto &r=integer(reg);
        // A dword assignment defines the whole GPR by zero extension.
        // Unknown scalar bits are still a prepared value. A potential
        // frame address remains a veto, and no alias fact is promoted.
        return r.prepared() && (width==32 || address[reg]==outside ||
            (address[reg]==unknown && !escaped && !relayed_address && !(frame_sources&(1u<<reg))));
    };
    // A clamp often selects an extracted field into a separately
    // initialized temporary. The field can keep that definition
    // complete, but does not itself count as a fresh setter.
    const bool choice=selected>=0 && selected!=id && selected!=4 && supplied(id) &&
        (supplied(selected) || (integer(selected).extracted==width && address[selected]==outside));
    Byte field=0;
    if (direct && !conditional && (width==32 || width==64) && !reset &&
        address[id]==outside && pointer==outside && integer(id).bits>=width &&
        (integer(id).entry || integer(id).extracted==width) &&
        ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto mask=truncate(ops[1].imm.value.u,width);
        if ((ins.mnemonic==ZYDIS_MNEMONIC_SHR && (mask&(width-1))) ||
            (ins.mnemonic==ZYDIS_MNEMONIC_AND && mask && mask!=truncate(~U64{},width) &&
             std::has_single_bit(mask+1))) field=width;
    }
    if (choice) pointer=address[id]==outside && address[selected]==outside ? outside : unknown;
    // In a frame-pointer-omitted function RBP can be a general
    // pointer. Only a complete, independent definition establishes
    // that use. Partial updates or a missing predecessor do not.
    if (id==5 && direct && !conditional && width>=32 &&
        !(ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
        (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_LEA || literal))
        rbp_defined=true;
    overwrite(id);
    constants&=~bit;
    const bool copy=direct && width==64 && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
        ins.operand_count_visible==2 && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
    const auto from=copy ? gpr_number(ops[1].reg.value) : -1;
    const bool bounded=width==32 || (width==64 && ((from>=0 && (zero_extended&(1u<<from))) ||
        (literal && *literal<=UINT32_MAX)));
    if (bounded && !conditional) zero_extended|=bit;
    else if (!bounded) zero_extended&=~bit;
    if (literal && !conditional && width>=32) {
        constants|=bit;
        frame_sources&=~U64{bit};
        constant[id]=truncate(*literal,width);
        pointer=outside;
    }
    if (conditional && address[id]!=pointer) pointer=unknown;

    address[id]=pointer;
    const auto arg=win64_abi.ordinal(id);
    if (arg>=0) {
        const bool predicate=direct && width==8 && !conditional && !(assigned&(1u<<arg)) &&
            ins.meta.category==ZYDIS_CATEGORY_SETCC && !high_byte(ops[0].reg.value);
        const auto mask=static_cast<Byte>(1u<<arg);
        prepare(mask,direct && width && (!conditional || (choice && (common&mask))));
        if (predicate) predicates|=static_cast<Byte>(1u<<arg);
        guard&=static_cast<Byte>(~(1u<<arg));
    }
    auto &r=integer(id);
    // A positional copy can explain a shifted wrapper input, but
    // does not claim that the destination kept its own entry value.
    const auto source=win64_abi.ordinal(from);
    r.copied=source>=0 && !conditional && !reset && !(assigned&(1u<<source)) &&
             regs[source].entry==source+1 ? regs[source].entry : Byte{};
    r.adjusted=bias ? r.entry : 0;
    r.extracted=field;
    r.entry=0;
    r.integer_live=true;
    if (choice) {
        r.written=width;
        return;
    }
    if (!direct || conditional || !width) {
        r.written=r.fresh=0;
        if (!direct || !width) r.bits=0;
        return;
    }
    const auto bits=static_cast<Byte>(width>=32 ? 64 : width);
    const auto &v=ops[0];
    const bool depends=!full_result && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !literal;
    if (!depends) {
        r.bits=r.fresh=bits;
        r.written=width;
    } else {
        r.written=std::min(r.written,width);
        r.bits=std::min(r.bits,bits);
        r.fresh=std::min(r.fresh,bits);
    }
}

// XCHG is a simultaneous copy, never a new independent definition.
// Read both complete integer states before invalidating either source.
// A 32-bit self exchange still zeroes the upper half of the GPR.
void State::exchange(int a,int b,unsigned width) {
    if (a<0 || b<0 || a==4 || b==4) return uncertain();
    if (a==b && width==64) return;
    struct Source {
        Integer value;
        U64 literal;
        int pointer;
        bool known,bounded;
        StackInput input;
    };
    const auto read=[&](unsigned id) {
        const auto bit=1u<<id;
        return Source{integer(id),constant[id],address[id],bool(constants&bit),
                      bool(zero_extended&bit),incoming[id]};
    };
    const auto left=read(a),right=read(b);
    const auto bases=frame_sources;
    frame_sources&=~((U64{1}<<a)|(U64{1}<<b));
    if (bases&(1u<<b)) frame_sources|=1u<<a;
    if (bases&(1u<<a)) frame_sources|=1u<<b;
    const auto write=[&](unsigned id,Source src) {
        const auto bit=1u<<id;
        overwrite(id);
        constants&=~bit;
        if (src.known) {
            constants|=bit;
            constant[id]=truncate(src.literal,width);
        }
        incoming[id]=src.input.copy(width);
        if (src.bounded || width==32) zero_extended|=bit;
        else zero_extended&=~bit;
        address[id]=width==32 && src.pointer!=outside ? unknown : src.pointer;
        if (id==5) rbp_defined=false;
        auto &value=src.value;
        value.copied=value.extracted=0;
        if (width==32) {
            value.adjusted=0;
            if (value.bits>=32) value.bits=64;
            if (value.fresh>=32) value.fresh=64;
            value.written=std::min(value.written,Byte{32});
            if (!src.bounded) value.entry=0;
        }
        integer(id)=value;
        const auto i=win64_abi.ordinal(id);
        if (i<0) return;
        guard&=static_cast<Byte>(~(1u<<i));
        if (a!=b) prepare(static_cast<Byte>(1u<<i),value.prepared());
    };
    write(a,right);
    if (a!=b) write(b,left);
}

// The value of an XMM lane and its numeric interpretation are separate.
// MOVQ and MOVD preserve bits, but cannot by themselves select the ABI
// bank of an unread argument. Packed upper elements do not supply proof.
void State::define_xmm(const Image &image,U32 ip,const Ins &ins,const Operand *ops,int id,bool direct) {
    if (id>=16) return;
    overwrite(16+id);
    const auto m=ins.mnemonic;
    Byte available=0,typed=0,known=0;
    U64 value=0;
    if (direct) for (unsigned bits:{32u,64u}) {
        const auto need=bits==32 ? 1u : 3u;
        const auto effect=xmm_write(ins,ops,need);
        if (!xmm_argument_write(ins,effect,bits,false)) continue;
        const auto precision=static_cast<Byte>(bits/32);
        available|=precision;
        if (xmm_argument_write(ins,effect,bits,true)) typed|=precision;
        if (effect.zero==need) {
            known=static_cast<Byte>(bits);
            value=0;
            continue;
        }
        if (ins.operand_count_visible<2) continue;
        const auto last=ins.operand_count_visible-1;
        const auto &src=ops[last];
        std::optional<U64> raw;
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==bits && xmm_load_copy(ins,ops)) {
            if (const auto address=xref::static_address(image,ip,ins,src)) raw=image.fixed_word(*address,bits);
            else {
                const auto at=memory(ins,src);
                if (at>=0 && at<int(limit) && !(at%8) && stack[at/8].literal>=bits)
                    raw=stack[at/8].value;
            }
        } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && effect.inputs[last]==need) {
            const auto from=gpr_number(src.reg.value);
            const auto lane=xmm_id(src.reg.value);
            const bool transfer=m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_VMOVD ||
                                m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ;
            if (transfer && from>=0 && src.size==bits && (constants&(1u<<from))) raw=constant[from];
            else if (lane>=0 && lane<16 && (transfer || xmm_full_copy(ins) ||
                     m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                     m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD)) {
                if (scalar_bits[lane]>=bits) raw=scalar[lane];
                if (scalar_types[lane]&precision) typed|=precision;
            }
        }
        if (raw) {
            known=static_cast<Byte>(bits);
            value=truncate(*raw,bits);
        }
    }
    scalar_bits[id]=known;
    scalar[id]=value;
    scalar_types[id]=typed;
    if (id<4) {
        auto &r=regs[id];
        prepare(static_cast<Byte>(16u<<id),available!=0);
        guard&=static_cast<Byte>(~(16u<<id));
        r.vector_live=true;
        r.inherited=false;
        r.xmm=r.xmm_cover=available;
        r.typed=typed;
        r.possible_scalar=!direct || typed;
        r.pending_lanes=typed ? typed : available;
    }
}

// A repeated string move is a range access. Treating it as a
// single element can preserve a literal in a later slot that was
// actually overwritten. Bulk clears alone do not identify a group
// of outgoing scalar arguments.
bool State::repeat_transfer(const Ins &ins) {
    const auto m=ins.mnemonic;
    const bool copy=m==ZYDIS_MNEMONIC_MOVSB || m==ZYDIS_MNEMONIC_MOVSW ||
        m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_MOVSQ;
    if (!copy && m!=ZYDIS_MNEMONIC_STOSB && m!=ZYDIS_MNEMONIC_STOSW &&
        m!=ZYDIS_MNEMONIC_STOSD && m!=ZYDIS_MNEMONIC_STOSQ) return false;
    const auto unit=ins.operand_width/8;
    const bool exact=ins.address_width==64 && !direction_unknown &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) &&
        unit && unit<=8 && (constants&2u) && constant[1]<=U64(ceiling)/unit;
    const int bytes=exact ? int(constant[1])*unit : 0;
    if (exact && !bytes) return true;
    const auto dst=address[7],src=address[6];
    if (copy && src!=outside) {
        for (unsigned i=0;i<stack.size();++i) {
            if (stack[i].possible && (!exact || src==unknown ||
                (src<8*int(i+1) && src+bytes>8*int(i)))) stack[i].used=true;
        }
        if (dst==outside || dst==unknown) escaped=true;
    }
    if (!exact) {
        if (dst!=outside || ins.address_width!=64) forget_stack();
    } else if (dst==unknown) forget_stack();
    else if (dst!=outside) {
        if (entry_sp>=0 && dst+bytes>entry_sp+40 && dst<entry_sp+40+int(slots*8)) entry_sp=unknown;
        for (unsigned i=0;i<stack.size();++i) {
            if (dst>=8*int(i+1) || dst+bytes<=8*int(i)) continue;
            // Any overlapping earlier submission loses its value.
            // A separate competing store remains a competing store.
            auto &s=stack[i];
            s.clobber(dst<=8*int(i));
        }
    }
    for (unsigned reg:{1u,6u,7u}) {
        if (!copy && reg==6) continue;
        overwrite(reg);
        integer(reg)={};
        constants&=~(1u<<reg);
        zero_extended&=~(1u<<reg);
        if (reg!=1 && !exact && (frame_sources&2u)) frame_sources|=1u<<reg;
        address[reg]=reg==1 ? outside : exact ? offset(address[reg],bytes) : unknown;
    }
    if (ins.address_width==64) {
        constants|=2u;
        constant[1]=0;
        zero_extended|=2u;
    }
    regs[0].bits=regs[0].fresh=regs[0].written=0;
    prepare(1,false);
    regs[0].integer_live=false;
    guard&=254u;
    return true;
}

void State::step(const Image &image,const FlowInstruction &flow,const FunctionOp *row,const MicroOp &physical,
                 Pushed &top,LocalSlots &locals,CallProof &proof,SubmissionWrite *write) {
    const auto ip=flow.ip;
    const auto &ins=row ? row->ins : *physical.ins;
    const auto *ops=row ? row->ops : physical.operands.data();
    const bool named=row && row->names,folded=row && row->folded;
    if (write) *write={};
    const auto m=ins.mnemonic;
    const bool comparison=observe_flags(ins,ops);
    if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) recent=common=0;
    // The window and the independent peer walk see the original bytes,
    // not the transient push/pop rewrites of a small function. Keep
    // both SP adjustments and discard the pending copy on a block edge.
    if (top.remaining) {
        const bool clear=!named && !folded && (!row || (!row->non_branch_entry && !row->remote_label));
        if (clear && popped_gpr(ins,ops)) {
            top.remaining=0;
            adjust(8);
            frame_sources&=~frame_operand(ops[0].reg.value);
            return define_gpr(ins,ops,64,false,gpr_number(ops[0].reg.value),true,outside,top.value);
        }
        if (!clear || !between_stack_copies(ins,ops)) top.remaining=0;
        else --top.remaining;
    }
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        for (auto i:bank) {
            escaped|=address[i]!=outside;
            locals.touch(room,address[i]);
        }
        for (const auto &s:stack) escaped|=s.bits==64 && s.pointer!=outside && !s.literal;
        return clobber(image,ip,ins,ops,named,row ? row->no_return : flow.no_return,proof);
    }
    if (address_hint(ins) || m==ZYDIS_MNEMONIC_VZEROUPPER) return;
    if (const auto *f=ins.cpu_flags) {
        if ((f->modified|f->set_1|f->undefined)&ZYDIS_CPUFLAG_DF) direction_unknown=true;
        else if (f->set_0&ZYDIS_CPUFLAG_DF) direction_unknown=false;
    }
    if (ins.meta.category==ZYDIS_CATEGORY_STRINGOP && (ins.attributes&ZYDIS_ATTRIB_HAS_REP)) {
        locals.touch(room,address[6]);
        if (repeat_transfer(ins)) return;
    }
    const auto n=ins.operand_count_visible;
    static constexpr Operand none{};
    const auto &dst=n ? ops[0] : none,&src=n>1 ? ops[1] : none;
    const bool exchange_pair=m==ZYDIS_MNEMONIC_XCHG && n==2;
    const auto save=[&](const Operand &to,const Operand &from) {
        if (reset || from.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (to.type!=ZYDIS_OPERAND_TYPE_MEMORY && !preserved_destination(to))) return;
        const auto id=gpr_number(from.reg.value);
        const auto x=xmm_id(from.reg.value);
        const bool incoming_register=(id>=0 && integer(id).entry) || (x>=0 && x<4 && regs[x].inherited);
        saved_input|=incoming_register;
        if (!incoming_register || to.type!=ZYDIS_OPERAND_TYPE_MEMORY) return;
        saved_memory=true;
        // A separate field of the parent's incoming object or a
        // higher local save cannot occupy the first outgoing slot.
        // A dedicated result and its actual consumption are still
        // required before excluding the saved register as an input.
        if (ins.address_width==64 && to.actions==ZYDIS_OPERAND_ACTION_WRITE &&
            to.mem.index==ZYDIS_REGISTER_NONE && to.size==from.size &&
            (to.size==32 || to.size==64) && m==ZYDIS_MNEMONIC_MOV &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
            const auto base=gpr_number(to.mem.base);
            const auto disp=to.mem.disp.value;
            if ((base==4 && disp>=40 && disp<=int(room)-int(to.size/8)) ||
                (base>=0 && base!=4 && address[base]==outside && integer(base).entry &&
                 disp>=0 && disp<=ceiling)) return;
        }
        // An exact spill to this function's own incoming home is
        // above the return address. It cannot prepare a stack argument
        // for the nested call at the current RSP.
        const auto ordinal=id>=0 ? unsigned(integer(id).entry) : unsigned(x+1);
        if (entry_sp<0 || !ordinal || ordinal>4 || to.size>64 || to.size!=from.size ||
            to.actions!=ZYDIS_OPERAND_ACTION_WRITE || to.mem.base!=ZYDIS_REGISTER_RSP ||
            to.mem.index!=ZYDIS_REGISTER_NONE || memory(ins,to)!=entry_sp+int(8*ordinal) ||
            (m!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,ops))) non_home_save=true;
    };
    if (n==2) {
        save(dst,src);
        if (exchange_pair) save(src,dst);
    }
    const auto self=Win64Setup::self_copy(ins,ops);
    if (self==64) return;
    if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) {
        if (!named && !folded && pushed_literal(ins,ops)) top={pushed_number(ins,ops),8};
        if (n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && (frame_sources&frame_operand(dst.reg.value)))
            frame_spills=~U64{};
        if (n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0 &&
            address[gpr_number(dst.reg.value)]!=outside)
            escaped=true;
        return adjust(-8);
    }
    if (m==ZYDIS_MNEMONIC_POP && ins.operand_width==64 && n &&
        dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0 && dst.reg.value!=ZYDIS_REGISTER_RSP) {
        if (frame_spills&1u) frame_sources|=frame_operand(dst.reg.value);
        else frame_sources&=~frame_operand(dst.reg.value);
        adjust(8);
        return define_gpr(ins,ops,0,false,gpr_number(dst.reg.value),false,unknown,{});
    }
    if (n>=2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==ZYDIS_REGISTER_RSP) {
        const auto adjust_sp=(m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
            src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.s>=-ceiling && src.imm.value.s<=ceiling;
        if (adjust_sp) return adjust((m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*static_cast<int>(src.imm.value.s));
        if (m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY)
            return adjust(memory(ins,src));
        if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            gpr_number(src.reg.value)>=0) return adjust(address[gpr_number(src.reg.value)]);
        if (m==ZYDIS_MNEMONIC_AND && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const U64 alignment=0-src.imm.value.u;
            if (!std::has_single_bit(alignment) || alignment>unsigned(ceiling)) return uncertain();
            if (alignment<=16) return adjust(-static_cast<int>(skew&(alignment-1)));
            // Rounding down preserves the available space, but the
            // distance to an earlier frame-relative alias is unknown.
            entry_sp=unknown;
            if (frame_spills) frame_spills=~U64{};
            for (auto &a:address) if (a!=outside) a=unknown;
            address[4]=0;
            skew=0;
            if (clobber_from!=outside || std::ranges::any_of(stack,[](const auto &s){return s.possible;}))
                forget_stack();
            return;
        }
    }
    if (m==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(m)) {
        if (m==ZYDIS_MNEMONIC_VZEROALL) frame_sources&=~(U64{65535}<<16);
        else frame_sources|=U64{0xffffffff}<<16;
        scalar_bits={};
        scalar_types={};
        guard&=15;
        prior.f32=prior.f64=prior.competing=0;
        std::fill(incoming.begin()+16,incoming.end(),StackInput{});
        for (auto bits=sources&0xffff0000u;bits;bits&=bits-1) overwrite(std::countr_zero(bits));
        for (auto &r:regs) {
            r.xmm=r.typed=r.xmm_cover=r.pending_lanes=0;
            r.inherited=false;
            r.vector_live=r.possible_scalar=m!=ZYDIS_MNEMONIC_VZEROALL;
        }
    }
    if (self==32 && !named) {
        const int id=gpr_number(dst.reg.value);
        if (id>=0 && integer(id).prepared()) return exchange(id,id,32);
    }
    const auto all=visible_data(ins) ? physical.operands.first(n) : physical.operands;
    const bool lea=m==ZYDIS_MNEMONIC_LEA;
    // A prior MOVQ between the two alternatives is no longer a
    // duplicated argument after an independent overwrite. Inspect
    // both operands of this instruction before adding new pairs.
    if (duplicates && n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        dst.actions==ZYDIS_OPERAND_ACTION_WRITE && dst.size>=32) {
        const auto id=win64_abi.ordinal(gpr_number(dst.reg.value));
        const auto i=id>=0 ? id : xmm_id(dst.reg.value);
        if (i>=0 && i<4) duplicates&=static_cast<Byte>(~(1u<<i));
    }
    const auto consume=[&](Reg reg) {
        if (comparison) return;
        if (const auto i=win64_abi.ordinal(gpr_number(reg));i>=0) {
            regs[i].integer_live=false;
            regs[i].load=0;
            continuous&=static_cast<Byte>(~(1u<<i));
        }
        const auto lane=xmm_id(reg);
        if (lane>=0 && lane<4) {
            regs[lane].vector_live=false;
            regs[lane].pending_lanes=0;
            continuous&=static_cast<Byte>(~(16u<<lane));
        }
    };
    U64 written=0,replaced=0,stored=0;
    bool from_frame=false,register_source=false;
    for (unsigned j=0;j<all.size();++j) {
        const auto &v=all[j];
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto mask=frame_operand(v.reg.value);
            if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) register_source|=(frame_sources&mask)!=0;
            if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                written|=mask;
                if (v.actions==ZYDIS_OPERAND_ACTION_WRITE && v.size>=((mask&65535) ? 32 : 128))
                    replaced|=mask;
            }
            // A bit copy into the other bank of the same ordinal
            // can be a duplicated variadic argument. Do not discharge
            // a competing setup solely because of the copy itself.
            const auto source=win64_abi.ordinal(gpr_number(v.reg.value));
            const bool pair=j && n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ((source>=0 && source==xmm_id(dst.reg.value)) ||
                 (xmm_id(v.reg.value)>=0 && xmm_id(v.reg.value)==win64_abi.ordinal(gpr_number(dst.reg.value)))) &&
                !(j+1==n && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && xmm_integer_conversion(ins));
            if (pair) duplicates|=static_cast<Byte>(1u<<(source>=0 ? source : xmm_id(v.reg.value)));
            if (!pair && !exchange_pair && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) consume(v.reg.value);
        } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if ((v.actions==ZYDIS_OPERAND_ACTION_READ || v.actions==ZYDIS_OPERAND_ACTION_WRITE) &&
                ins.address_width==64 && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_NOP &&
                v.mem.index==ZYDIS_REGISTER_NONE &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                if (const auto i=win64_abi.ordinal(gpr_number(v.mem.base));i>=0 &&
                    (regs[i].carrier&Register::Reload))
                    regs[i].carrier=Byte((regs[i].carrier&~Register::Reload)|Register::Address);
            }
            if (comparison && v.actions==ZYDIS_OPERAND_ACTION_READ && v.mem.index==ZYDIS_REGISTER_NONE &&
                ins.address_width==64 && !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                if (const auto id=win64_abi.ordinal(gpr_number(v.mem.base));id>0 && regs[id].integer_live)
                    dereferenced|=static_cast<Byte>(1u<<id);
            }
            consume(v.mem.base);
            consume(v.mem.index);
            const auto at=memory(ins,v);
            const bool relative=(frame_sources&(frame_operand(v.mem.base)|frame_operand(v.mem.index)))!=0;
            // An LEA can merely address a single store. If the
            // pointer escapes, touch the rest of the object too.
            if (lea) {
                from_frame|=relative;
                locals.touch(room,at,1,true);
            }
            else {
                const auto range=at==unknown && relative ? ~U64{} : frame_words(at,v.size);
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) from_frame|=(frame_spills&range)!=0;
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                    stored|=range;
                    if (write) {
                        if (write->bytes || !closed || room!=locals.space || !v.size || v.size%8 ||
                            ins.address_width!=64 || ins.meta.category==ZYDIS_CATEGORY_STRINGOP ||
                            v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || m==ZYDIS_MNEMONIC_BTC ||
                            m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTS ||
                            (at==outside && relative)) {
                            *write={};
                            write=nullptr;
                        } else *write={at,unsigned(v.size/8)};
                    }
                }
                if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (j || !fixed_memory_assignment(ins,ops)))
                    locals.touch(room,at,v.size/8);
                stack_access(ip,ins,ops,named,j,v,at);
            }
        }
    }

    const auto expose=[&](const Operand &to,const Operand &from) {
        if (to.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(to.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
            from.type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
        // Outside the tracked frame a saved address can return via
        // another register and drive a subsequent unlocated store.
        if (register_source && !stored) relayed_address=true;
        const auto id=gpr_number(from.reg.value);
        if (id>=0 && from.size==64 && address[id]!=outside) {
            const auto point=address[id];
            if (point>=int(first) && point<int(limit) && !(point%8) && !named &&
                m==ZYDIS_MNEMONIC_MOV && to.size==64 && ins.address_width==64 &&
                to.mem.base==ZYDIS_REGISTER_RSP && to.mem.index==ZYDIS_REGISTER_NONE &&
                to.mem.disp.value>=point+8 && to.mem.disp.value<=int(room)-8 &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                auto &object=stack[point/8];
                if (object.submitted(64)) object.referenced=true;
            }
            locals.touch(room,address[id]);
            escaped=true;
        }
    };
    if (n>=2) expose(dst,src);
    if (exchange_pair) {
        expose(src,dst);
        // For memory XCHG the normal read/write tracking above must
        // run first. The loaded register below loses all setter facts.
        if (!named && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            dst.size==src.size && (dst.size==32 || dst.size==64))
            return exchange(gpr_number(dst.reg.value),gpr_number(src.reg.value),dst.size);
    }
    // The memory operand of XCHG and every read above still see
    // the old registers. Track only positive address derivations,
    // independent of the alias invalidations in stack_access().
    frame_sources&=~replaced;
    if (from_frame || register_source) frame_sources|=written;
    if (register_source) frame_spills|=stored;
    std::optional<U64> literal;
    if (n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0 &&
        (dst.actions&ZYDIS_OPERAND_ACTION_WRITE)) {
        const auto value=fixed_width::gpr_definition(ins,ops,[&](Reg reg,unsigned * =nullptr) {
            const auto id=gpr_number(reg);
            return id>=0 && (constants&(1u<<id)) ?
                fixed_width::Facts::exact(constant[id]) : fixed_width::Facts{};
        });
        if (value.full()) literal=value.value;
        if (!literal && n==2 && m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (dst.size==32 || dst.size==64) && dst.size==src.size) {
            const auto at=memory(ins,src);
            if (at>=0 && at<int(limit) && !(at%8) && stack[at/8].literal>=dst.size)
                literal=truncate(stack[at/8].value,dst.size);
            else if (const auto addr=xref::static_address(image,ip,ins,src))
                literal=image.fixed_word(*addr,dst.size);
        }
    }
    // MOVABS may encode an image pointer relocated by the loader.
    if (literal && m==ZYDIS_MNEMONIC_MOV && ins.raw.imm[0].size==64 &&
        image.xref_dirs.relocations.present)
        literal=image.fixed_word(ip+ins.raw.imm[0].offset,64);
    int pointer=unknown;
    if (n>=2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0) {
        const auto id=gpr_number(dst.reg.value);
        if (m==ZYDIS_MNEMONIC_MOV && dst.size==64 && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            ins.raw.imm[0].size==64 && !named) {
            // A loader relocation can hide the literal value of a
            // MOVABS but cannot make it depend on this private frame.
            pointer=outside;
        } else if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto source=gpr_number(src.reg.value);
            if (source>=0 && dst.size==64) pointer=address[source];
        } else if (lea && src.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.size==64) {
            pointer=memory(ins,src);
        } else if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.size==64) {
            const auto at=memory(ins,src);
            if (at>=0 && at<int(limit) && !(at%8) && stack[at/8].bits==64)
                pointer=stack[at/8].pointer;
            else if (!escaped && !partial_alias(at,8)) pointer=outside;
        } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                   src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dst.size==64 &&
                   src.imm.value.s>=-ceiling && src.imm.value.s<=ceiling)
            pointer=offset(address[id],(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*src.imm.value.s);
        else if (dst.size==64 && ins.address_width==64 && !named &&
                 !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
            // The same independent base/index calculation as LEA
            // is often split into an IMUL and an ADD. Never carry
            // this through a stack-derived operand, a load from the
            // frame, or an unknown load after the frame escaped.
            const auto source=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(src.reg.value) : -1;
            const bool scalar=source>=0 && address[source]==outside;
            const bool load=!escaped && src.type==ZYDIS_OPERAND_TYPE_MEMORY && memory(ins,src)==outside;
            const bool index=(scalar || load) && src.size==64;
            if ((m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSXD) &&
                n==2 && (scalar || load)) pointer=outside;
            else if (m==ZYDIS_MNEMONIC_IMUL && n==3 && index &&
                ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) pointer=outside;
            else if (n==2 && address[id]==outside && index &&
                     (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_IMUL ||
                      m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR))
                pointer=outside;
            else if (n==2 && address[id]==outside && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                     (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR ||
                      m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR))
                pointer=outside;
        }
        if (dst.size==32) {
            // Truncating a frame-derived address need not make it
            // independent (a low address can round-trip via CDQE).
            // Do not let a MOV, LEA or read-modify-write lose it.
            const int source=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(src.reg.value) : -1;
            const bool relative=(source>=0 && address[source]!=outside) ||
                (lea && src.type==ZYDIS_OPERAND_TYPE_MEMORY && memory(ins,src)!=outside) ||
                (!lea && src.type==ZYDIS_OPERAND_TYPE_MEMORY && partial_alias(memory(ins,src),src.size/8)) ||
                ((dst.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && address[id]!=outside);
            pointer=relative ? unknown : outside;
        }
    } else if (n==1 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && !named) {
        const auto id=gpr_number(dst.reg.value);
        const bool predicate=dst.size==8 && ins.meta.category==ZYDIS_CATEGORY_SETCC;
        const bool unary=(dst.size==32 || dst.size==64) &&
            (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
             m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT);
        if ((predicate || unary) && id>=0 && address[id]==outside) pointer=outside;
    }
    // A direct scalar load from an untouched caller input can be
    // forwarded to a different outgoing ordinal. Retain provenance
    // through exact copies, never an arithmetic or partial update.
    int to_input=-1;
    StackInput input;
    if (n==2 && !named && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        dst.actions==ZYDIS_OPERAND_ACTION_WRITE) {
        const auto to=gpr_number(dst.reg.value);
        const auto x=xmm_id(dst.reg.value);
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && entry_sp>=0 && !escaped &&
            src.actions==ZYDIS_OPERAND_ACTION_READ &&
            ((to>=0 && m==ZYDIS_MNEMONIC_MOV) || (x>=0 && x<16 && xmm_load_copy(ins,ops)))) {
            const auto pos=memory(ins,src);
            if (!(pos%8) && pos>=entry_sp+40 && pos<entry_sp+40+int(slots*8) &&
                (src.size==32 || src.size==64 || (to>=0 && (src.size==8 || src.size==16)))) {
                to_input=to>=0 ? to : 16+x;
                input.bits=static_cast<Byte>(src.size);
                if (to>=0 && src.mem.base==ZYDIS_REGISTER_RSP && frame_slot(src,ins.address_width) &&
                    !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                    input.ordinal=static_cast<Byte>(1+(pos-entry_sp-40)/8);
                    input.high=high_byte(dst.reg.value);
                }
            }
        } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto from=gpr_number(src.reg.value),lane=xmm_id(src.reg.value);
            if (to>=0 && from>=0 && m==ZYDIS_MNEMONIC_MOV && dst.size>=32) {
                to_input=to;
                input=incoming[from].copy(dst.size);
            } else if (x>=0 && x<16 && lane>=0 && lane<16 && xmm_full_copy(ins)) {
                to_input=16+x;
                input=incoming[16+lane].copy(64);
            }
        }
    }
    for (unsigned j=0;j<all.size();++j) {
        const auto &v=all[j];
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto id=gpr_number(v.reg.value);
        const bool conditional=(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)!=0;
        if (id>=0) {
            if (id==4) return uncertain();
            const bool direct=!j && n && !named && m!=ZYDIS_MNEMONIC_XCHG && !self;
            const auto width=high_byte(v.reg.value) ? 0 : static_cast<Byte>(v.size);
            // The high product and the remainder are new values even
            // when the dividend reads the old RDX:RAX pair. A hidden
            // update of a string cursor or a conditional write isn't.
            const bool product=!named && !conditional && width>=32 && (
                (j>=n && id==2 && (m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO ||
                 (n==1 && (m==ZYDIS_MNEMONIC_DIV || m==ZYDIS_MNEMONIC_IDIV ||
                           m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL)))) ||
                (m==ZYDIS_MNEMONIC_MULX && j==1 && n==3));
            const bool narrow_self=!j && self==32 && !named && !conditional && address[id]==outside;
            // CDQE is a sign extension of EAX, often the second
            // factor of a scaled address. It does not create a fresh
            // setter or preserve a literal or the high zero bits.
            const bool extend=!n && !named && !conditional && m==ZYDIS_MNEMONIC_CDQE &&
                !id && width==64 && !escaped && (zero_extended&1u) && address[0]==outside;
            define_gpr(ins,ops,static_cast<Byte>(width),conditional,id,direct || product,
                       direct ? pointer : (narrow_self || extend || (product && width==32)) ? outside : unknown,
                       direct ? literal : std::nullopt,product);
            if (direct && !conditional && width==64 && m==ZYDIS_MNEMONIC_MOV && n==2 &&
                ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 && !folded &&
                !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
                const auto &mem=ops[1].mem;
                if (const auto i=win64_abi.ordinal(id);i>=0) {
                    if (mem.base!=ZYDIS_REGISTER_RSP && mem.base!=ZYDIS_REGISTER_RBP) regs[i].load=ip;
                    else if (mem.base==ZYDIS_REGISTER_RSP && mem.index==ZYDIS_REGISTER_NONE &&
                             room>=first+8 && mem.disp.value>=first && mem.disp.value<=room-8)
                        regs[i].carrier=Register::Reload;
                }
            }
        } else if (const auto x=xmm_id(v.reg.value);x>=0) {
            define_xmm(image,ip,ins,ops,x,!j && n && !conditional && !named);
        }
    }
    if (to_input>=0) incoming[to_input]=input;
}

// An optimizer can hoist a load above a loop's skip edge. Demand
// one unique pending load on every arm that still carries a setter.
// The sibling must consume it in another call, either after a null
// guard or via a full-width move to a different ordinal. A common or
// fresh definition at the queried site remains a competing setup.
bool loop_consumer(const Image &image,const FunctionCode &code,U32 pc,U32 target,
                   const WinRegisterSetup &s) {
    if (!s.load || !std::has_single_bit(s.gpr) || s.unknown || s.frame_unknown ||
        s.stack || s.duplicates || s.xmm || s.non_home_save || !s.consumes_result ||
        ((s.common|s.recent|s.continuous|s.tested)&s.gpr)) return false;
    const unsigned arg=std::countr_zero(s.gpr);
    if (s.fresh[arg] || code.windowed || code.overlap || !code.partial.empty()) return false;
    const auto &cfg=function_cfg(image,code);
    const auto at=cfg.index_at(s.load);
    if (at==FunctionCFG::absent) return false;
    const auto &block=cfg.blocks[cfg.owner[at]];
    if (!block.split() || block.last-at>12 || block.taken>cfg.owner[at]) return false;
    const auto first=cfg.blocks[block.taken].first;
    const auto skip=cfg.instructions[first].ip;
    const auto branch=cfg.instructions[block.last].ip;
    if (branch>=pc || first>=at || at-first>32) return false;
    // Require a real cycle and an exit to the block containing the
    // getter. A one-sided setter in an ordinary diamond cannot qualify.
    const auto exit=cfg.block_at(pc);
    if (exit==FunctionCFG::absent) return false;
    bool leaves=false;
    for (auto i=first;i<at;++i) {
        const auto &flow=cfg.instructions[i];
        if ((flow.flow!=Flow::Next && flow.flow!=Flow::Conditional) ||
            flow.no_return || flow.ip+flow.length!=cfg.instructions[i+1].ip) return false;
        if (flow.flow==Flow::Conditional && cfg.blocks[cfg.owner[i]].taken==exit) leaves=true;
    }
    if (!leaves) return false;
    for (auto i=at;i<block.last;++i) {
        const auto &flow=cfg.instructions[i];
        const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
        if (flow.flow!=Flow::Next || !op || micro::opaque(*op.ins)) return false;
        const auto reg=op.gpr(bank[arg]);
        if (reg.read || (i==at ? reg.replaced!=UINT64_MAX : reg.written!=0)) return false;
    }
    struct Path {
        unsigned arg;
        bool test=false,checked=false,overwritten=false;
    };
    unsigned work=24,alternatives=0;
    return abi_sibling(code,cfg,branch,skip,pc,work,alternatives,Path{arg},
        [&](Path &p,const FlowInstruction &flow,const FunctionOp &row) {
            if (row.remote_label || row.non_branch_entry || row.indirect_entry ||
                row.no_return || row.names || (row.folded && row.ins.mnemonic!=ZYDIS_MNEMONIC_TEST))
                return ArmStep::Stop;
            if (flow.flow==Flow::Call) {
                if (p.test || (!p.checked && !p.overwritten) || !row.direct || row.linked() ||
                    flow.length!=5 || *row.direct==target || *row.direct==flow.ip+flow.length)
                    return ArmStep::Stop;
                unsigned inspect=win64_read_limit+1;
                const auto use=cached_stack_reads(image,*row.direct,inspect);
                return use.complete && use.normal && !use.conflict && use.demanded[p.arg]==255 &&
                    !use.xmm[p.arg] ? ArmStep::Found : ArmStep::Stop;
            }
            const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
            if (!op || micro::opaque(*op.ins)) return ArmStep::Stop;
            const auto m=op.ins->mnemonic;
            if (p.test) {
                if (m!=ZYDIS_MNEMONIC_JZ || !row.direct || *row.direct!=skip ||
                    !abi_flag_branch(*op.ins)) return ArmStep::Stop;
                p.test=false;
                p.checked=true;
                return ArmStep::Continue;
            }
            if (flow.flow!=Flow::Next && flow.flow!=Flow::Jump) return ArmStep::Stop;
            if (p.arg!=arg) {
                const auto old=op.gpr(bank[arg]);
                if (old.read || (old.written && old.replaced!=UINT64_MAX)) return ArmStep::Stop;
                p.overwritten|=old.replaced==UINT64_MAX;
            }
            const auto used=op.gpr(bank[p.arg]);
            if (used.written) return ArmStep::Stop;
            if (!used.read) return ArmStep::Continue;
            const auto v=op.operands;
            if (p.checked || p.arg!=arg || used.read!=UINT64_MAX || op.ins->operand_count_visible!=2 ||
                v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER)
                return ArmStep::Stop;
            const auto to=win64_abi.ordinal(gpr_number(v[0].reg.value));
            if (m==ZYDIS_MNEMONIC_TEST && v[0].reg.value==v[1].reg.value) p.test=true;
            else if (m==ZYDIS_MNEMONIC_MOV && to>=0 && op.gpr(bank[to]).replaced==UINT64_MAX)
                p.arg=to;
            else return ArmStep::Stop;
            return ArmStep::Continue;
        });
}

struct SubmissionPoint {
    const FunctionOp *op=nullptr;
    U32 expected=0;
    bool preserves=false,descent=false,interrupt=false,tested=false;
};
// The first submission of a straight wrapper may preserve every GPR
// without a single fresh argument setter. Record this qualification only
// on the submitted state. The ordinary origin meet still serves all
// branches, including partial and reordered copies.
struct Submission : State {
    bool moves=false;
    unsigned by_address=0;
    static bool move_only(const MicroOp &op,bool prologue) {
        const auto &ins=*op.ins;
        if (ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
            return false;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return prologue || ins.mnemonic==ZYDIS_MNEMONIC_NOP;
        const auto &dst=op.operands[0];
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto id=gpr_number(dst.reg.value);
            return id>=0 && id!=4 && win64_abi.ordinal(id)<0;
        }
        return dst.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.mem.base==ZYDIS_REGISTER_RSP &&
               frame_slot(dst,ins.address_width) && (prologue || dst.mem.disp.value>=first);
    }
    std::optional<unsigned> forwarded_prefix(const WinStackWidths &widths,unsigned n) const {
        if (!moves || !n || n>slots || !closed || skew || room<first+8*n || reset || assigned ||
            original()!=15 || duplicates || frame_unknown || escaped || unbounded_store || unplaced(n)) return {};
        unsigned copied=0;
        for (unsigned i=0;i<n;++i) {
            const auto &arg=argument(i);
            if (!arg.exact(widths[i])) return {};
            if (arg.same_input && copied==i) ++copied;
            else if (arg.forwarded || arg.same_input) return {};
        }
        return copied;
    }
};
using Submissions=std::map<U32,Submission>;
using RegisterSites=std::map<U32,WinRegisterSetup>;

struct FollowingCall {
    U32 previous=0,target=0;
    std::array<Byte,4> pointers{};
    unsigned room=0;
};
using FollowingSites=std::map<U32,FollowingCall>;

// Record a local address passed at a later call. The earlier
// submission is never used as a value here. A different preceding
// call on just one arm or a possible replacement of the slot
// cancels the association.
void following_site(FollowingSites &sites,const FlowInstruction &op,const State &s) {
    sites.erase(op.ip);
    if (!s.previous || s.previous>=op.ip || !s.closed || s.skew || s.frame_unknown ||
        s.unbounded_store || s.duplicates || s.room<=first) return;
    for (unsigned i=0;i<4;++i) {
        const auto at=s.address[bank[i]];
        if (at<=int(first) || at>=int(limit) || at%8 || !s.regs[i].integer_live ||
            s.regs[i].vector_live || s.regs[i].written!=64 || s.regs[i].fresh!=64) continue;
        const auto n=(unsigned(at)-first)/8;
        if (n>=slots) continue;
        const auto &cell=s.argument(n);
        if (cell.possible || cell.mixed || cell.writer || s.unplaced(n)) continue;
        auto &site=sites.try_emplace(op.ip,FollowingCall{s.previous,op.target,{},s.room}).first->second;
        site.pointers[i]=static_cast<Byte>(n);
    }
}

// Import metadata fixes the physical positions, never the values.
// Keep only sites at which every predecessor supplied those bytes.
// Repeated visits replace (or revoke) the earlier projection.
using ImportedSites=std::map<U32,Known>;
void import_site(const Image &,U32 pc,const FunctionOp &,const State &,ImportedSites &);


// The full stack state is only useful if a first slot was written.
// Retain a smaller projection for register-only queries. Its cost
// is bounded by the number of call instructions, not the CFG size.
WinRegisterSetup register_setup(const State &s) {
    WinRegisterSetup result;
    result.stack=s.argument(0).possible;
    result.unknown=s.unplaced(0) || s.unbounded_store;
    result.frame_unknown=s.frame_unknown || s.unbounded_store;
    result.indirect_only=result.unknown && !s.unknown_submission && !s.unbounded_store;
    result.home_only=s.room==first && s.frame_limit==int(first) && !s.unbounded_store;
    result.reset=s.reset;
    result.clear_call=s.clear_call && s.closed && !s.skew;
    result.saved_input=s.saved_input;
    result.saved_memory=s.saved_memory;
    result.non_home_save=s.non_home_save;
    result.original=s.original();
    result.accessed=s.accessed;
    result.assigned=s.assigned;
    result.residual=s.residual;
    result.tested=s.tested;
    result.dereferenced=s.dereferenced;
    result.unset_arm=s.unset_arm;
    result.partial_stack=s.argument(0).mixed;
    result.common=s.common;
    result.continuous=s.continuous;
    result.recent=s.recent;
    result.duplicates=s.duplicates;
    if (s.reset && s.closed && !s.skew) result.prior=s.prior;
    for (unsigned i=0;i<4;++i) {
        const auto &r=s.regs[i];
        const auto bit=static_cast<Byte>(1u<<i);
        if (r.carrier==(Register::Incoming|Register::Address)) result.carried_address|=bit;
        result.bits[i]=r.bits;
        if (r.adjusted==i+1) result.adjusted|=bit;
        result.fresh[i]=r.fresh;
        result.written[i]=r.written;
        result.lanes[i]=r.xmm;
        result.pending_lanes[i]=r.pending_lanes;
        result.typed[i]=r.typed;
        if (r.integer_live) {
            result.gpr|=bit;
            if (r.partial_live) result.partial_live|=bit;
            result.load=r.load;
        }
        if (r.vector_live) result.xmm|=bit;
        if (r.inherited) result.inherited|=bit;
        if (s.constants&(1u<<bank[i])) {
            result.literals|=bit;
            result.integer[i]=s.constant[bank[i]];
        }
        if (s.scalar_bits[i]) {
            result.scalars[i]=s.scalar_bits[i];
            result.floating[i]=s.scalar[i];
        }
    }
    return result;
}

struct WinSubmissions {
    const Image &image;
    const FunctionCode &code;
    const CallWindow *window;
    U32 entry;
    const FunctionCFG *peer=nullptr;
    Image::StackAllocation frame{};
    LocalSlots locals;
    int bias=outside;
    bool padded=false,checked_loops=false,project_roots=false;
    CFGPartition::Aliases conditional;
    std::vector<SubmissionPoint> points;
    std::vector<U32> self_sites;
    const auto &switches() const {return window ? window->listing.switches : code.switches;}
    const auto &jumps() const {return window ? window->listing.jumps : code.jumps;}

    const std::vector<U32> *targets(U32 ip) const {
        if (const auto it=jumps().find(ip);it!=jumps().end()) return &it->second;
        if (const auto it=conditional.find(ip);it!=conditional.end()) return it->second;
        return nullptr;
    }

    // Within this Win64 projection alone, a nonvolatile table base
    // can survive an ABI call. Require an independently verified jump
    // via the very same table. Merge extra predecessors at those existing
    // blocks to invalidate facts. No new destination is discovered here.
    bool shared_domains() {
        const auto &tables=window ? window->listing.byte_tables : code.byte_tables;
        if (tables.empty() || jumps().empty()) return false;
        std::map<U32,const std::vector<U32> *> known;
        for (const auto &[ip,dispatch]:tables) {
            if (dispatch.abi) continue;
            const auto it=jumps().find(ip);
            if (it==jumps().end() || it->second.empty()) return false;
            known.try_emplace(dispatch.base,&it->second);
        }
        for (const auto &[ip,dispatch]:tables) {
            if (!dispatch.abi) continue;
            const auto it=known.find(dispatch.base);
            if (it==known.end() || jumps().contains(ip)) return false;
            conditional.emplace(ip,it->second);
        }
        return !conditional.empty();
    }

    // This proof is local to the caller. A terminal breakpoint or
    // verified padding need not revoke facts on an earlier branch.
    bool local_coverage() {
        std::string_view partial=window ? window->listing.partial : code.partial;
        if ((window ? window->listing.switch_limited : code.switch_limited) && partial.empty()) return false;
        if (!switches().empty() && jumps().empty() &&
            (partial=="unresolved indirect jump" || partial=="table bounds proven on known paths only" ||
             partial=="unresolved indirect jump, table bounds proven on known paths only")) {
            checked_loops=switch_call_writes(image,switches(),partial,entry,frame.end);
            return checked_loops;
        }
        constexpr std::string_view domain="known table slots only, selector range unproven";
        if (partial.ends_with(domain)) {
            if (switches().empty() || !std::ranges::all_of(switches(),[](const auto &it) {
                return !it.second.possible() || it.second.checked_local_domain();
            })) return false;
            partial.remove_suffix(domain.size());
            if (!partial.empty()) {
                if (!partial.ends_with(", ")) return false;
                partial.remove_suffix(2);
            }
        }
        if (partial.empty()) return true;
        if (partial=="interrupt transfer") return true; // checked instruction by instruction below
        if (partial=="extent ends at fall-through") {
            const auto last=window ? window->listing.ops.back() :
                code.ops.rbegin()->second.as_flow(code.ops.rbegin()->first,image.pe.subsystem);
            if (!padded_runtime_exit(image,entry,frame.end,last.ip,last.length)) return false;
            padded=true;
            return true;
        }
        if (partial!="unresolved indirect jump") return false;
        if (shared_domains()) return true;
        conditional.clear();
        if ((window ? window->listing.abi_edges : code.abi_edges) && !jumps().empty()) {
            project_roots=true;
            return true;
        }
        if (!window && restored_register_exits(image,code)) return true;
        return switches().empty() && jumps().empty() &&
            switch_call_writes(image,switches(),partial,entry,frame.end);
    }

    bool frame_at_entry() {
        if (code.overlap || code.apx || code.fragment || code.inferred || code.resume_rva ||
            code.separate_cleanup) return false;
        if (peer) {
            if (peer->instructions.front().ip!=entry) return false;
        } else if (code.windowed) {
            if (!window || (!code.window_incoming && window->listing.partial.empty()) ||
                window->listing.overlapping || window->listing.apx ||
                (!window->listing.call_entries.empty() && !window->listing.abi_edges) || window->listing.resume ||
                window->listing.ops.empty() || window->listing.ops.front().ip!=entry ||
                window->listing.ops.size()>65536) return false;
        } else if (window || !code.bound || code.ops.empty() || code.ops.begin()->first!=entry ||
                   code.ops.size()>8192) return false;
        const auto owner=image.runtime_piece(entry);
        if (!owner || !owner->win64_unwind || owner->entry!=entry || owner->begin!=entry ||
            owner->end!=owner->entry_end || (!window && !peer && owner->end!=*code.bound) ||
            (peer && owner->handler_flags) ||
            owner->end<=entry || !image.contiguous_code(entry,owner->end-entry)) return false;
        frame=win64_frame_prefix(image,entry,owner->end,&bias);
        if (frame.begin!=entry || frame.end!=owner->end || frame.body<=entry ||
            frame.body>=frame.end || (!frame.bytes && frame.first_save) ||
            frame.bytes>ceiling || !local_coverage()) return false;
        return true;
    }

    // Only the immutable listing supplies window operands. A smaller
    // rendering page may already contain rewritten instructions.
    bool prepare(std::span<const FlowInstruction> ops,std::vector<U32> &resumes) {
        points.resize(ops.size());
        const auto *list=window ? &window->listing : nullptr;
        std::vector<U32> roots;
        if (list) {
            if (list->incoming.size()!=list->labels.size() || (!project_roots && !list->call_entries.empty()))
                return false;
            roots=list->call_entries;
            std::ranges::sort(roots);
        }
        auto decoded=code.ops.begin();
        unsigned label=0;
        U32 end=entry;
        for (unsigned i=0;i<ops.size();++i) {
            const auto &op=ops[i];
            if (op.ip<end || op.ip>=frame.end || !op.length || op.length>frame.end-op.ip) return false;
            end=op.ip+op.length;
            auto &point=points[i];
            if (list) {
                while (label<list->labels.size() && list->labels[label]<op.ip) ++label;
                if (label<list->labels.size() && list->labels[label]==op.ip &&
                    !std::ranges::binary_search(roots,op.ip)) point.expected=list->incoming[label];
            } else if (peer) {
                if (op.flow==Flow::IndirectJump || op.interrupt) return false;
            } else {
                if (decoded==code.ops.end() || decoded->first!=op.ip) return false;
                const auto &row=(decoded++)->second;
                const bool provisional=project_roots && row.indirect_entry;
                if ((row.non_branch_entry && op.ip!=entry && !provisional) || row.remote_label) return false;
                point.op=&row;
                point.expected=provisional ? 0u : row.incoming;
                point.interrupt=row.ins.meta.category==ZYDIS_CATEGORY_INTERRUPT && !row.no_return;
            }
            point.interrupt|=op.interrupt;
            if (op.ip<frame.body && (end>frame.body || point.interrupt ||
                (op.flow!=Flow::Next && op.ip!=frame.probe_call))) return false;
            if (op.flow==Flow::Call) {
                if (op.target==end || (op.target>entry && op.target<frame.end)) return false;
                // Keep an overflow witness. Count even sites with no
                // usable state, so a missing submission still vetoes.
                if (op.target==entry && self_sites.size()<=128) self_sites.push_back(op.ip);
            }
            if (!point.interrupt) continue;
            const auto bytes=image.at(op.ip,true);
            if (op.length!=1 || bytes.empty() || bytes[0]!=0xcc || op.no_return) return false;
            if (end==frame.end) continue;
            // Ordinary discovery may omit literal padding after INT3.
            // Only this caller projection can resume at its next row.
            if (i+1>=ops.size() || ops[i+1].ip<end || ops[i+1].ip-end>15) return false;
            const auto next=ops[i+1].ip;
            while (end<next) {
                Ins pad;
                if (!intel_decoder().read(image.at(end,true),pad,nullptr) || !pad.length ||
                    pad.mnemonic!=ZYDIS_MNEMONIC_NOP || pad.length>next-end) return false;
                end+=pad.length;
            }
            resumes.push_back(op.ip);
        }
        return true;
    }

    // Retain discovery's physical multiplicities independently of the
    // deduplicated block projection. Every explicit slot must land on
    // the first instruction of a known body block. An unknown jump,
    // extra call root or unwitnessed incoming count rejects the proof.
    bool coverage(const FunctionCFG &cfg,const AbiDispatches &shared) const {
        if (!cfg.partition_valid || cfg.index_at(frame.body)==FunctionCFG::absent) return false;
        // The scheduling representative may be an ordinary resolved
        // jump. A witness must come from a checked byte table in the
        // same group, independent of instruction order.
        using Witness=std::pair<unsigned,const std::vector<U32> *>;
        const auto less=[](const Witness &a,const Witness &b) {
            return a.first!=b.first ? a.first<b.first : *a.second<*b.second;
        };
        std::set<Witness,decltype(less)> verified;
        const auto &tables=window ? window->listing.byte_tables : code.byte_tables;
        if (!conditional.empty()) for (const auto &[ip,dispatch]:tables) {
            if (dispatch.abi) continue;
            const auto id=cfg.block_at(ip);
            const auto known=jumps().find(ip);
            if (id==FunctionCFG::absent || known==jumps().end()) return false;
            const auto group=shared.at(id);
            if (group!=FunctionCFG::absent) verified.emplace(group,&known->second);
        }
        AbiBudget room{32768};
        U64 slots=0;
        for (unsigned id=0;id<cfg.blocks.size();++id) {
            const auto &block=cfg.blocks[id];
            const auto &op=cfg.instructions[block.last];
            if (op.flow==Flow::Jump || op.flow==Flow::Conditional) {
                if (op.target==entry || op.target==UINT32_MAX) return false;
                if (op.target<entry || op.target>=frame.end) continue;
                if (block.taken==FunctionCFG::absent || !room.spend()) return false;
                ++slots;
            } else if (op.flow==Flow::IndirectJump) {
                if (auto it=switches().find(op.ip);it!=switches().end()) {
                    const auto &t=it->second;
                    if (t.possible() && !t.checked_local_domain() && !checked_loops) return false;
                    if (!room.spend(unsigned(t.aliases.empty() ? t.targets.size() : t.aliases.size()))) return false;
                    if (t.aliases.empty()) slots+=t.targets.size();
                    else for (const auto &v:t.aliases) {
                        if (!v.count) return false;
                        slots+=v.count;
                    }
                    for (auto ip:t.other_local)
                        if (!room.spend() || ip<frame.body || cfg.block_at(ip)==FunctionCFG::absent) return false;
                } else {
                    if (!conditional.empty() && !tables.contains(op.ip)) {
                        const auto known=jumps().find(op.ip);
                        if (known==jumps().end() || !verified.contains({shared.at(id),&known->second})) return false;
                    }
                    if (const auto *next=targets(op.ip)) {
                        if (shared.representative(id) && !room.spend(unsigned(next->size()))) return false;
                        if (!conditional.contains(op.ip)) slots+=next->size();
                    } else if (!conditional.empty()) return false;
                }
            }
        }
        CFGIncoming raw;
        const auto *incoming=window && window->sources.incoming.ready() ? &window->sources.incoming : &raw;
        if (incoming==&raw) raw.build(entry,cfg.instructions,switches(),jumps());
        for (unsigned i=0;i<points.size();++i) {
            const auto ip=cfg.instructions[i].ip;
            U64 count=0;
            for (const auto &edge:incoming->into(ip)) count+=edge.count;
            if ((ip!=entry && count<points[i].expected) || count>slots) return false;
            if (count && (ip<frame.body || cfg.blocks[cfg.owner[i]].first!=i)) return false;
            slots-=count;
        }
        return slots==0;
    }

    bool run(Submissions &out,RegisterSites *sites=nullptr,ImportedSites *imports=nullptr,
             FollowingSites *following=nullptr,std::vector<SubmissionWrite> *writes=nullptr) {
        if (!frame_at_entry()) return false;
        // Bound temporary expansion before constructing a projection.
        // Repeated domains still have the shared-edge allowance, and
        // coverage charges distinct transfers independently below.
        std::size_t expanded=0;
        for (const auto &[ip,table]:switches())
            expanded+=(table.aliases.empty() ? table.targets.size() : table.aliases.size())+table.other_local.size();
        for (const auto &[ip,dests]:jumps()) expanded+=dests.size();
        for (const auto &[ip,dests]:conditional) expanded+=dests->size();
        if (expanded>1024*1024+32768) return false;
        const auto *listing=window ? &window->listing : nullptr;
        const auto *base=peer ? peer : listing ? nullptr : &function_cfg(image,code);
        std::vector<U32> resumes;
        if (!prepare(listing ? std::span<const FlowInstruction>(listing->ops) : base->instructions,resumes))
            return false;
        std::optional<FunctionCFG> projection;
        CFGPartition view{entry};
        view.resumes=resumes;
        view.alias_paths=std::ranges::any_of(switches(),[](const auto &v){return !v.second.other_local.empty();});
        if (!conditional.empty()) view.aliases=&conditional;
        if (peer && (view.alias_paths || view.aliases || !resumes.empty())) return false;
        if (listing) projection.emplace(*listing,code.cfg_eh,FlowRange{entry,frame.end},std::span<const U32>{},view);
        else if (view.alias_paths || view.aliases || !resumes.empty())
            projection.emplace(code,image.pe.subsystem,std::span<const U32>{},view);
        const auto &cfg=projection ? *projection : *base;
        const AbiDispatches shared(cfg);
        if (!coverage(cfg,shared)) return false;
        const auto ops=cfg.instructions;
        const auto read=[&](unsigned i) {
            const auto &op=ops[i];
            return points[i].op ? micro_op(image,code,op.ip,*points[i].op) :
                                  cfg.micro_ir().read(image,op.ip,op.length);
        };
        if (frame.probe_call) {
            const auto i=cfg.index_at(frame.probe_call);
            if (i==FunctionCFG::absent || i+1>=ops.size() || ops[i+1].ip!=frame.probe_call+5) return false;
            const auto call=read(i),adjust=read(i+1);
            if (!call || call.ins->mnemonic!=ZYDIS_MNEMONIC_CALL || call.ins->length!=5 ||
                !call.ins->raw.imm[0].is_relative || !adjust || adjust.ins->mnemonic!=ZYDIS_MNEMONIC_SUB ||
                adjust.ins->operand_count_visible!=2) return false;
            const auto target=std::int64_t(frame.probe_call)+5+call.ins->raw.imm[0].value.s;
            if (target<=0 || target>UINT32_MAX ||
                !preserved_probe_call(image,frame.probe_call,static_cast<U32>(target),96)) return false;
            const auto &a=adjust.operands[0],&b=adjust.operands[1];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.reg.value!=ZYDIS_REGISTER_RSP ||
                !((b.type==ZYDIS_OPERAND_TYPE_REGISTER && b.reg.value==ZYDIS_REGISTER_RAX) ||
                  (b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && b.imm.value.u==frame.bytes))) return false;
        }
        // The proof of a register-sized descent also requires that
        // neither half has an independent incoming transfer.
        const auto descent=[&](unsigned i) {
            const auto &call=ops[i];
            if (call.length!=5 || call.no_return || call.ip<frame.body ||
                !call.target || call.target==UINT32_MAX || (call.target>=entry && call.target<frame.end) ||
                ops[i+1].flow!=Flow::Next || ops[i-1].flow!=Flow::Next) return false;
            const auto after=read(i+1);
            const auto plain=[](const MicroOp &op) {
                return op && op.ins->operand_count_visible==2 &&
                    !(op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT));
            };
            if (!plain(after) || after.ins->mnemonic!=ZYDIS_MNEMONIC_SUB) return false;
            const auto before=read(i-1);
            if (!plain(before)) return false;
            const auto &a=after.operands[0],&b=after.operands[1];
            const auto &src=before.operands[0],&amount=before.operands[1];
            if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.reg.value!=ZYDIS_REGISTER_RSP ||
                b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value!=ZYDIS_REGISTER_RAX ||
                src.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (src.reg.value!=ZYDIS_REGISTER_RAX && src.reg.value!=ZYDIS_REGISTER_EAX) ||
                amount.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || (amount.imm.value.u&15) ||
                (before.ins->mnemonic!=ZYDIS_MNEMONIC_AND && before.ins->mnemonic!=ZYDIS_MNEMONIC_MOV) ||
                !verified_stack_descent(image,call.target)) return false;
            return true;
        };
        locals.space=frame.outgoing();
        if (writes && locals.space>=first+16) writes->resize(points.size());
        else writes=nullptr;
        // Address-mask-only changes have their own allowance. A change
        // to any ordinary fact, even on the same edge, pays in full.
        const auto n=static_cast<unsigned>(points.size());
        AbiBudget ordinary{n*8+256},addresses=ordinary;
        CallProof proof(n);
        const auto advance=[&](unsigned id,State &state,bool auxiliary) {
            const auto &block=cfg.blocks[id];
            auto &work=auxiliary ? addresses : ordinary;
            if (!work.spend(block.last-block.first+1)) return false;
            State::Pushed top;
            ScalarExponent classifier;
            bool moves=!id && !window && !frame.probe_call &&
                       cfg.predecessors(id).empty() && !cfg.has_extra_entry(entry);
            for (auto i=block.first;i<=block.last;++i) {
                auto &point=points[i];
                const auto &op=ops[i];
                if (op.flow==Flow::Call && !point.tested && i>block.first && i<block.last) {
                    point.tested=true;
                    if (descent(i)) point.preserves=points[i+1].descent=true;
                }
                if (op.flow==Flow::Call && !point.preserves && op.ip>=frame.body &&
                    op.length==5 && op.target!=UINT32_MAX) {
                    if (following) following_site(*following,op,state);
                    if (sites) {
                        if (!state.closed || state.skew || state.room<first) sites->erase(op.ip);
                        else if (sites->size()<4096 || sites->contains(op.ip))
                            sites->insert_or_assign(op.ip,register_setup(state));
                    }
                    if (state.argument(0).bits && state.room>=first+8) {
                        if (out.size()>=1024 && !out.contains(op.ip)) return false;
                        out.insert_or_assign(op.ip,Submission{state,moves});
                    } else out.erase(op.ip);
                }
                if (imports && point.op && op.flow==Flow::Call && !point.op->direct &&
                    op.ip>=frame.body && !point.preserves)
                    import_site(image,op.ip,*point.op,state,*imports);
                if (op.flow==Flow::Call || point.interrupt || point.preserves || point.descent) {
                    moves=false;
                    state.tested_scalar={};
                    classifier={};
                }
                if (point.interrupt) {
                    // A normal resume still has the interrupted frame.
                    // No old register definition or stack submission is
                    // valid, and we cannot repair an already lost frame.
                    top={};
                    const auto room=state.room;
                    const auto closed=state.closed;
                    state.uncertain();
                    state.room=room;
                    state.closed=closed;
                } else if (frame.probe_call && op.ip==frame.probe_call+5) {
                    // The checked prologue pairs the probe with its
                    // register-sized allocation. Do not treat this as
                    // an unrelated runtime change of stack origin.
                    state.adjust(-static_cast<int>(frame.bytes));
                } else if (point.descent) {
                    state.dynamic_base();
                } else if (point.preserves) {
                    top={};
                    state.guard=0;
                    state.condition={};
                } else if (op.ip!=frame.probe_call) {
                    const auto physical=read(i);
                    if (!physical) return false;
                    if (moves) moves=i<32 && Submission::move_only(physical,op.ip<frame.body);
                    if (point.op && base && op.flow!=Flow::Call)
                        state.tested_scalar.step(classifier,op.ip,physical);
                    state.step(image,op,point.op,physical,top,locals,proof,writes ? &(*writes)[i] : nullptr);
                }
                if (following && op.flow==Flow::Call)
                    state.previous=!point.preserves && !point.interrupt && op.ip>=frame.body &&
                        op.length==5 && op.target!=UINT32_MAX ? op.ip : 0;
                const auto next=op.ip+op.length;
                if (next==frame.body) {
                    state.stack={};
                    state.above=false;
                    state.clobber_from=outside;
                    state.frame_unknown=state.unknown_submission=false;
                    state.room=frame.outgoing();
                    // MSVC may set up a nonvolatile RBP as a private
                    // base before SUB, without an unwind SET_FPREG.
                    // A MOV into RBP can precede further pushes.
                    // Keep the original limit below those saves.
                    const auto base=bias!=outside ? bias : state.address[5];
                    state.frame_limit=static_cast<int>(frame.bytes);
                    if (base>=0 && base<=state.entry_sp) state.frame_base=base;
                }
            }
            const auto &last=cfg.instructions[block.last];
            return last.stops() || block.fall!=FunctionCFG::absent || (padded && last.ip+last.length==frame.end);
        };
        return abi_inputs<State>(cfg,0,unsigned(cfg.blocks.size()),State{},ordinary.remaining,advance,
            nullptr,AbiNormalEntry{},&shared,8192+unsigned(shared.first.size()));
    }
};

// There is one placement per ordinal on Win64. Never concatenate
// register banks or let a store decide the floating-point convention.
WinStackUse proposal(const CallInputs &in,bool recursion=false) {
    if (in.encoded || in.alternatives || in.bounded_body || in.caller_trial || in.empty_trial ||
        in.count>4 || (!recursion && in.trial.recursive)) return {};
    if (in.stack_use) return in.stack_use;
    WinStackUse use;
    if (in.trial && in.trial.stack[0]) {
        use.stack=in.trial.stack;
        use.bits=in.trial.bits;
        use.vectors=in.trial.vectors;
        use.untyped=in.trial.typed_setup;
        use.relayed=in.trial.relayed;
        use.open=in.trial.open();
    } else if (in.resolved && in.stack[0] && in.count==4 && !in.unresolved) {
        use.stack=in.stack;
        use.vectors=in.vectors;
        for (unsigned i=0;i<4;++i) use.bits[i]=static_cast<Byte>(in.bits[i]);
    } else return {};
    use.floating=in.stack_floating;
    use.count=static_cast<Byte>(std::ranges::find(use.stack,0)-use.stack.begin());
    return use;
}

// The first slot past the observed inputs is often a local object.
// Only an address reaching a real pointer argument explains it.
// A read of the local by the caller alone does not suffice.
bool separate_object(const State &s,const WinStackUse &use,unsigned slot) {
    const auto start=int(first+8*slot);
    for (unsigned i=0;i<4;++i) {
        if (use.bits[i]==64 && !(use.vectors&(1u<<i)) && !(use.relayed&(1u<<i)) &&
            s.address[bank[i]]==start) return true;
    }
    for (unsigned i=0;i<use.count;++i)
        if (use.stack[i]==64 && s.argument(i).pointer==start) return true;
    return false;
}

struct Binding {
    WinStackUse use;
    unsigned missing=0,holes=0,fresh=0;
    Byte competing=0;
    unsigned single_sources=0;
    bool peer=false,restores_next=false,open_tail=false,stale_bank=false;
    bool checked_reload=false,open_reload=false,addressed=false,shifted=false;
    bool compared_relay=false,assumed_frame=false;

    // A lookup key can remain unchanged after a comparison. It
    // must be a fresh dword on every path, with no competing bank
    // or possible frame setter. The checked transfer in the target
    // and two complete caller groups must corroborate it separately.
    bool compared_group(const State &s,const WinEntryReads &audit) const {
        const auto key=unsigned(use.relayed);
        if (!std::has_single_bit(key) || !(s.compared&key) || !s.reset || s.assigned!=15 ||
            s.continuous!=(15u^key) || s.unknown_submission || s.unbounded_store ||
            use.open || use.check_return || use.setters || !use.count ||
            !audit.independent_return || !audit.scalar_result || audit.indexed ||
            !(audit.untraced&key) || !(audit.through&key)) return false;
        for (unsigned i=0;i<4;++i) {
            const auto &r=s.regs[i];
            const bool relay=key==(1u<<i);
            if (r.integer_live==relay || r.vector_live || r.possible_scalar || r.written!=use.bits[i] ||
                r.fresh<use.bits[i] || (relay && (use.bits[i]!=32 || audit.gpr[i]!=15 || audit.demanded[i])))
                return false;
        }
        for (unsigned i=0;i<use.count;++i) {
            if (!s.argument(i).exact(use.stack[i])) return false;
        }
        return !s.argument(use.count).possible;
    }

    // A spill followed by a same-register reload is evidence
    // against an extra argument. Conversely, a genuinely unused
    // trailing position needs independent matching preparations.
    void continuation(const Image &image,const FunctionCode &code,U32 pc,const State &s,
                      const LocalSlots &locals) {
        const auto n=unsigned(use.count);
        if (!n || n>slots || !s.closed || s.skew ||
            use.physical || use.discover || use.relayed || use.untyped || use.gaps ||
            use.setters || code.windowed || !code.partial.empty()) return;
        const auto &v=s.argument(n);
        if (!v.possible || !v.writer || v.mixed || v.used || v.bits<32 || separate_object(s,use,n))
            return;
        const auto follow=stack_continuation(image,code,pc,v.writer,first+8*n,v.bits);
        if (follow==StackContinuation::Restored) {
            if (use.open) {
                // A checked save does not by itself bound an open
                // prototype. Another caller must establish exactly
                // this extent without the additional spill.
                if (!v.source || s.unplaced(n) || n==slots || s.argument(n+1).possible) return;
                peer=open_reload=true;
            } else checked_reload=s.unplaced(n);
            restores_next=true;
            return;
        }
        if (use.open) return;
        // The same register can be restored only on the success arm.
        // Require an exact store, unchanged base and an independent
        // complete width audit, even for an apparently known layout.
        if (follow==StackContinuation::Unknown && v.source && !v.aliased &&
            guarded_stack_reload(image,code,pc,v.writer,first+8*n,v.bits,
                                 s.address[5]==s.frame_base ? s.frame_base : -1)) {
            checked_reload=restores_next=true;
            return;
        }
        if (s.unplaced(n)) return;
        if (follow!=StackContinuation::Unknown || use.declared || n==slots || !locals.available(s.room,n) ||
            s.room<first+8*(n+1) || s.argument(n+1).possible || s.unplaced(n+1)) return;
        for (unsigned i=0;i<n;++i) if (!use.stack[i]) return;
        use.stack[n]=v.bits;
        ++use.count;
        holes=1u<<n;
    }

    // An untyped caller sometimes initializes only the low byte of
    // a slot loaded with MOV r32 by another compiler. This is safe
    // only if *all* uses of the entry value fit in those bytes.
    bool needs_lanes(const State &s) const {
        if (use.declared) return false;
        for (unsigned i=0;i<use.count;++i) {
            const auto bits=s.argument(i).bits;
            if (bits && bits<use.stack[i] && !(use.floating&(1u<<i))) return true;
        }
        return false;
    }

    void restrict_lanes(const State &s,const WinEntryReads &audit) {
        if (use.declared || !audit.complete || !audit.normal || audit.escaped) return;
        for (unsigned i=0;i<use.count;++i) {
            const auto &cell=s.argument(i);
            auto &bits=use.stack[i];
            if (!cell.bits || cell.bits>=bits || cell.mixed || ((use.floating|audit.floating)&(1u<<i)) ||
                WinEntryReads::physical_width(audit.bytes[i])!=bits) continue;
            const auto needed=WinEntryReads::physical_width(audit.needed[i]);
            if (needed && needed<=cell.bits) bits=cell.bits;
        }
    }

    bool match(const State &s,const CallInputs &in,unsigned carried=0,bool at_site=false) {
        if (!use.count || use.count>slots || (!restores_next && s.argument(use.count).possible &&
            !separate_object(s,use,use.count))) return false;
        return match_inputs(s,in,carried,at_site);
    }

    // This does not settle whether a trailing slot is also an input.
    bool match_inputs(const State &s,const CallInputs &in,unsigned carried=0,bool at_site=false) {
        const auto &trial=in.trial;
        const auto group=(15u&~use.vectors)|(unsigned(use.vectors)<<4);
        const bool complete_group=s.common==group && s.recent==group && !s.duplicates &&
            !use.untyped && !use.physical && !use.gaps && !use.relayed && !use.setters &&
            std::ranges::all_of(use.bits,[](Byte width){return width!=0;});
        if (!use.count || use.count>slots || s.room<first+8*use.count || !s.closed || s.skew) return false;
        // An unresolved write discards every potentially affected slot.
        // A later complete submission on all paths proves those bytes
        // again, but does not settle the end of an open prototype. A
        // separate caller must establish the same extent in that case.
        open_tail=s.unplaced(use.count) && use.open && !use.declared;
        const bool joined=at_site && open_tail && complete_group && !use.vectors && !use.floating &&
            !s.unbounded_store && s.assigned==15 && s.continuous==15 && !s.argument(use.count).possible;
        for (unsigned i=0;i<use.count;++i) {
            const auto &cell=s.argument(i);
            if (!cell.bits || cell.bits<use.stack[i]) return false;
            if (open_tail && (cell.mixed || cell.used || !use.stack[i] || separate_object(s,use,i) ||
                (!cell.writer && !(joined && cell.submitted(use.stack[i]))))) return false;
            if ((use.dword_records&(1u<<i)) && (cell.bits!=32 || cell.mixed)) return false;
            if (use.gaps&(1u<<i)) {
                if (cell.mixed || cell.used || !cell.writer || separate_object(s,use,i)) return false;
            } else if (!use.stack[i]) {
                // A later read fixes this position. An unrelated spill
                // or another branch's store does not establish its type.
                if (cell.mixed || cell.used || !cell.writer || cell.bits<32 ||
                    separate_object(s,use,i)) return false;
                use.stack[i]=cell.bits;
                holes|=1u<<i;
            } else if (!use.declared && !cell.mixed && !(use.floating&(1u<<i)) &&
                       use.stack[i]<32 && cell.bits==32 && (cell.literal>=32 || !cell.literal)) {
                // Narrow consumers do not prove a narrow source type.
                // Preserve an unambiguous physical dword submission.
                use.stack[i]=32;
            }
        }
        for (unsigned i=0;i<4;++i) {
            const auto bit=1u<<i;
            const auto &r=s.regs[i];
            if (s.reset && !use.physical && !use.gaps && !use.untyped && !r.integer_live && !r.vector_live &&
                s.prior.covers(bit,use.bits[i],use.vectors&bit,s.assigned,s.duplicates)) {
                fresh|=bit;
                continue;
            }
            if (!use.bits[i]) {
                missing|=bit;
                if (!(use.vectors&bit) && r.written>=32 && !r.vector_live) use.bits[i]=r.written;
                else if (!r.integer_live && std::has_single_bit(r.typed)) {
                    use.bits[i]=static_cast<Byte>(32*r.typed);
                    use.vectors|=static_cast<Byte>(bit);
                } else return false;
            }
            if (use.vectors&bit) {
                const auto precision=use.bits[i]/32;
                if (use.bits[i]!=32 && use.bits[i]!=64) return false;
                if (r.integer_live) {
                    if (!complete_group) return false;
                    stale_bank=true;
                }
                if (r.xmm&precision) {
                    if ((use.untyped&bit) && !(r.typed&precision)) peer=true;
                    fresh|=bit;
                } else {
                    // A recursive loop can alternate an incoming lane
                    // and a new computation on separate predecessors.
                    // Keep the intersection of usable precisions only
                    // for an independently verified input to the owner.
                    const bool proven=(carried&bit) && (r.xmm_cover&precision) &&
                                      !r.integer_live && !(s.duplicates&bit);
                    if ((!proven && (!r.inherited || use.open)) || (use.untyped&bit) ||
                        missing || (trial.required&bit)) return false;
                }
            } else {
                if (r.bits<use.bits[i]) return false;
                if (r.vector_live) {
                    if (!complete_group) {
                        // A fresh integer and a residual vector at one
                        // ordinal are a conflict. Only this call may
                        // discharge it by proving all integer consumers
                        // and the absence of the competing vector.
                        if (!at_site || r.possible_scalar || s.duplicates || use.open || use.physical ||
                            use.vectors || use.floating || use.untyped || use.setters ||
                            use.gaps || use.relayed) return false;
                        competing|=static_cast<Byte>(16u<<i);
                    }
                    stale_bank=true;
                }
                if (r.fresh>=use.bits[i]) fresh|=bit;
            }
        }
        if (stale_bank && (holes || fresh!=15)) return false;
        if (use.physical && (missing || holes || use.gaps || use.setters)) return false;
        const auto pending=(trial.required|in.required|missing|use.setters)&~fresh;
        if (pending) {
            // An untouched argument is meaningful only in a real
            // forwarding wrapper. A peer cannot fill an unused gap.
            // Exact named positions may also arrive unchanged in a
            // wrapper that forwards an incoming stack argument.
            const auto named=use.declared && !use.gaps ? use.setters : 0u;
            const auto allow=s.original()&(trial.forwardable|trial.relayed|named)&
                ~(missing|use.vectors|in.required);
            if (use.open || use.physical || (pending&~allow)) return false;
            bool forwarded=false;
            for (unsigned i=0;i<use.count;++i) {
                const auto &slot=s.argument(i);
                if (slot.forwarded && !slot.mixed && !slot.used && slot.bits>=use.stack[i] &&
                    !separate_object(s,use,i)) forwarded=true;
            }
            if (!forwarded) {
                // A verified complete/base lifetime alias may insert
                // arguments before another incoming pointer. Its stack
                // tail can consist entirely of new values. Require the
                // actual register move plus a new definition at the
                // source ordinal. The caller must recheck the complete
                // bank against independent callee reads below.
                if ((pending&~trial.forwardable) || use.vectors || use.relayed || trial.peers ||
                    s.reset || s.unplaced(use.count) || s.unbounded_store || s.duplicates ||
                    s.assigned!=fresh || s.continuous!=fresh || (pending|fresh)!=15) return false;
                for (unsigned i=0;i<4;++i) {
                    const auto from=s.regs[i].copied;
                    if (from && from<=i && (fresh&(1u<<(from-1))) && use.bits[i]==64)
                        shifted=true;
                }
                if (!shifted) return false;
                for (unsigned i=0;i<use.count;++i) {
                    const auto &cell=s.argument(i);
                    if (!cell.writer || cell.used || cell.mixed || separate_object(s,use,i)) return false;
                }
            }
        }
        if (use.discover) {
            // A second projection is missing the normal probe's
            // bank validation. It must not contradict a positive
            // width, existing assignment or floating position.
            for (unsigned i=0;i<in.count;++i) {
                if (in.bits[i] && (in.bits[i]>use.bits[i] ||
                    ((in.vectors^use.vectors)&(1u<<i)))) return false;
            }
        }
        if (trial.site_only && !(fresh&~use.vectors)) return false;
        if ((holes&(1u<<(use.count-1))) && !independent(s)) return false;
        if (open_tail && (use.physical || use.untyped || use.gaps || std::popcount(fresh)<2)) return false;
        peer|=open_tail || missing || holes || (use.open && !use.declared && std::popcount(fresh)<2) ||
            (trial.peers && (trial.required&~trial.relayed) && trial.required!=15u);
        return true;
    }

    bool prepared(const State &s) const {
        if (fresh!=15 || use.untyped) return false;
        for (unsigned i=0;i<use.count;++i) {
            const auto &slot=s.argument(i);
            if (!slot.writer || slot.used || slot.mixed || separate_object(s,use,i)) return false;
        }
        return true;
    }

    // A callee can have an unclassified result on one arm and a
    // receiver check followed by a non-writing return on another.
    // Resolve only the result-buffer ambiguity of an already matched
    // group. Preserve its exact widths and its open extent.
    bool tested_receiver(const State &s,const WinEntryReads &audit,const WinStackUse &in) const {
        if (!in.check_return || in.physical || !in.open || in.declared || in.discover || in.recheck ||
            in.vectors || in.floating || in.relayed || in.bits!=use.bits || in.stack!=use.stack ||
            !audit.tested_receiver_exit || !audit.independent_return || !(audit.prior_contents&1) ||
            audit.modified || audit.self_call || audit.escaped || audit.indexed ||
            audit.bytes!=audit.needed || peer || !s.reset || s.assigned!=15 || s.duplicates ||
            s.frame_unknown || s.unbounded_store || s.escaped || s.argument(use.count).possible ||
            !independent(s) || !audit.observed_positions(in,1)) return false;
        for (unsigned i=0;i<4;++i) {
            const auto &r=s.regs[i];
            if (r.fresh<use.bits[i] || r.written<32 || r.vector_live) return false;
        }
        for (unsigned i=0;i<use.count;++i) {
            const auto &cell=s.argument(i);
            if (cell.aliased || cell.bits!=use.stack[i]) return false;
        }
        return true;
    }

    bool independent(const State &s) const {
        return !s.unplaced(use.count) && prepared(s);
    }

    // A wrapper can leave a prefix of the original GPRs untouched.
    // Never substitute a possible incoming value for a definition
    // lost on a branch or at an intervening call. The entire stack
    // group must consist of distinct, unambiguous submissions.
    enum class IntegerGroup { Prefix, Caller, Recursion, Demanded, Physical };
    bool integer_group(const State &s,IntegerGroup kind,unsigned consumers=0) {
        const bool demanded=kind==IntegerGroup::Demanded;
        const bool physical=kind==IntegerGroup::Physical;
        const auto n=unsigned(use.count);
        if (!n || n>slots || !s.closed || s.skew || s.room<first+8*n || s.unbounded_store || s.duplicates ||
            use.vectors || use.floating || use.untyped || use.gaps || use.setters ||
            use.declared || use.discover || use.physical || use.relayed || use.check_return ||
            (!physical && s.argument(n).possible && !separate_object(s,use,n))) return false;
        const unsigned incoming=s.original()&~s.assigned;
        if ((kind==IntegerGroup::Prefix || demanded) &&
            (!incoming || incoming==15 || (incoming&(incoming+1)))) return false;
        if (kind==IntegerGroup::Recursion || physical) {
            // A closed recursive entry fixes the extent. Physical
            // evidence leaves it open. Both need fresh stores.
            if (incoming || s.common!=15 || s.recent!=15) return false;
        } else if ((incoming && s.reset) || s.frame_unknown || s.unplaced(n)) return false;
        const auto group=15u^incoming;
        // An actual consumer can use a fresh register after a
        // non-destructive read. Still require a complete setter on
        // every path and no writes in the competing vector bank.
        if ((s.assigned&15u)!=group) return false;
        if (demanded) {
            if (s.common!=group || s.recent!=group || s.unknown_submission || s.argument(n).possible)
                return false;
            consumers=group;
        } else if ((s.continuous|consumers)!=group) return false;
        for (unsigned i=0;i<4;++i) {
            const auto &reg=s.regs[i];
            const auto width=use.bits[i];
            if ((width!=32 && width!=64) || reg.vector_live || reg.bits<width) return false;
            if (incoming&(1u<<i)) {
                if (reg.integer_live || reg.fresh || reg.written) return false;
            } else if ((!reg.integer_live && !(consumers&(1u<<i))) ||
                       reg.fresh<width || reg.written<32) return false;
        }
        for (unsigned i=0;i<n;++i) {
            if (physical && !use.stack[i]) continue;
            const auto &cell=s.argument(i);
            if ((cell.bits!=32 && cell.bits!=64) || separate_object(s,use,i) ||
                !(physical ? cell.submitted(use.stack[i]) : cell.exact(use.stack[i]))) return false;
        }
        fresh=group;
        return true;
    }

    // A complete group of stores does not close an open prototype.
    // Publish only physical positions also read before a clobber
    // in the callee. Missing middle positions remain missing.
    bool observed_stores(const State &s,const WinEntryReads &reads,const CallInputs &layout) {
        if (!use.open || !use.stack[0] || use.count>=slots || !reads.normal || !reads.independent_return ||
            reads.indexed || reads.self_call || reads.conflict || reads.returned_storage ||
            reads.floating || reads.bytes!=reads.needed) return false;
        const auto &next=s.argument(use.count);
        if (next.possible) {
            // An adjacent spill may itself be another argument.
            // Publish only the prefix fetched before the first barrier.
            if (s.unplaced(use.count) || s.frame_unknown || !next.writer || !next.submitted(64) ||
                next.literal || next.source || (layout.trial && !layout.trial.site_only) ||
                layout.trial.required || layout.trial.holes || layout.required ||
                reads.initial!=reads.bytes || !reads.observed_positions(use,0)) return false;
        } else if (!open_tail || reads.escaped || layout.trial) return false;
        unsigned consumers=0;
        for (unsigned i=0;i<4;++i) {
            if (reads.xmm[i] || WinEntryReads::physical_width(reads.gpr[i])!=use.bits[i]) return false;
            if (next.possible && !s.unknown_submission && reads.demanded[i]==reads.gpr[i]) consumers|=1u<<i;
        }
        bool joined=false;
        for (unsigned i=0;i<use.count;++i) {
            if (reads.bytes[i] && !use.stack[i]) return false;
            if (WinEntryReads::physical_width(reads.bytes[i])!=use.stack[i]) return false;
            joined|=use.stack[i] && !s.argument(i).writer;
        }
        if ((!joined && !next.possible) || !integer_group(s,IntegerGroup::Physical,consumers)) return false;
        // A table-path witness can fill interior physical positions
        // only after the original group has passed on its own.
        if (reads.table_addresses && !(reads.table_addresses>>use.count)) {
            Binding candidate{use};
            for (auto bits=unsigned(reads.table_addresses);bits;bits&=bits-1)
                candidate.use.stack[std::countr_zero(bits)]=64;
            if (candidate.integer_group(s,IntegerGroup::Physical,consumers)) use=candidate.use;
        }
        use.physical=true;
        return true;
    }

    WinCallTrial evidence(const CallInputs &in,const State &s) const {
        WinCallTrial result;
        result.bits=use.bits;
        result.stack=use.stack;
        result.vectors=use.vectors;
        result.required=static_cast<Byte>((missing|in.required|in.trial.required)&~use.vectors);
        result.typed_setup=use.untyped;
        result.holes=static_cast<std::uint16_t>(holes);
        result.projected=open_tail || independent(s);
        result.peers=true;
        return result;
    }

    void apply(const State &s,CallInputs &in,Known &call) const {
        CallInputs result;
        result.count=4;
        std::copy(use.bits.begin(),use.bits.end(),result.bits.begin());
        result.stack=use.stack;
        // A narrow use does not prove that the other half of a
        // qword is padding. If the register feeding the store is
        // gone, retain the width of the actual memory operation.
        // Do not change a declared type or a scalar FP lane.
        if (!use.declared) for (unsigned i=0;i<use.count;++i) {
            if (!use.stack[i]) continue;
            const auto &v=s.argument(i);
            if (!v.mixed && v.bits==64 && v.writer && !v.source && !v.literal &&
                !(use.floating&(1u<<i)) && !in.promoted_stack[i])
                result.stack[i]=64;
        }
        result.stack_floating=use.floating;
        result.vectors=use.vectors;
        result.resolved=!use.physical;
        result.promoted_stack=in.promoted_stack;
        in=result;
        call.count=4;
        call.vectors=use.vectors;
        call.inputs=15;
        call.prepared=static_cast<Byte>(use.physical ? fresh|(15u&~use.relayed) : fresh);
        call.incomplete=use.physical;
        call.assumed_frame=assumed_frame;
        call.observed=true;
        call.stack=result.stack;
        call.stack_floating=use.floating;
        Known::Literals literals;
        for (unsigned i=0;i<4;++i) {
            const auto bit=1u<<i;
            if ((use.vectors&bit) || !(s.constants&(1u<<bank[i]))) continue;
            literals.values[i]=s.constant[bank[i]];
            literals.mask|=bit;
        }
        if (literals.mask) call.literals=std::make_shared<Known::Literals>(literals);
        Known::PreparedValues values{};
        bool any=false;
        for (unsigned i=0;i<use.count;++i) {
            if (!use.stack[i]) continue;
            const auto &slot=s.argument(i);
            auto &v=values[i];
            if (slot.literal>=use.stack[i]) {
                const auto written=slot.literal==slot.bits && !slot.mixed ? slot.bits : Byte{};
                v={Value::Number,truncate(slot.value,written ? written : use.stack[i]),written};
                if (use.physical && written && slot.source) v.writer=slot.writer;
                any=true;
            } else if (!slot.mixed && use.stack[i]==64 && slot.pointer>=0) {
                v={Value::Address,static_cast<U64>(slot.pointer)};
                if (use.physical) v.writer=slot.writer;
                any=true;
            } else if (slot.source && !slot.mixed && (slot.source<=16 ||
                       (use.stack[i]>=32 && (slot.scalar || (use.floating&(1u<<i)))))) {
                // Low bits copied with MOVD/Q do not acquire a scalar
                // type unless the callee has a numeric consumer.
                if (slot.source<=16) {
                    v={Value::Register,static_cast<U64>(ZYDIS_REGISTER_RAX+slot.source-1),slot.bits};
                    v.writer=slot.writer;
                    v.single_source=(single_sources&(1u<<i))!=0;
                } else v={Value::Vector,static_cast<U64>(slot.source-17),slot.bits};
                any=true;
            } else if (slot.writer && !slot.mixed) {
                v={Value::Store,0,slot.bits};
                v.writer=slot.writer;
                any=true;
            } else if (!slot.mixed && slot.bits>use.stack[i]) {
                v.write_bits=slot.bits;
                any=true;
            }
        }
        for (unsigned i=0;i<4;++i) {
            if (!(use.vectors&(1u<<i)) || s.scalar_bits[i]<use.bits[i]) continue;
            const auto value=truncate(s.scalar[i],use.bits[i]);
            if (Image::float_text(value,use.bits[i]).empty()) continue;
            values[Known::xmm_base+i]={Value::Scalar,value};
            any=true;
        }
        if (any) call.prepared_values=std::make_shared<Known::PreparedValues>(values);
        else call.prepared_values.reset();
    }
};

// Project a real caller state at a loader-verified fixed import.
// Unlike an inferred private signature, there is no unknown final
// ordinal here. An adjacent local spill therefore neither adds an
// argument nor invalidates the declared bank.
void import_site(const Image &image,U32 pc,const FunctionOp &op,const State &s,ImportedSites &sites) {
    if (op.ins.operand_count_visible!=1 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        op.ops[0].mem.base!=ZYDIS_REGISTER_RIP || op.linked() || op.no_return) return;
    sites.erase(pc);
    if (!s.closed || s.skew || s.room<first || op.indirect_entry || op.non_branch_entry ||
        op.remote_label) return;
    const auto name=ordinary_import_target_name(image,pc,op.ins,op.ops[0]);
    if (name.empty()) return;
    auto signature=win64_header_inputs(name,(s.room-first)/8);
    if (!signature.resolved) return;
    const auto mask=static_cast<Byte>((1u<<signature.count)-1u);
    if (s.duplicates&mask) return;
    Known::Literals constants;
    for (unsigned i=0;i<signature.count;++i) {
        const auto width=signature.bits[i];
        const auto &reg=s.regs[i];
        if (reg.fresh<width || reg.bits<width) return;
        if (s.constants&(1u<<bank[i])) {
            constants.mask|=1u<<i;
            constants.values[i]=truncate(s.constant[bank[i]],width);
        }
    }
    Byte count=0;
    while (count<signature.stack.size() && signature.stack[count]) {
        if (s.argument(count).bits<signature.stack[count]) return;
        ++count;
    }
    auto &call=sites[pc];
    if (count) {
        Binding checked{};
        for (unsigned i=0;i<4;++i) checked.use.bits[i]=static_cast<Byte>(signature.bits[i]);
        checked.use.count=count;
        checked.use.stack=signature.stack;
        checked.use.declared=true;
        checked.fresh=mask;
        checked.apply(s,signature,call);
    }
    call.count=signature.count;
    call.inputs=call.prepared=mask;
    call.observed=call.fixed_import=true;
    call.literals=constants.mask ? std::make_shared<Known::Literals>(constants) : nullptr;
}
} // namespace

// Reuse the caller projection for a closed independent owner. This
// path cannot request another peer or use another call as a prototype.
struct StackCallCache {
    RegisterSites sites;
    LocalSlots locals;
    Submissions submissions;
    std::vector<U32> self_sites;

    bool project(WinSubmissions caller,bool registers,ImportedSites *imports=nullptr,
                 FollowingSites *next=nullptr,std::vector<SubmissionWrite> *writes=nullptr) {
        const bool valid=caller.run(submissions,registers ? &sites : nullptr,imports,next,writes);
        locals=caller.locals;
        if (valid) self_sites=std::move(caller.self_sites);
        else {
            sites.clear();
            submissions.clear();
            if (imports) imports->clear();
        }
        return valid;
    }
};

// An adjacent aggregate can be initialized before a guard, carried
// past the argument setup and then passed by address to the next
// helper. This is weaker evidence than a fresh competing setup. Do
// not count this owner on *either* side of an otherwise exact trial.
// In particular, never retract a longer group independently witnessed
// by the reverse scan. Charge all direct consumers to one owner budget.
static void later_objects(const Image &image,std::span<const FlowInstruction> ops,
                          StackCallCache &cache,const FollowingSites &next) {
    unsigned work=win64_read_limit+win64_relay_limit;
    for (const auto &[pc,site]:next) {
        const auto it=cache.submissions.find(site.previous);
        if (it==cache.submissions.end() || !site.target || site.target==ops.front().ip ||
            (image.has_entry() && site.target==image.pe.entry_rva) ||
            image.vectorcall_entry(site.target) || image.go_code(site.target)) continue;
        const auto &s=it->second;
        if (s.room!=site.room || !s.closed || s.skew || s.frame_unknown || s.unbounded_store ||
            s.duplicates || (s.common&15)!=15 || (s.recent&15)!=15) continue;
        for (unsigned i=0;i<4;++i) {
            const auto n=unsigned(site.pointers[i]);
            if (!n || n>=slots || s.unplaced(n)) continue;
            const auto &v=s.argument(n);
            const auto end=first+8*(n+1);
            if (!v.writer || v.bits!=64 || v.used || v.mixed || v.aliased || v.pointer<=int(end) ||
                v.pointer>=int(s.room) || !s.argument(n+1).possible) continue;
            auto earliest=site.previous;
            for (unsigned j=0;j<n;++j) earliest=std::min(earliest,s.argument(j).writer);
            if (earliest<=v.writer || earliest>=site.previous) continue;
            const auto first_op=std::ranges::lower_bound(ops,v.writer,{},&FlowInstruction::ip);
            if (first_op==ops.end() || first_op->ip!=v.writer) continue;
            bool split=false;
            auto p=first_op;
            for (;p!=ops.end() && p->ip<site.previous;++p) {
                if (!work) return;
                --work;
                if (p->flow==Flow::Next) continue;
                if (p->flow!=Flow::Conditional || p->target<=site.previous ||
                    p->target==UINT32_MAX || p->ip>=earliest) break;
                split=true;
            }
            if (!split || p==ops.end() || p->ip!=site.previous || p->target==site.target) continue;
            if (work<=win64_relay_limit) return;
            --work;
            const auto piece=image.runtime_piece(site.target);
            if (!piece || piece->handler_flags) continue;
            auto child=cached_stack_reads(image,site.target,work);
            if (!child.complete || !child.normal || child.escaped || child.conflict || child.indexed ||
                child.returned_storage || child.self_call || child.xmm[i] || child.gpr[i]!=255) continue;
            // A bare echo of the pointer through RAX is insufficient.
            // Require a dereference or an independent, closed relay.
            if (child.pointed_bits[i]!=64 && (child.through&(1u<<i)) && !child.untraced)
                win64_forwarded_reads(image,child,work);
            if (child.demanded[i]==255 && !child.xmm[i] &&
                (child.pointed_bits[i]==64 || (child.stored_inputs&(1u<<i))))
                it->second.by_address|=1u<<n;
        }
    }
}

static void project_peer(const Image &image,const FunctionCFG &cfg,bool registers,
                         std::shared_ptr<const StackCallCache> &cache,bool check_locals=false) {
    if (cache) return;
    auto saved=std::make_shared<StackCallCache>();
    cache=saved;
    const auto ops=cfg.instructions;
    if (ops.empty() || ops.size()>peer_instruction_limit) return;
    const FunctionCode empty{std::pmr::get_default_resource()};
    FollowingSites next;
    if (saved->project({image,empty,nullptr,ops.front().ip,&cfg},registers,nullptr,
                       check_locals ? &next : nullptr) && check_locals)
        later_objects(image,ops,*saved,next);
}

// A caller can keep one pointer in its original register. Require
// an actual dereference there and fresh definitions of every other
// position after the last split. This is weaker than a new group.
static bool pointer_peer(const WinRegisterSetup &s,const WinCallTrial &trial) {
    if (s.reset || s.duplicates || s.stack || s.unknown || s.frame_unknown ||
        s.xmm || trial.vectors || !trial.bits[1]) return false;
    const unsigned n=static_cast<unsigned>(std::ranges::find(trial.bits,0)-trial.bits.begin());
    const auto all=(1u<<n)-1;
    const auto passed=all&~s.assigned;
    if (!std::has_single_bit(passed) || (passed&trial.required) ||
        !(passed&s.accessed&s.original) || trial.bits[std::countr_zero(passed)]!=64 ||
        (s.assigned&~all) || !s.whole_group(all&~passed)) return false;
    for (unsigned i=0;i<n;++i)
        if (!(passed&(1u<<i)) && s.fresh[i]<trial.bits[i]) return false;
    return true;
}

RegisterPeer confirm_register_peer(const Image &image,const FunctionCFG &cfg,U32 pc,
                                   const WinCallTrial &trial,std::shared_ptr<const StackCallCache> &cache) {
    if ((trial && !trial.projected) || trial.stack[0]) return RegisterPeer::Unknown;
    project_peer(image,cfg,true,cache);
    const auto &sites=cache->sites;
    const auto it=sites.find(pc);
    if (it==sites.end()) return RegisterPeer::Unknown;
    const auto &s=it->second;
    if (!trial) {
        // RCX may still be a receiver. Preserve a split high
        // preparation as unresolved only where a separate arm
        // submitted nothing, and every still-live definition fed
        // a memory read. This site can never serve as a witness.
        if (trial.site_only && s.partial_stack) return RegisterPeer::Competing;
        // Include the first ordinal only if the target never relays
        // its receiver and has a separate accumulator on all exits.
        const unsigned stale=trial.projected && !s.unknown && !s.frame_unknown ? 15 : 14;
        if (trial.site_only && s.assigned && !(s.assigned&~stale) && s.unset_arm &&
            !((s.common|s.recent|s.continuous)&15) &&
            !(s.gpr&~s.dereferenced) && !s.stack && !s.xmm && !s.duplicates &&
            !s.prior.gpr && !s.prior.f32 && !s.prior.f64 &&
            (!s.unknown || s.indirect_only)) return RegisterPeer::Split;
        if ((trial.projected || trial.site_only) &&
            (s.stack || s.gpr || s.xmm || s.duplicates || (s.assigned&(trial.site_only ? 15 : 1))))
            return RegisterPeer::Competing;
        return s.empty_group() ? RegisterPeer::Group : RegisterPeer::Unknown;
    }
    if (pointer_peer(s,trial)) return RegisterPeer::Pointer;
    // Ordinary evidence always requires the entire group. Keep
    // forwarded pointers out of both the count and the fresh mask.
    if (s.stack || s.unknown || s.duplicates) return RegisterPeer::Unknown;
    unsigned group=0;
    for (unsigned i=0;i<4;++i) {
        const auto bits=trial.bits[i];
        if (!bits) break;
        const auto bit=1u<<i;
        if (trial.vectors&bit) {
            if ((bits!=32 && bits!=64) || !(s.typed[i]&(bits/32))) return RegisterPeer::Unknown;
            group|=bit<<4;
        } else {
            if (s.fresh[i]<bits) return RegisterPeer::Unknown;
            group|=bit;
        }
    }
    return s.whole_group(group) ? RegisterPeer::Group : RegisterPeer::Unknown;
}

bool confirm_forwarded_peer(const Image &image,const FunctionCFG &cfg,U32 pc,const WinCallTrial &trial,
                            unsigned count,std::shared_ptr<const StackCallCache> &cache) {
    const bool relay=trial.consumed_bank() && trial.projected && trial.required==15 && std::has_single_bit(trial.relayed);
    if ((trial.required && !relay) || trial.vectors || std::ranges::find(trial.bits,0)!=trial.bits.end()) return false;
    if (relay && (cfg.instructions.empty() || abi_at(image,cfg.instructions.front().ip).id!=AbiId::Win64 ||
        (image.has_entry() && image.pe.entry_rva==cfg.instructions.front().ip))) return false;
    project_peer(image,cfg,false,cache,trial.consumed_bank());
    const auto it=cache->submissions.find(pc);
    if (it==cache->submissions.end()) return false;
    const auto &s=it->second;
    const auto copied=s.forwarded_prefix(trial.stack,count);
    return relay ? copied==0 && !s.unknown_submission && !s.argument(count).possible : copied==count;
}

bool confirm_stack_peer(const Image &image,const FunctionCFG &cfg,U32 pc,
                        const WinCallTrial &trial,unsigned &seen,std::shared_ptr<const StackCallCache> &cache) {
    if (!trial.holes && !trial.projected) return false;
    project_peer(image,cfg,false,cache,trial.consumed_bank());
    const auto ops=cfg.instructions;
    const auto &out=cache->submissions;
    const auto it=out.find(pc);
    if (it==out.end()) return false;
    const auto &s=it->second;
    if (!s.closed || s.skew) return false;
    CallInputs input;
    input.trial=trial;
    Binding binding{proposal(input)};
    const auto n=binding.use.count;
    if (!n || n>slots || s.unplaced(n)) return false;
    const auto &extra=s.argument(n);
    if (extra.bits && extra.writer && !extra.used && !extra.mixed &&
        s.room>=first+8*(n+1) && !separate_object(s,binding.use,n)) {
        bool full=true;
        for (unsigned i=0;i<n;++i) full&=s.argument(i).bits>=trial.stack[i];
        if (full && trial.consumed_bank() && !trial.holes && trial.projected && trial.required==15 &&
            (s.by_address&(1u<<n))) {
            bool group=true;
            for (unsigned i=0;i<n;++i) {
                const auto &arg=s.argument(i);
                group&=!arg.mixed && !arg.used && arg.bits==trial.stack[i];
            }
            for (unsigned i=0;i<4;++i)
                group&=s.regs[i].fresh>=trial.bits[i] && !s.regs[i].vector_live;
            if (group) return false;
        }
        if (full) seen|=1u<<n;
        return false;
    }
    if ((trial.holes&(1u<<(n-1))) && !cache->locals.available(s.room,n-1)) return false;
    if (trial.consumed_bank() && !trial.holes && trial.projected && trial.required==15 &&
        !ops.empty() && !(image.has_entry() && image.pe.entry_rva==ops.front().ip) &&
        !image.vectorcall_entry(ops.front().ip) && !image.go_code(ops.front().ip) &&
        binding.integer_group(s,trial.bank==WinCallTrial::Bank::FirstLoad ?
            Binding::IntegerGroup::Demanded : Binding::IntegerGroup::Prefix)) return true;
    if (trial.bank==WinCallTrial::Bank::FirstLoad) return false;
    if (!binding.match(s,input) || std::popcount(binding.fresh)<2) return false;
    if ((!trial.holes || (trial.holes&(1u<<(n-1)))) && !binding.independent(s)) return false;
    for (auto mask=unsigned(trial.holes);mask;mask&=mask-1) {
        const auto i=std::countr_zero(mask);
        const auto &v=s.argument(i);
        if (!v.writer || v.mixed || v.used || v.bits!=trial.stack[i] ||
            separate_object(s,binding.use,i)) return false;
    }
    return true;
}

bool WinFrameInputs::object_bytes(int at,unsigned bytes) const {
    return !(frame_addresses&frame_words(at,bytes*8));
}

struct WinStackCalls::Index {
    StackCallCache local;
    const StackCallCache *snapshot=&local;
    std::vector<SubmissionWrite> writes;
    ImportedSites imports;
    unsigned work=16384,extra_work=8192,stack_peers=12;
    static constexpr unsigned nested_cost=15*win64_read_limit;
    unsigned frame_work=0;
    unsigned buffer_work=4096,address_work=2048;
    unsigned register_work=24576,register_peers=16,forward_work=12288,path_work=6144;
    unsigned table_work=16*win64_read_limit;

    // Charge every site, including hits in the image's read / peer
    // caches. A short, frequently repeated callee must not be penalized
    // merely for sharing its caller with many unrelated call sites.
    void allocate_work() {
        const auto count=static_cast<unsigned>(std::min<std::size_t>(snapshot->sites.size(),256));
        // Only sites with real outgoing slots can request a stack
        // audit. A single site needs one primary inspection and at
        // most two independent rechecks. Even a cached inspection can
        // spend the full entry limit. Account for that before walking
        // the caller so earlier sites cannot starve a later one.
        constexpr unsigned inspection=win64_read_limit+1;
        const auto stack=static_cast<unsigned>(std::min<std::size_t>(
            snapshot->submissions.size(),(UINT_MAX-16384u)/(2*inspection)));
        // Reserve an entry walk and an independent peer comparison
        // for every projected register site, including repeated calls.
        // The caller graph already bounds the number of sites. Hits
        // still cost the full walk, irrespective of earlier queries.
        const auto calls=static_cast<unsigned>(std::min<std::size_t>(
            snapshot->sites.size(),(UINT_MAX-24576u)/inspection));
        register_work+=inspection*calls;
        register_peers+=calls;
        forward_work+=inspection*calls;
        path_work+=32*count;
        work+=inspection*stack;
        extra_work+=2*inspection*stack;
        // Nested frame checks must not spend a later site's ordinary
        // proof budget. Charge them separately, once per submission.
        frame_work=nested_cost*std::min(stack,UINT_MAX/nested_cost);
        buffer_work+=32*stack;
        address_work+=64*stack;
        stack_peers+=stack;
    }
    std::optional<WinEntryReads> inputs(const Image &image,U32 target,bool extra,
                                        const FunctionCode *owner=nullptr,Byte relay=0) {
        auto &left=extra ? extra_work : work;
        if (!left || (extra && left<=win64_read_limit)) return {};
        --left;
        // Never cache a graph-assisted conclusion as an answer to a
        // different caller. A self edge is private to this index.
        return owner || relay ? win64_stack_reads(image,target,left,owner,relay) :
            cached_stack_reads(image,target,left);
    }

    Index(const Image &image,const FunctionCode &code,const CallWindow *window,U32 entry) {
        if (!window || !window->sources.stack_calls) {
            local.project({image,code,window,entry},true,
                          !window && image.import_directory.present ? &imports : nullptr,
                          nullptr,window ? nullptr : &writes);
            if (window) {
                window->sources.stack_bytes=sizeof(StackCallCache)+sizeof(U32)*local.self_sites.capacity()+
                    local.sites.size()*(sizeof(RegisterSites::value_type)+4*sizeof(void *))+
                    local.submissions.size()*(sizeof(Submissions::value_type)+4*sizeof(void *));
                window->sources.stack_calls=std::make_shared<StackCallCache>(std::move(local));
            }
        }
        if (window) snapshot=window->sources.stack_calls.get();
        allocate_work();
    }

    static WinPathInputs bounds(const WinRegisterSetup &s) {
        WinPathInputs inputs;
        for (unsigned i=0;i<4;++i) if ((s.literals&(1u<<i)) && s.fresh[i]==64) {
            inputs.mask|=1u<<i;
            inputs.values[i]=s.integer[i];
        }
        return inputs;
    }

    // Some scalar parameters travel through a home or a private
    // stack temporary indexed by another parameter. Specialize the
    // address arithmetic only when a concrete caller supplies that
    // selector. Never publish the resulting count in a target cache.
    std::optional<WinRegisterUse> specialize(const Image &image,U32 target,const CallInputs &layout,
                                            const WinEntryReads &all,const WinRegisterSetup &s) {
        if (!all.indexed || !s.literals || s.stack || s.duplicates || all.returned_storage ||
            all.escaped || all.self_call || layout.entry_reads || layout.stack_use.physical ||
            std::ranges::any_of(all.bytes,[](Byte v){return v!=0;})) return {};
        const auto inputs=bounds(s);
        if (!inputs.mask || path_work<=384) return {};
        --path_work;
        const auto reads=win64_path_reads(image,target,path_work,inputs);
        const auto use=reads.complete ? reads.register_inputs(image,target,layout) : WinRegisterUse{};
        if (!use.valid || !use.count || !use.closed || !use.corroborated) return {};
        const auto group=(1u<<use.count)-1;
        if ((s.gpr|s.xmm|inputs.mask)&~group) return {};
        for (unsigned i=0;i<4;++i) {
            const bool fp=use.vectors&(1u<<i);
            if (all.gpr[i] && (fp || i>=use.count)) return {};
            if (all.xmm[i] && (!fp || i>=use.count)) return {};
            if (i<use.count && !(fp ? s.lanes[i] : s.fresh[i])) return {};
        }
        bool extra=false;
        if (!use.match(s,extra) || extra) return {};
        return use;
    }

    // Keep a checked spill separate from both an outgoing submission
    // and a value that could have been reloaded by bypassing its save.
    struct Save {
        bool guarded=false;
        Byte restored=0;
    };

    // One register of the caller's own entry bank survived a branch
    // via a private slot. Check the unique reaching store and the
    // unconditional final reload into the very same ordinal.
    Byte entry_save(const Image &image,const FunctionCode &code,U32 pc,const State &state) {
        const auto &cell=state.argument(0);
        if (!cell.entry || !cell.used || cell.bits!=64 || cell.aliased ||
            cell.pointer!=outside || state.escaped || state.reset || state.unbounded_store ||
            state.frame_unknown || state.clobber_from!=outside || state.frame_limit<int(first+8) ||
            code.windowed || code.fragment || !code.partial.empty() || !code.local_dispatch_closed()) return 0;
        for (unsigned i=1;i<=slots;++i) if (state.argument(i).possible) return 0;
        const auto save=code.ops.find(cell.writer);
        auto at=code.ops.find(pc);
        if (save==code.ops.end() || at==code.ops.end() || save->first>=pc ||
            at->second.incoming || at->second.remote_label) return 0;
        const auto reg=win64_rsp_copy(save->second.ins,save->second.ops,false,first);
        if (reg==ZYDIS_REGISTER_NONE) return 0;
        const auto &cfg=function_cfg(image,code);
        const auto call=cfg.index_at(pc);
        Byte restored=0;
        Win64Setup::before(image,cfg,call,std::min(8u,call),register_work,[&](const Win64Setup &op) {
            if (op.flow.ip<=cell.writer || op.row->incoming || op.row->non_branch_entry ||
                op.row->remote_label || op.row->indirect_entry) return false;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) return true;
            const auto m=op.ins.mnemonic;
            const auto to=op.destination();
            if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_XOR) || to<0) return false;
            if (to==gpr_number(reg)) {
                if (win64_rsp_copy(op.ins,op.ops,true,first)==reg) restored=cell.entry;
                return false;
            }
            return op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER || op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        },&code);
        return restored;
    }

    // A shared call at a loop head may receive an unmodified entry
    // ordinal on one arm and a dereferenced local reload on another.
    // Confirm the same physical layout at a separate site. Neither
    // arm constitutes a fresh setter, nor a claim about pointer identity.
    bool carried_address(const FunctionCode &code,U32 target,const WinEntryReads &reads,
                         const WinRegisterUse &use,const WinRegisterSetup &s) {
        const unsigned kept=s.carried_address;
        if (!std::has_single_bit(kept) || !reads.table_body || !reads.complete || !reads.normal ||
            reads.conflict || reads.indexed || reads.escaped || reads.returned_storage || reads.self_call ||
            reads.through || reads.saved_home || !use.closed || !use.corroborated || use.peers ||
            use.require_group || use.partial || use.relayed || use.vectors || (use.required&kept) ||
            use.count<2 || use.count>4 || s.duplicates || s.stack || s.partial_stack || s.xmm ||
            s.reset || !s.saved_memory ||
            std::ranges::any_of(reads.bytes,[](Byte b){return b!=0;})) return false;
        const unsigned all=(1u<<use.count)-1,rest=all&~kept;
        if (!(kept&all) || use.demanded!=all || s.recent!=rest || s.common!=rest ||
            s.continuous!=rest || (s.gpr&all)!=rest) return false;
        for (unsigned i=0;i<4;++i) {
            if (i>=use.count) {
                // A stale temporary left on just one arm must
                // neither reach the target nor be a common setter.
                if ((s.gpr&~s.partial_live&(1u<<i)) || reads.gpr[i] || reads.xmm[i]) return false;
            } else if (kept&(1u<<i)) {
                if (s.bits[i]!=64 || use.bits[i]!=64 || reads.demanded[i]!=255) return false;
            } else if (s.fresh[i]<use.bits[i]) return false;
        }
        for (const auto &[ip,other]:snapshot->sites) {
            if (!forward_work) return false;
            --forward_work;
            if ((other.original&kept)!=kept || other.carried_address || other.gpr!=rest ||
                other.stack || other.xmm || other.unknown || other.frame_unknown || other.reset ||
                other.partial_stack || other.duplicates || other.continuous!=rest) continue;
            const auto row=code.ops.find(ip);
            bool peers=false;
            if (row!=code.ops.end() && row->second.direct==target && !row->second.non_branch_entry &&
                use.match(other,peers) && !peers) return true;
        }
        return false;
    }

    std::optional<WinRegisterUse> select(const Image &image,U32 target,U32 entry,
                                         const CallInputs &layout,const WinRegisterSetup &s,Save save,
                                         bool integer_use,const FunctionCode &code,U32 pc,U32 next) {
        // A register-only audit must never displace a later stack
        // proof. Only raw, caller-independent bytes enter the cache.
        if (register_work<=win64_read_limit) return {};
        --register_work;
        auto reads=cached_stack_reads(image,target,register_work);
        // A normal exit on one arm cannot settle a register prefix
        // when an indirect jump could reach another local block. An
        // independent walk of every arm can discharge the uncertainty.
        Byte copies=0;
        if (reads.table_body && (!layout.resolved || s.carried_address) &&
            !s.stack && !s.duplicates && !reads.conflict) {
            for (unsigned i=0;i<4;++i)
                if (layout.bits[i]==64 && reads.gpr[i]==255 && !reads.demanded[i] && !reads.xmm[i])
                    copies|=Byte(1u<<i);
        }
        if (copies && reads.complete && reads.normal && table_work>win64_read_limit) {
            --table_work;
            auto all=win64_table_reads(image,target,table_work);
            if (all.complete && all.normal && !all.conflict && !all.returned_storage) {
                win64_integer_consumers(image,all,copies,forward_work,WinConsumer::Observed);
                for (unsigned i=0;i<4;++i) if ((copies&(1u<<i)) && all.demanded[i]==255) {
                    reads=std::move(all);
                    break;
                }
            }
        }
        if (layout.open_dispatch && !reads.complete) {
            if (!table_work || reads.conflict) return {};
            --table_work;
            const auto inputs=s.duplicates ? WinPathInputs{} : bounds(s);
            reads=win64_table_reads(image,target,table_work,inputs);
            // A checked table can have a late store whose exact
            // destination remains open, while no arm could consume
            // incoming stack bytes. Use it only for register peers.
            if (!reads.complete && (!reads.registers_only || s.stack || s.duplicates ||
                reads.escaped || reads.saved_home || reads.self_call || !reads.normal)) return {};
        }
        if (layout.empty_trial && layout.resolved && layout.fresh_result && layout.closed_stack &&
            !layout.count && !layout.unresolved && !reads.complete && !reads.normal && !reads.conflict)
            reads=win64_unframed_return(image,target,register_work);
        const auto transfers=reads.through;
        win64_forwarded_reads(image,reads,forward_work);
        if (layout.deferred_moves)
            win64_integer_consumers(image,reads,layout.deferred_moves,forward_work,WinConsumer::Observed);
        // A separate tail can expose its own homes. It cannot erase
        // an explicit closed chain on another arm. Drop only *extra*
        // GPR positions that are untouched at this level and verified
        // unused on every direct relay. Keep all escape and use facts.
        if (reads.escaped && !reads.local_escape && !reads.nonhome_escape &&
            reads.links && reads.complete && reads.normal && !reads.self_call &&
            reads.demanded[0] && reads.demanded[1] && !s.stack && !s.duplicates) {
            Byte extra=static_cast<Byte>(reads.through&~reads.untraced&15u);
            for (unsigned i=0;i<4;++i)
                if (reads.demanded[i] || reads.gpr[i]) extra&=static_cast<Byte>(~(1u<<i));
            if (extra && win64_unused_bank(image,entry,reads,extra,forward_work))
                reads.through&=static_cast<Byte>(~extra);
        }
        auto use=reads.register_inputs(image,target,layout);
        if (use.valid && use.peers && use.count && use.count<=4 && !use.terminal &&
            !use.require_group && !use.vectors && !use.relayed && use.corroborated &&
            !use.partial && reads.normal && !reads.escaped && !reads.indexed && !reads.self_call &&
            !reads.returned_storage && reads.links && !s.duplicates && !s.stack && !s.xmm) {
            const unsigned all=(1u<<use.count)-1;
            const auto others=static_cast<Byte>(reads.through&~all);
            if (others && !(others&reads.untraced) && use.demanded==all &&
                (win64_unused_bank(image,entry,reads,others,forward_work) ||
                 (reads.table_body && !(others&15) && !layout.unsupported_vectors &&
                  s.reset && s.assigned==all && s.whole_group(all) && !s.unknown && !s.frame_unknown &&
                  win64_result_use(image,code,pc,forward_work).integer &&
                  win64_unused_bank(image,entry,reads,others,forward_work,true)))) {
                reads.through&=static_cast<Byte>(~others);
                use=reads.register_inputs(image,target,layout);
            }
        }
        // A deferred vector audit and an unresolved integer relay
        // need the same proof: no input is consumed along any direct
        // edge, and this caller prepared no other position. Scope it
        // to this submission, never to the cached entry projection.
        const bool deferred=!use.valid && layout.audit_empty_vectors && layout.empty_trial &&
            layout.closed_stack && layout.fresh_result && !s.assigned;
        const bool peer_trial=use.valid && !use.count && use.peers && use.corroborated &&
            !use.declared && (!s.assigned || use.independent_value);
        if ((deferred || peer_trial) && !layout.count && !layout.encoded && !layout.ambiguous_empty &&
            !layout.unsupported_vectors && !save.guarded && !save.restored && !s.unknown &&
            !s.frame_unknown && s.reset && !s.stack && !s.gpr && !s.xmm && !s.duplicates &&
            win64_empty_chain(image,entry,reads,integer_use,forward_work,&code,next)) {
            if (deferred) {
                reads.through=0;
                use=reads.register_inputs(image,target,layout);
                if (!use.valid || use.count || use.declared || !use.corroborated) return {};
            }
            use.closed=true;
            use.peers=false;
        }
        if (save.guarded || save.restored) {
            // A saved register does not bound a prototype. Require
            // every proposed position to have its own direct consumer.
            if (!use.valid || !use.count || use.count>=4 || use.vectors || use.relayed ||
                use.demanded!=(1u<<use.count)-1 || !reads.complete || !reads.normal ||
                reads.indexed || reads.local_escape || reads.nonhome_escape ||
                reads.returned_storage || (reads.self_call && !use.allow_original) ||
                s.frame_unknown) return {};
            if (save.restored) {
                if (save.restored>use.count || use.bits[save.restored-1]!=64 ||
                    !(s.continuous&(1u<<(save.restored-1))) || s.unknown) return {};
                use.allow_original=true;
                use.required=use.explicit_setters;
                use.peers=true;
            }
        }
        if (!use.valid) return specialize(image,target,layout,reads,s);
        // An otherwise opaque named type can transit unchanged in
        // its original bank. Require both fully expanded type names,
        // independently closed return evidence and an actual low
        // integer consumer at the destination. A lost setter in a
        // branch, a call, an output pointer or a bank shift vetoes it.
        const unsigned transit=use.records&s.original&~s.assigned;
        const bool independent=reads.scalar_result ||
            ((reads.prior_contents&1) && !(reads.through&1));
        if (transit && !s.reset && !s.unknown && !s.stack && !s.duplicates &&
            !save.restored && !save.guarded && !use.require_group &&
            use.corroborated && independent && !reads.modified && !reads.returned_storage &&
            !(image.has_entry() && image.pe.entry_rva==entry) &&
            forward_work>win64_read_limit) {
            --forward_work;
            const auto same=transit&win64_matching_records(image,entry,target);
            if (same) {
                const auto caller=cached_stack_reads(image,entry,forward_work);
                if (caller.complete && caller.normal && caller.scalar_result &&
                    !caller.conflict && !caller.indexed && !caller.escaped && !caller.self_call &&
                    !caller.returned_storage && !caller.modified) {
                    for (unsigned i=0;i<4;++i) {
                        const auto bit=1u<<i;
                        if ((same&bit) && !caller.xmm[i] && !(caller.gpr[i]&240u) &&
                            !(caller.demanded[i]&240u))
                            use.required&=static_cast<Byte>(~bit);
                    }
                }
            }
        }
        bool peers=false;
        bool retained_bank=false;
        if (!use.match(s,peers)) {
            if (s.carried_address && !save.restored && !save.guarded &&
                carried_address(code,target,reads,use,s)) return use;
            if (!use.count && !use.declared && !use.peers && use.corroborated &&
                use.independent_value && use.produced && use.closed && use.precise &&
                reads.complete && reads.normal && !reads.through && !reads.escaped &&
                !reads.conflict && loop_consumer(image,code,pc,target,s) &&
                use.match(s,peers,s.gpr)) return use;
            if (!save.restored && !save.guarded && use.scalar_continuation(s,reads)) return use;
            // A direct tail can expose its own register homes and a
            // recursive callee can establish its entire input bank
            // again. Neither implies a fresh assignment at the current
            // site. For a fully consumed, unshifted bank, independently
            // verify any unchanged incoming values and the actual
            // setters. Require matching complete groups in two owners.
            const auto mask=(1u<<use.count)-1;
            if (!use.require_group || use.terminal || use.vectors || use.relayed ||
                use.count<2 || use.demanded!=mask || !reads.complete || !reads.normal ||
                !reads.independent_return || reads.local_escape || reads.nonhome_escape ||
                reads.returned_storage || reads.indexed || s.duplicates || s.stack || s.xmm ||
                (s.gpr&~mask) || ((s.assigned|(s.reset ? 0 : s.original))&mask)!=mask) return {};
            if ((s.assigned&~mask) || s.unknown || s.frame_unknown) {
                // Count a spent temporary or an indirect alias only
                // with a separate, exact self-edge witness, direct
                // consumption and a new definition of each argument
                // on every arm since the last call. A live competitor
                // or an unplaced frame store remains a veto.
                if (!reads.self_call || !use.allow_original || !s.reset ||
                    (s.common&mask)!=mask || (s.continuous&~mask) ||
                    ((s.unknown || s.frame_unknown) && !s.indirect_only)) return {};
                for (unsigned i=0;i<use.count;++i)
                    if (s.fresh[i]<use.bits[i]) return {};
            }
            auto retained=use;
            retained.require_group=false;
            retained.required=use.explicit_setters;
            if (!retained.match(s,peers)) return {};
            use=retained;
            retained_bank=true;
            peers=true;
        }
        if (!peers) return use;
        if (!register_peers) return {};
        --register_peers;
        WinCallTrial trial;
        trial.bits=use.bits;
        trial.vectors=use.vectors;
        trial.required=use.required;
        trial.peers=true;
        // A qualified void list can still describe an instance
        // method. Require a closed audit through each direct helper
        // and a separate projection in distinct caller bodies.
        if (!use.count && use.receiver && !use.closed && !use.precise) {
            if (!use.declared || !use.corroborated || use.terminal ||
                use.partial || s.partial_stack || !s.empty_group() || save.guarded || save.restored ||
                layout.encoded || layout.ambiguous_empty || layout.unsupported_vectors) return {};
            // Re-audit every original carrier, even those which the
            // short helper scan has already discharged.
            reads.through|=transfers;
            trial.site_only=true;
            trial.projected=reads.local_receiver();
        } else trial.projected=use.count || ((layout.empty_peers || layout.receiver_trial) &&
            !layout.encoded && use.declared && use.corroborated && use.closed && !use.terminal &&
            s.empty_group() && !save.restored && !save.guarded &&
            win64_empty_chain(image,entry,reads,integer_use,forward_work,&code,next));
        const auto p=win64_trial_peers(image,target,trial,entry);
        if (p.stack_seen) return {};
        if (use.vectors) {
            if (p.scalar_longer) return {};
            if (!p.scalar_repeated) {
                // A classifier in a direct helper and a same-width
                // numeric producer establish this physical lane. An
                // open continuation cannot establish the full count.
                if (!layout.count || !layout.resolved || !layout.corroborate || layout.encoded ||
                    layout.unresolved || layout.trial || layout.vectors || layout.required ||
                    use.count!=layout.count+1 || use.classified!=(1u<<layout.count) ||
                    use.vectors!=use.classified || !use.corroborated || use.relayed ||
                    !reads.complete || reads.escaped || reads.self_call) return {};
                use.physical=true;
            }
            return use;
        }
        const auto expected=1u<<use.count;
        if (!p.supports(use.count)) return {};
        if (trial.site_only) {
            const bool repeated=(p.repeated&1)!=0;
            if ((!repeated && p.split_empty) || !win64_no_receiver(image,entry,reads,repeated,forward_work))
                return {};
            return use;
        }
        if (p.repeated&expected) return use;
        if (save.restored || retained_bank) return {};
        // A fully prepared bank and a separate caller with a
        // verified pointer transport can corroborate *positive*
        // reads. Neither two partial groups nor one owner suffice.
        if (p.matching_owner && use.count>=2 && !use.require_group && !use.terminal &&
            use.corroborated && !use.partial && !use.relayed && use.demanded==expected-1 &&
            reads.complete && reads.independent_return && !reads.escaped &&
            !reads.indexed && !reads.returned_storage && !reads.self_call && !s.unknown &&
            !s.frame_unknown && !save.guarded &&
            ((p.matching_owner!=entry && pointer_peer(s,trial)) ||
             (p.matching_owner==entry && p.pointer_owner && p.pointer_owner!=entry &&
              s.whole_group(expected-1)))) return use;
        // A single anonymous reset does not resolve a forwarding
        // wrapper. A separate, complete read audit of this caller can
        // exclude each remaining source at entry. On every path an
        // ordinary ABI boundary must separate the last writes to
        // those positions from the observed site.
        if (!use.count && layout.empty_peers && s.reset && !s.assigned &&
            !(s.residual&reads.through) && !s.prior.gpr && !s.prior.f32 && !s.prior.f64 &&
            win64_empty_at_owner(image,entry,reads,integer_use,forward_work)) return use;
        // A complete setup at this PC and a distinct verified owner
        // establish the same two-caller evidence. A window containing
        // just this owner, or two sites within it, is insufficient.
        if (!use.count || !p.matching_owner || p.matching_owner==entry ||
            use.demanded!=expected-1) return {};
        if (s.unknown) {
            // An unknown frame-relative write may invalidate any
            // stack preparation. It cannot override a closed register
            // layout when every register is prepared again and a
            // separate caller independently agrees on the extent.
            const auto all=expected-1;
            if (!layout.resolved || !layout.closed_stack || layout.corroborate || layout.encoded ||
                !use.closed || !use.precise || !use.corroborated || use.relayed || use.receiver ||
                reads.through || reads.indexed || reads.self_call || !reads.normal ||
                !reads.independent_return || reads.returned_storage || s.duplicates ||
                s.stack || s.gpr!=all || s.common!=all || s.recent!=all || s.continuous!=all ||
                use.count>=4 || save.guarded) return {};
            for (unsigned i=0;i<use.count;++i)
                if (s.fresh[i]<use.bits[i]) return {};
            return use;
        }
        const unsigned mask=expected-1;
        if (!s.whole_group(mask)) {
            // A register left over from an earlier block is not a
            // competing setter in the final group. Require every slot
            // anew on every arm, and agreement with another owner.
            if (use.terminal || use.require_group || s.frame_unknown ||
                s.duplicates || s.common!=mask || s.recent!=mask) return {};
            for (unsigned i=0;i<use.count;++i)
                if (s.fresh[i]<use.bits[i]) return {};
        }
        return use;
    }

    // The fast prototype walk can stop at a register prefix, even
    // when *this* caller has prepared outgoing arguments. Inspect the
    // callee independently and reconcile the physical bank before
    // treating the first stack store as a private spill. Never publish
    // this site-specific result in the prototype cache.
    bool submitted_bank(const Image &image,U32 target,U32 entry,const State &s,
                        const WinRegisterSetup &setup,CallInputs &layout,Known &call) {
        if (layout.count>4 || layout.closed_stack || layout.unsupported_vectors || layout.reused_slot_vectors ||
            layout.stack_use || layout.caller_trial || layout.empty_trial ||
            layout.entry_reads || layout.vectors || layout.trial.vectors || layout.trial.typed_setup ||
            ((layout.resolved || layout.encoded) && !layout.corroborate) ||
            !(setup.whole_group(15) || (setup.gpr==15 && !setup.xmm && !setup.duplicates &&
                                        setup.continuous==15)) || !s.closed || s.skew || s.room<first+8 ||
            !s.argument(0).writer || s.argument(0).used || s.argument(0).mixed) return false;
        const auto piece=image.runtime_piece(target);
        if (!piece || !piece->win64_unwind || piece->entry!=target || piece->begin!=target ||
            piece->end!=piece->entry_end || piece->handler_flags || image.vectorcall_entry(target) ||
            image.go_code(target) || (image.has_entry() && target==image.pe.entry_rva)) return false;
        auto audit=inputs(image,target,true);
        if (!audit || !audit->complete || !audit->normal || !audit->independent_return ||
            audit->conflict || audit->escaped || audit->indexed || audit->self_call ||
            audit->returned_storage || !audit->bytes[0]) return false;
        unsigned pending=0;
        for (unsigned i=0;i<4;++i) if (!audit->demanded[i]) pending|=1u<<i;
        if (pending) win64_integer_consumers(image,*audit,pending,forward_work);
        const auto &r=*audit;
        const auto symbol=win64_site_encoding(image,target);
        if (symbol.incompatible || (layout.encoded && !symbol.layout)) return false;
        Binding proof{};
        auto &use=proof.use;
        unsigned transported=0;
        for (unsigned i=0;i<4;++i) {
            const auto bit=1u<<i;
            const auto bits=WinEntryReads::physical_width(r.gpr[i]|r.demanded[i]);
            if (!bits || r.xmm[i] || r.consumed[i] || setup.fresh[i]<bits ||
                (layout.bits[i] && layout.bits[i]!=bits) ||
                (layout.trial.bits[i] && layout.trial.bits[i]!=bits)) return false;
            if (!r.demanded[i]) {
                if (!(r.through&bit)) return false;
                transported|=bit;
            }
            use.bits[i]=static_cast<Byte>(bits);
        }
        for (unsigned i=0;i<slots;++i) {
            if (!r.bytes[i]) continue;
            const auto bits=WinEntryReads::physical_width(r.bytes[i]);
            if (!bits || i!=use.count || !r.needed[i] || (r.needed[i]&~r.bytes[i])) return false;
            use.stack[i]=static_cast<Byte>(bits);
            ++use.count;
        }
        use.floating=r.floating;
        // A nested name may omit a receiver, but the machine must
        // account for that extra 64-bit ordinal and every declared
        // register and stack position. Unknown type widths cannot
        // supply a missing byte here.
        if (symbol.layout) {
            const auto &decl=*symbol.layout;
            const unsigned total=4u+use.count;
            const unsigned bias=decl.optional_object && decl.count+1==total;
            const auto fp=decl.floating<<bias;
            if (decl.count+bias!=total || (fp&15u) || (bias && use.bits[0]!=64) ||
                (r.floating&~(fp>>4))) return false;
            use.floating=static_cast<std::uint16_t>(fp>>4);
            for (unsigned i=bias;i<total;++i) {
                const auto bits=i<4 ? use.bits[i] : use.stack[i-4];
                if (decl.bits[i-bias]!=bits) return false;
            }
            use.declared=true;
        }
        if (!proof.match(s,layout) || !proof.prepared(s) || proof.holes || proof.missing) return false;
        if (transported || proof.peer) {
            bool longer=false;
            if (!accepts(image,target,entry,proof.evidence(layout,s),use.count,true,longer)) return false;
        }
        proof.apply(s,layout,call);
        return true;
    }

    // The recursive transfers must not supply their own prototype.
    // Start with actual entry reads and an independently reachable
    // normal return. Require each self edge (including those outside
    // this display window) to support that same physical assignment.
    bool all_self_calls(const Image &image,const FunctionCode &code,const CallWindow *window,U32 entry,U32 target,
                        const CallInputs &in,const WinStackUse &use,const WinEntryReads &audit) {
        const bool external=target!=entry;
        const bool padded=!external && audit.padded_import && use.open;
        const auto partial=std::string_view(window ? window->listing.partial : code.partial);
        const auto required=padded || external ? 15u : use.relayed|in.trial.required|in.required;
        if ((!padded && (!audit.complete || use.open || !partial.empty())) || !audit.independent_return ||
            use.setters || !audit.observed_positions(use,required,external)) return false;
        if (padded) {
            if (partial!="extent ends at fall-through" || !audit.self_call || !audit.scalar_result ||
                audit.escaped || audit.indexed || audit.typed || audit.floating ||
                audit.bytes!=audit.needed || audit.gpr!=audit.demanded ||
                use.vectors || use.floating || use.relayed) return false;
            for (unsigned i=0;i<4;++i) if (WinEntryReads::physical_width(audit.demanded[i])!=use.bits[i]) return false;
            for (unsigned i=0;i<use.count;++i) if (WinEntryReads::physical_width(audit.needed[i])!=use.stack[i]) return false;
        }
        std::shared_ptr<const StackCallCache> body;
        if (external) {
            // An outside caller has no snapshot of the self edges.
            // Use the same bounded projection as an independent peer,
            // after proving every input from a non-recursive consumer.
            if (!audit.self_call || audit.escaped || audit.indexed || audit.saved_home ||
                audit.bytes!=audit.local_stack || audit.floating || audit.typed || audit.scalar_slots ||
                in.trial.stack!=use.stack ||
                in.trial.bits!=use.bits || !extra_work || stack_peers<2) return false;
            const auto piece=image.runtime_piece(target);
            if (!piece || piece->entry!=target || piece->begin!=target || piece->handler_flags ||
                piece->entry_end!=piece->end || piece->end<=target || piece->end-target>65536) return false;
            --stack_peers;
            const auto credit=std::min(extra_work,win64_read_limit);
            const auto listing=AbiBody::read(image,{target,piece->end},credit,LocalBody::Direct,0);
            extra_work-=std::min(credit,std::max(1u,unsigned(listing->ops.size())));
            if (!listing->ordinary(image) || std::ranges::any_of(listing->graph->blocks,
                    [](const auto &block){return block.exit==FunctionCFG::Exit::Tail;})) return false;
            project_peer(image,*listing->graph,false,body);
        }
        const auto &source=external ? *body : *snapshot;
        if (source.self_sites.empty() || source.self_sites.size()>128) return false;
        for (const auto ip:source.self_sites) {
            const auto it=source.submissions.find(ip);
            if (it==source.submissions.end()) return false;
            const auto &state=it->second;
            Binding proof{use};
            if (external && !proof.integer_group(state,Binding::IntegerGroup::Recursion)) return false;
            if (!proof.match(state,in,use.vectors) || proof.missing || proof.holes) return false;
            if (padded && (!proof.independent(state) || state.duplicates ||
                state.assigned!=15 || state.recent!=15 || state.common!=15)) return false;
        }
        if (!padded && !external) return true;
        // A padded continuation remains open. Require independent
        // agreement from two other owners and no competing extent.
        if (!stack_peers) return false;
        --stack_peers;
        WinCallTrial trial;
        trial.bits=use.bits;
        trial.stack=use.stack;
        trial.required=15;
        trial.projected=trial.peers=true;
        trial.bank=WinCallTrial::Bank::Consumed;
        if (external) trial.excluded_owner=target;
        const auto other=win64_trial_peers(image,target,trial,entry);
        // A recursive owner never votes for itself. Even a complete
        // audit at this site cannot erase a competing longer group.
        if (external) return !(other.stack_seen>>use.count);
        return other.supports_stack(use.count) && other.stack_seen==(1u<<(use.count-1));
    }

    bool accepts(const Image &image,U32 target,U32 entry,const WinCallTrial &trial,unsigned count,
                 bool exact,bool &longer) {
        const auto accept=[&](const CallPeers &p) {
            const auto expected=1u<<(count-1);
            if (exact && p.stack_seen!=expected) return false;
            if (trial.excluded_owner) return p.supports_stack(count);
            // The current projection already supplies one owner. A
            // second independent one is enough even if the short
            // scan could not see this caller's earlier setters.
            return p.supports_stack(count) || ((trial.holes || trial.projected) && p.matching_owner &&
                p.matching_owner!=entry && p.stack_seen==expected);
        };
        if (!stack_peers) {longer=true;return false;}
        --stack_peers;
        const auto support=win64_trial_peers(image,target,trial,entry);
        longer=(support.stack_seen>>count)!=0;
        return accept(support);
    }

    bool consumers(const Image &image,U32 entry,U32 target,const Binding &proof,unsigned required,
                   std::optional<WinEntryReads> extra={}) {
        if (!extra) extra=inputs(image,target,true);
        if (!extra || !extra->complete) return false;
        const auto &use=proof.use;
        if (!extra->observed_positions(use,required)) {
            win64_integer_consumers(image,*extra,required&~use.vectors,forward_work);
            if (!extra->observed_positions(use,required)) return false;
        }
        const auto disputed=proof.competing;
        if (!disputed) return true;
        if (!extra->independent_return || extra->self_call || extra->escaped || extra->indexed ||
            (extra->untraced&disputed) || extra->bytes!=extra->needed) return false;
        for (unsigned i=0;i<4;++i)
            if ((disputed&(16u<<i)) && (extra->consumed[i] ||
                (extra->return_lanes&(15u<<(4*i))))) return false;
        return !(extra->through&disputed) ||
            win64_unused_bank(image,entry,*extra,disputed,forward_work);
    }

    // A compiler can save volatile GPRs above the outgoing arguments
    // and restore them into different registers. Each disputed slot must
    // be loaded on every normal continuation. This is a property of the
    // physical offsets, not a claim about values across a later call.
    bool retained_slots(const Image &image,const FunctionCode &code,U32 pc,U64 slots_mask,AbiBudget &cost) {
        const auto &cfg=function_cfg(image,code);
        const auto at=cfg.index_at(pc);
        if (at==FunctionCFG::absent || !cfg.partition_valid) return false;
        const auto &head=cfg.blocks[cfg.owner[at]];
        if (!head.split() || head.last<at+2 || head.fall==head.taken ||
            !win64_result_use(image,code,pc,cost.remaining).observed) return false;
        const auto reload=[&](const MicroOp &op)->U64 {
            if (op.ins->operand_count_visible!=2 || op.operands[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return 0;
            const auto at=op.operands[1].mem.disp.value;
            if (at<first || at>=limit || at%8 ||
                win64_rsp_copy(*op.ins,op.operands.data(),true,at)==ZYDIS_REGISTER_NONE) return 0;
            return slots_mask&(U64{1}<<(at/8));
        };
        std::array<U32,first/8+slots+1> first_read{};
        U64 repeated=0;
        using Row=KilledInput<U64,0>;
        Row root(slots_mask);
        const auto transfer=[&](Row &row,unsigned i,unsigned &remaining) {
            const auto &flow=cfg.instructions[i];
            if (flow.interrupt || flow.flow==Flow::IndirectJump) return row.unknown();
            if (flow.flow==Flow::Call) {
                if (cfg.owner[i]==cfg.owner[at]) return row.unknown();
                if (flow.no_return) row.apply(0,row.live);
                // A closed setup does not protect the caller's slots.
                // The helper can write directly above its home area,
                // even when it never received a pointer to the frame.
                else if (flow.target==UINT32_MAX || !snapshot->sites.contains(flow.ip) ||
                         !win64_private_call_mask(image,flow.ip,remaining)) row.unknown();
                return;
            }
            const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
            if (!op || micro::opaque(*op.ins) || op.gpr(4).written) return row.unknown();
            if (op.memory().writes) {
                if (cfg.owner[i]==cfg.owner[at] || i>=writes.size()) return row.unknown();
                const auto def=writes[i].definition();
                for (auto mask=row.live;mask;mask&=mask-1) {
                    if (!remaining) return row.unknown();
                    --remaining;
                    if (def.alias({8*std::countr_zero(mask),64})!=AliasClass::NoAlias)
                        return row.unknown();
                }
            }
            if (const auto bit=reload(op); bit&row.live) {
                auto &first_ip=first_read[std::countr_zero(bit)];
                if (first_ip && first_ip!=flow.ip) repeated|=bit;
                first_ip=flow.ip;
                return row.apply(0,bit);
            }
            for (const auto &v:op.operands) if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                v.mem.base==ZYDIS_REGISTER_RSP) {
                if (v.mem.index!=ZYDIS_REGISTER_NONE || op.ins->address_width!=64 ||
                    v.mem.disp.value<0 || v.mem.disp.value>ceiling ||
                    (frame_words(int(v.mem.disp.value),v.size)&row.live)) return row.unknown();
            }
        };
        const bool closed=solve_liveness(cfg,at+1,root,cost,cost,transfer);
        if (!closed || root.killed[0]!=slots_mask || repeated!=slots_mask) return false;
        // Require a separate direct witness before a possible clobber.
        // Follow one guarded arm to the reloads and a real address or
        // comparison use of every destination, without intervening calls.
        struct Saves { U64 pending; unsigned loaded=0,flags=0; };
        const auto witness=[&](Saves &s,const FlowInstruction &flow,const FunctionOp &row) {
            if (flow.interrupt || flow.no_return || row.non_branch_entry || row.remote_label || row.indirect_entry)
                return ArmStep::Stop;
            const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
            if (!op || micro::opaque(*op.ins) || op.gpr(4).written || op.ins->address_width!=64 ||
                (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return ArmStep::Stop;
            if (s.flags) {
                const auto read=op.flags().read;
                const auto &gate=cfg.blocks[cfg.block_at(flow.ip)];
                return gate.split() && gate.taken!=gate.fall && flow.flow==Flow::Conditional &&
                    row.direct && abi_flag_branch(*op.ins) && read && !(read&~s.flags) ?
                    ArmStep::Found : ArmStep::Stop;
            }
            if (flow.flow!=Flow::Next) return ArmStep::Stop;
            const auto bits=op.gprs();
            if (bits.written&s.loaded) return ArmStep::Stop;
            if (s.pending && op.memory().writes) return ArmStep::Stop;
            if (const auto bit=reload(op); bit&s.pending) {
                s.loaded|=1u<<gpr_number(op.operands[0].reg.value);
                s.pending&=~bit;
            } else if (bits.read&s.loaded) {
                const auto m=op.ins->mnemonic;
                if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
                    if (s.pending || !std::has_single_bit(s.loaded) ||
                        op.gpr(std::countr_zero(s.loaded)).read!=UINT64_MAX) return ArmStep::Stop;
                    const auto &a=op.operands[0],&b=op.operands[1];
                    if (m==ZYDIS_MNEMONIC_CMP && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        b.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value) return ArmStep::Stop;
                    if (m==ZYDIS_MNEMONIC_TEST && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                        !b.imm.value.u) return ArmStep::Stop;
                    const auto flags=op.flags();
                    s.flags=flags.replaced&~(flags.zero|flags.one|flags.undefined);
                } else if (m==ZYDIS_MNEMONIC_MOV) {
                    for (const auto &v:op.operands) if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                        const int id=gpr_number(v.mem.base);
                        if (id>=0) s.loaded&=~(1u<<id);
                    }
                    if (!s.pending && !s.loaded) return ArmStep::Found;
                } else return ArmStep::Stop;
            }
            return ArmStep::Continue;
        };
        unsigned alternatives=0;
        for (auto other:{head.fall,head.taken})
            if (abi_sibling(code,cfg,cfg.instructions[head.last].ip,cfg.instructions[cfg.blocks[other].first].ip,
                            pc,cost.remaining,alternatives,Saves{slots_mask},witness)) return true;
        return false;
    }

    // A masked exponent is not a numeric operation. Require a real
    // unordered self-comparison on the special-exponent arm, on the
    // very register from which the exponent was extracted.
    bool scalar_witness(const Image &image,const FunctionCode &code,U32 pc,const TestedScalar &test) {
        const auto &cfg=function_cfg(image,code);
        const auto at=cfg.index_at(test.branch);
        if (at==FunctionCFG::absent || !cfg.partition_valid) return false;
        const auto &head=cfg.blocks[cfg.owner[at]];
        if (!head.split() || head.fall==head.taken || !extra_work) return false;
        --extra_work;
        const auto guard=code.ops.find(test.branch);
        if (guard==code.ops.end()) return false;
        const auto m=guard->second.ins.mnemonic;
        if (m!=ZYDIS_MNEMONIC_JZ && m!=ZYDIS_MNEMONIC_JNZ) return false;
        const auto finite=m==ZYDIS_MNEMONIC_JZ ? head.fall : head.taken;
        const auto witness=[&](bool &compared,const FlowInstruction &flow,const FunctionOp &row) {
            if ((flow.flow!=Flow::Next && flow.flow!=Flow::Conditional) || flow.interrupt || flow.no_return ||
                row.indirect_entry || row.non_branch_entry || row.remote_label) return ArmStep::Stop;
            const auto op=cfg.micro_ir().read(image,flow.ip,flow.length);
            if (!op || micro::opaque(*op.ins) || op.memory().writes || op.low_vector(test.source).written ||
                op.ins->mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(op.ins->mnemonic))
                return ArmStep::Stop;
            const auto kind=op.ins->mnemonic;
            if (compared) {
                if (!row.direct || (kind!=ZYDIS_MNEMONIC_JP && kind!=ZYDIS_MNEMONIC_JNP) ||
                    !abi_flag_branch(*op.ins) || op.flags().read!=ZYDIS_CPUFLAG_PF) return ArmStep::Stop;
                const auto &split=cfg.blocks[cfg.block_at(flow.ip)];
                return split.split() && split.fall!=split.taken ? ArmStep::Found : ArmStep::Stop;
            }
            if (kind==(test.precision==1 ? ZYDIS_MNEMONIC_UCOMISS : ZYDIS_MNEMONIC_UCOMISD) ||
                kind==(test.precision==1 ? ZYDIS_MNEMONIC_COMISS : ZYDIS_MNEMONIC_COMISD)) {
                if (op.ins->operand_count_visible!=2 || !(op.flags().replaced&ZYDIS_CPUFLAG_PF))
                    return ArmStep::Stop;
                for (unsigned i=0;i<2;++i)
                    if (op.operands[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                        xmm_id(op.operands[i].reg.value)!=test.source) return ArmStep::Stop;
                compared=true;
            }
            return ArmStep::Continue;
        };
        unsigned alternatives=0;
        return abi_sibling(code,cfg,test.branch,cfg.instructions[cfg.blocks[finite].first].ip,pc,
                           extra_work,alternatives,false,witness);
    }

    bool classified_submission(const Image &image,const FunctionCode &code,U32 target,U32 entry,U32 pc,
                               const State &s,const CallInputs &layout,const WinEntryReads &audit,Binding &binding) {
        const auto &use=binding.use;
        const auto fp=unsigned(use.vectors);
        const auto group=(15u^fp)|(fp<<4);
        if (fp>8 || !std::has_single_bit(fp) || use.untyped!=fp || !use.count || use.count>=slots ||
            !use.relayed || use.open || use.declared || use.gaps || use.physical || use.floating ||
            layout.encoded || layout.required || layout.trial || layout.entry_reads || layout.unsupported_vectors ||
            !code.local_dispatch_closed() || !s.closed || s.skew || s.duplicates || s.unbounded_store ||
            s.unknown_submission || s.continuous!=group || s.recent!=group || s.common!=group ||
            s.argument(use.count).possible) return false;
        for (unsigned i=0;i<use.count;++i) if (!s.argument(i).exact(use.stack[i])) return false;
        for (unsigned i=0;i<4;++i) {
            const auto bit=1u<<i;
            const auto &r=s.regs[i];
            if (bit==fp) {
                if (use.bits[i] || !r.vector_live || !r.xmm || audit.gpr[i] ||
                    audit.demanded[i] || (audit.through&bit)) return false;
            } else if (!use.bits[i] || !r.integer_live || r.fresh<use.bits[i] ||
                (r.vector_live && (r.possible_scalar || audit.xmm[i] || audit.consumed[i] ||
                (audit.through&(bit<<4)) || (audit.return_lanes&(15u<<(4*i)))))) return false;
        }
        const auto arg=std::countr_zero(fp);
        const auto &scalar=s.regs[arg];
        const auto &test=s.tested_scalar;
        if (scalar.typed || !(test.live&fp) || !(scalar.xmm&test.precision) ||
            !scalar_witness(image,code,pc,test)) return false;
        Binding proof{use};
        if (!win64_scalar_relay(image,audit,proof.use,extra_work) || proof.use.bits[arg]!=32*test.precision ||
            !proof.match(s,layout,0,true) || !proof.prepared(s) || proof.holes || proof.missing ||
            proof.open_tail || proof.shifted || proof.competing) return false;
        auto other=proof.evidence(layout,s);
        other.required=static_cast<Byte>(15u^fp);
        other.projected=true;
        if (s.frame_unknown || s.unplaced(use.count)) other.excluded_owner=entry;
        bool longer=false;
        if (!accepts(image,target,entry,other,use.count,true,longer)) return false;
        binding=proof;
        return true;
    }

    // The caller's slot summary excludes unexposed external pointers.
    // A new physical annotation also needs the actual writer on every
    // edge. Unresolved stores cannot serve as a disjointness witness.
    BraunSSA::Sources slot_writers(const Image &image,const FunctionCFG &cfg,U32 entry,unsigned at,
                                   unsigned index,unsigned bits,unsigned &budget,U32 reentry=0) const {
        if (!cfg.partition_valid || cfg.instructions.size()!=writes.size() || at>=writes.size())
            return {{},false,true};
        return MemorySSA(cfg,entry,at,budget,{first+8*index,bits},[&](unsigned i) {
            const auto &f=cfg.instructions[i];
            const auto op=cfg.micro_ir().read(image,f.ip,f.length);
            // A backedge through this very call is discharged only
            // if the extent proof below also protects the reload cell.
            if (reentry && f.ip==reentry && f.flow==Flow::Call && !f.interrupt &&
                f.target!=UINT32_MAX && !f.no_return) return MemoryDef{};
            if (!op || f.interrupt || f.flow==Flow::Call || micro::opaque(*op.ins) || op.gpr(4).written)
                return MemoryDef::barrier();
            if (!op.memory().writes) return MemoryDef{};
            return writes[i].at==outside ? MemoryDef::barrier() : writes[i].definition();
        }).sources();
    }

    // A loop can use a pointer saved before the first iteration.
    // Prove a single LEA, store and reload. The backedge may cross
    // only the call being verified. Raise the exclusion boundary past
    // the spill so that preservation is inductive, not assumed.
    int reload_object(const Image &image,const FunctionCode &code,U32 entry,U32 pc,
                      unsigned id,WinFrameInputs &args) {
        const auto &cfg=function_cfg(image,code);
        if (!cfg.partition_valid || cfg.instructions.size()!=writes.size()) return unknown;
        const auto at=cfg.index_at(pc);
        if (at==FunctionCFG::absent) return unknown;
        const auto source=[&](unsigned use,unsigned reg) {
            const auto def=BraunSSA(cfg,entry,use,extra_work,image,
                {SSARegister::Bank::Gpr,reg,UINT64_MAX}).sources();
            return def.unresolved || def.from_entry || def.writers.size()!=1 ?
                FunctionCFG::absent : def.writers.front();
        };
        const auto read=[&](unsigned i) {
            if (i==FunctionCFG::absent || !extra_work) return MicroOp{};
            --extra_work;
            const auto &op=cfg.instructions[i];
            return cfg.micro_ir().read(image,op.ip,op.length);
        };
        const auto stable=[&](unsigned def,unsigned use) {
            if (def==FunctionCFG::absent || def>=use || cfg.owner[def]!=cfg.owner[use]) return false;
            for (auto i=def+1;i<use;++i) {
                const auto op=read(i);
                if (!op || micro::opaque(*op.ins) || op.gpr(4).written || cfg.instructions[i].flow==Flow::Call)
                    return false;
            }
            return true;
        };
        const auto load=source(at,id);
        if (!stable(load,at)) return unknown;
        const auto mov=read(load);
        if (!mov || mov.ins->mnemonic!=ZYDIS_MNEMONIC_MOV ||
            mov.operands[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return unknown;
        const auto slot=mov.operands[1].mem.disp.value;
        if (slot<args.first || slot+8>args.limit || (slot&7) ||
            gpr_number(win64_rsp_copy(*mov.ins,mov.operands.data(),true,unsigned(slot)))!=int(id)) return unknown;
        const auto saves=slot_writers(image,cfg,entry,load,unsigned(slot-first)/8,64,extra_work,pc);
        if (saves.unresolved || saves.from_entry || saves.writers.size()!=1) return unknown;
        const auto save=saves.writers.front();
        const auto store=read(save);
        if (!store) return unknown;
        const int reg=gpr_number(win64_rsp_copy(*store.ins,store.operands.data(),false,unsigned(slot)));
        if (reg<0 || reg==4) return unknown;
        const auto form=source(save,reg);
        if (!stable(form,save)) return unknown;
        const auto lea=read(form);
        if (!lea || lea.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || lea.ins->address_width!=64 ||
            lea.operands[0].size!=64 || lea.operands[1].mem.base!=ZYDIS_REGISTER_RSP ||
            lea.operands[1].mem.index!=ZYDIS_REGISTER_NONE ||
            (lea.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return unknown;
        const auto offset=lea.operands[1].mem.disp.value;
        if (offset<slot+8 || offset>=args.limit) return unknown;
        args.first=unsigned(slot)+8;
        return int(offset);
    }

    WinExtent saved_extent(const Image &image,const FunctionCode &code,U32 entry,U32 pc,
                           U32 target,const State &s,const WinStackUse &use,
                           unsigned after,unsigned cap=win64_read_limit+nested_cost) {
        // A spill being reloaded by the caller says nothing about a
        // prior access through &local. Keep exact offsets in both banks.
        WinFrameInputs args{after,s.room};
        args.frame_addresses=s.frame_spills;
        for (unsigned i=0;i<4u+use.count;++i) {
            if (i>=4 && use.stack[i-4]==32) {
                const auto &v=s.argument(i-4);
                if (v.submitted(32) && v.literal>=32) {
                    args.words[i-4]=U32(v.value);
                    args.word_mask|=1u<<(i-4);
                }
            }
            if (i<4 ? (use.vectors&(1u<<i)) : (use.floating&(1u<<(i-4)))) continue;
            auto pos=i<4 ? s.address[bank[i]] : s.argument(i-4).pointer;
            if (pos==outside) continue;
            if (pos==unknown && (i<4 ? use.bits[i] : use.stack[i-4])<64) continue;
            if (pos==unknown && (i<4 ? !(s.frame_sources&(1u<<bank[i])) :
                !(s.frame_spills&frame_words(int(first+8*(i-4)),64)))) continue;
            if (pos==unknown && i<4) pos=reload_object(image,code,entry,pc,bank[i],args);
            if (pos<=0) return WinExtent::Open;
            args.offsets[i]=unsigned(pos);
        }
        const auto basic=std::min({extra_work,cap,win64_read_limit});
        const auto extra=basic==win64_read_limit ? std::min(frame_work,cap-basic) : 0;
        auto remaining=basic+extra;
        const auto extent=win64_stack_extent(image,target,use.count,remaining,args);
        const auto charged=basic+extra-remaining;
        extra_work-=std::min(charged,basic);
        if (charged>basic) frame_work-=charged-basic;
        if (args.first!=after && extent==WinExtent::Bounded) return WinExtent::Assumed;
        return extent;
    }

    bool confirmed_saves(const Image &image,const FunctionCode &code,U32 entry,U32 pc,U32 target,const State &s,
                         const WinStackUse &use,U32 earliest,WinExtent &extent) {
        if (s.frame_unknown) return false;
        U64 mask=0;
        for (unsigned i=use.count;i<=slots;++i) {
            const auto &v=s.argument(i);
            if (s.unplaced(i)) return false;
            if (!v.possible) continue;
            if (!v.writer || v.writer>=earliest || v.mixed || v.used || v.aliased || v.bits!=64 ||
                v.pointer!=outside || v.literal || v.source || s.room<first+8*(i+1) ||
                separate_object(s,use,i) || (snapshot->locals.exposed&(1u<<i)) || !extra_work) return false;
            --extra_work;
            const auto store=code.ops.find(v.writer);
            if (store==code.ops.end()) return false;
            const auto op=micro_op(image,code,v.writer,store->second);
            if (!op) return false;
            const auto reg=win64_rsp_copy(*op.ins,op.operands.data(),false,first+8*i);
            if (reg==ZYDIS_REGISTER_NONE || win64_nonvolatile_gpr(reg)) return false;
            mask|=U64{1}<<(first/8+i);
        }
        // Spend at most one of this site's independent rechecks.
        const auto cap=std::min(win64_read_limit-unsigned(std::popcount(mask)),extra_work);
        AbiBudget cost{cap};
        const bool reloaded=retained_slots(image,code,pc,mask,cost);
        extra_work-=cap-cost.remaining;
        if (reloaded) extent=saved_extent(image,code,entry,pc,target,s,use,8*unsigned(std::bit_width(mask)),cost.remaining);
        return reloaded;
    }

    // Independent evidence that the first unassigned slot starts
    // a frame object. No byte value or array bound is inferred.
    bool object_boundary(const Image &image,const FunctionCode &code,U32 pc,const State &s,unsigned n) {
        const auto &v=s.argument(n);
        const auto start=first+8*n;
        if (v.bits || v.writer || v.used || s.room<start+8 ||
            std::countr_zero(snapshot->locals.exposed)!=int(n)) return false;
        for (unsigned i=n+1;i<slots;++i) if (s.argument(i).staged) return false;
        if (v.referenced && !v.mixed && !v.aliased && !s.unknown_submission) return true;
        // The same nonvolatile base that bounded an indexed write
        // in the caller is used to store this call's machine result.
        if (!v.aliased || v.fixed_write || s.clobber_from!=int(start) || !extra_work) return false;
        const auto site=code.ops.find(pc);
        if (site==code.ops.end()) return false;
        const auto row=std::next(site);
        if (row==code.ops.end() || row->first-pc!=site->second.ins.length || row->second.incoming ||
            row->second.non_branch_entry || row->second.remote_label || row->second.indirect_entry) return false;
        --extra_work;
        const auto op=micro_op(image,code,row->first,row->second);
        if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins->operand_count_visible!=2 ||
            op.ins->address_width!=64 || (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
            return false;
        const auto &dst=op.operands[0],&src=op.operands[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.disp.value ||
            src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)!=0 || src.size<32) return false;
        if (dst.mem.index!=ZYDIS_REGISTER_NONE) {
            const auto id=gpr_number(dst.mem.index);
            if (id<0 || !win64_nonvolatile_gpr(dst.mem.index) || !(s.zero_extended&(1u<<id))) return false;
        }
        const auto base=gpr_number(dst.mem.base);
        return base>=0 && base!=4 && win64_nonvolatile_gpr(dst.mem.base) && s.address[base]==int(start);
    }

    bool saved_submission(const Image &image,const FunctionCode &code,U32 target,U32 entry,U32 pc,
                          const State &s,const CallInputs &layout,const WinEntryReads &audit,Binding &binding) {
        const auto &use=binding.use;
        if (binding.restores_next || binding.holes ||
            !use.count || use.count>=slots || use.open || use.declared || use.physical || use.untyped ||
            use.gaps || use.vectors || use.floating || use.setters || use.relayed || use.check_return ||
            layout.encoded || layout.required || layout.unsupported_vectors || !audit.complete ||
            audit.self_call || audit.nonhome_escape || audit.indexed ||
            (audit.escaped && audit.initial!=audit.bytes) || audit.bytes!=audit.needed || !code.local_dispatch_closed() ||
            !s.closed || s.skew || s.unbounded_store || s.duplicates ||
            s.common!=15 || s.recent!=15 || s.continuous!=15 || !s.argument(use.count).possible ||
            s.room!=snapshot->locals.space || s.frame_limit<int(s.room)) return false;
        U32 earliest=pc;
        for (unsigned i=0;i<use.count;++i) {
            const auto &v=s.argument(i);
            if (!v.exact(use.stack[i])) return false;
            earliest=std::min(earliest,v.writer);
        }
        Binding proof=binding;
        const bool split=!s.argument(use.count).writer;
        const bool object=split && !audit.untraced && !audit.registers_only && !audit.terminated &&
            audit.normal && audit.initial==audit.bytes && (audit.independent_return || audit.scalar_result) &&
            object_boundary(image,code,pc,s,use.count);
        if ((!audit.independent_return && !object) || !audit.observed_positions(use,split ? 15 : 0) ||
            (split && !object && s.clobber_from!=outside && s.clobber_from<int(first+8*use.count))) return false;
        if (!proof.match_inputs(s,layout) || !proof.prepared(s) || proof.holes || proof.missing ||
            proof.stale_bank || proof.shifted || proof.open_tail) return false;
        auto extent=WinExtent::Open;
        if (!split && !confirmed_saves(image,code,entry,pc,target,s,use,earliest,extent)) return false;
        // A separate frame object has no earlier argument-sized
        // writer. Its boundary proof makes no post-call reload claim.
        const bool open=!object && extent==WinExtent::Open;
        // An exposed home needs both initial reads and an explicit
        // check of every nested use. Keep the frame assumption even
        // if no further opaque call was needed to bound the address.
        if (audit.escaped && extent==WinExtent::Open) return false;
        proof.assumed_frame=audit.escaped || extent==WinExtent::Assumed;
        // If only the setup is certain, retain the individually
        // observed positions without closing the argument list.
        if (split || open || proof.assumed_frame) {
            if (!split && (!consumers(image,entry,target,proof,15,audit) ||
                (s.clobber_from!=outside && s.clobber_from<int(first+8*use.count)))) return false;
            const auto &cfg=function_cfg(image,code);
            const auto at=cfg.index_at(pc);
            const auto cap=std::min(win64_read_limit,extra_work);
            AbiBudget cost{cap};
            bool exact=true;
            for (unsigned i=0;exact && i<use.count;++i) {
                const auto reaching=slot_writers(image,cfg,entry,at,i,use.stack[i],cost.remaining);
                exact=!reaching.from_entry && !reaching.unresolved && reaching.writers.size()==1 &&
                    cfg.instructions[reaching.writers.front()].ip==s.argument(i).writer;
            }
            // A unique store may still take its register from a phi.
            // Slot::source already excludes changes after that store.
            for (unsigned i=0;exact && cost.remaining && i<use.count;++i) {
                const auto &v=s.argument(i);
                if (!v.source || v.source>16 || v.literal>=v.bits || v.pointer>=0) continue;
                const SSARegister reg{SSARegister::Bank::Gpr,v.source-1u,fixed_width::low(v.bits)};
                const auto origin=BraunSSA(cfg,entry,cfg.index_at(v.writer),cost.remaining,image,reg).sources();
                if (origin.unresolved || origin.writers.size()+origin.from_entry!=1) continue;
                if (!origin.from_entry) {
                    if (!cost.spend()) break;
                    const auto &row=cfg.instructions[origin.writers.front()];
                    const auto op=cfg.micro_ir().read(image,row.ip,row.length);
                    if (!op || reg.access(op).replaced!=reg.bits) continue;
                }
                proof.single_sources|=1u<<i;
            }
            extra_work-=cap-cost.remaining;
            if (!exact) return false;
        }
        // Neither the saved site nor any other site in this owner may
        // vote for the shorter extent. Two independent owners must agree.
        auto other=proof.evidence(layout,s);
        other.projected=true;
        other.saved_site=pc;
        other.excluded_owner=entry;
        other.required=15;
        bool longer=false;
        if (!accepts(image,target,entry,other,use.count,true,longer)) return false;
        proof.restores_next=!open;
        proof.use.physical=open;
        binding=proof;
        return true;
    }

    // Original integer inputs must reach real consumers. Reuse the
    // submission and entry projections both for an unchanged prefix
    // and for wrappers forwarding the whole register bank.
    bool forwarded_submission(const Image &image,U32 target,U32 entry,const Submission &s,
                              const CallInputs &layout,Binding &binding) {
        const auto &trial=layout.trial;
        auto &use=binding.use;
        if (!trial || !trial.stack[0] || trial.holes || trial.recursive || trial.forwardable ||
            trial.typed_setup || layout.encoded || layout.required || layout.entry_reads ||
            (image.has_entry() && image.pe.entry_rva==entry)) return false;
        const bool direct=trial.site_only && !trial.peers && !trial.required && !trial.relayed;
        const bool pointer=trial.required==1 && !trial.relayed;
        const bool prefix=!trial.site_only && trial.peers && (pointer || (trial.required==15 && !trial.relayed));
        // A cutoff can leave one position unobserved. Use that position
        // only to select an independent relay audit, never as a witness
        // or to change the caller's ordinary preparation requirements.
        const auto slot=trial.peers && !trial.relayed && !prefix ? trial.required : trial.relayed;
        const bool relay=!trial.site_only && trial.required==slot && std::has_single_bit(slot);
        unsigned copied=0;
        if (prefix) {
            if (!use.open || use.recheck || image.go_code(entry) || image.vectorcall_entry(entry) ||
                !binding.integer_group(s,pointer ? Binding::IntegerGroup::Demanded : Binding::IntegerGroup::Prefix))
                return false;
        } else {
            if ((!direct && !relay) || layout.stack_use || layout.count!=4 || use.vectors || use.floating ||
                s.argument(use.count).possible || s.unknown_submission ||
                (image.has_entry() && image.pe.entry_rva==target) ||
                abi_at(image,entry).id!=AbiId::Win64 || abi_at(image,target).id!=AbiId::Win64) return false;
            const auto n=s.forwarded_prefix(use.stack,use.count);
            if (!n || (!*n && !relay)) return false;
            copied=*n;
            if (copied && (!use.open || (relay && (!trial.peers || copied!=use.count || trial.required!=1))))
                return false;
            for (unsigned i=0;i<use.count;++i) if (use.stack[i]!=32 && use.stack[i]!=64) return false;
            if (copied==use.count)
                for (auto bits:use.bits) if (bits!=32 && bits!=64) return false;
        }
        const bool appended=relay && !copied;
        const bool extended=!prefix && copied<use.count;
        const auto piece=image.runtime_piece(target);
        if (!piece || piece->handler_flags || (!prefix && (!piece->win64_unwind || piece->entry!=target ||
            piece->begin!=target || piece->entry_end!=piece->end))) return false;
        const auto clean=[](const WinEntryReads &v,bool early=false) {
            return v.normal && v.independent_return && !v.self_call && !v.indexed && !v.conflict &&
                (!v.escaped || early) && !v.returned_storage && !v.floating && !v.typed && !v.scalar_slots;
        };
        auto to=inputs(image,target,true,nullptr,appended ? slot : 0);
        if (!to || !clean(*to,appended) || (appended ? to->untraced&slot : to->untraced)) return false;
        if (prefix) {
            if (!to->scalar_result || to->modified) return false;
            if (pointer && (!to->complete || to->saved_home)) return false;
        } else if (!to->complete || (to->saved_home && (!relay || (to->saved_home&1)))) return false;
        unsigned required=15;
        if (appended) {
            if (to->initial!=to->bytes || to->bytes!=to->needed || to->modified || to->saved_home) return false;
            const auto i=std::countr_zero(slot);
            if (i>=4 || use.bits[i]!=64 || to->gpr[i]!=255 || to->demanded[i]) return false;
            win64_integer_consumers(image,*to,slot,forward_work,WinConsumer::Physical);
            if (!to->demanded[i] || (to->demanded[i]&~to->gpr[i])) return false;
            required^=slot;
        } else if (relay || pointer) {
            if (use.bits[0]!=64 || to->gpr[0]!=(pointer ? 0 : 255) || to->demanded[0] || to->modified ||
                !(to->through&1) || !to->scalar_result) return false;
            if (pointer) win64_integer_consumers(image,*to,14,forward_work);
            win64_integer_consumers(image,*to,1,forward_work,WinConsumer::FirstLoad);
        }
        if (!to->observed_positions(use,required,!extended) ||
            (!prefix && !extended && to->gpr!=to->demanded)) return false;
        auto proof=binding.evidence(layout,s);
        proof.projected=true;
        if (!prefix) {
            const auto from=inputs(image,entry,true);
            if (!from || !clean(*from) || !from->complete || from->saved_home || from->modified ||
                from->bytes!=from->needed) return false;
            // A modified first pointer could be return storage. Both
            // sides must read pre-existing contents. Only the pure
            // copy can rely on the target's unconditional load.
            if (to->modified && (to->modified!=1 || !(to->prior_contents&from->prior_contents&1) ||
                !(extended ? from->first_load : to->first_load))) return false;
            if (extended) {
                // A copied prefix cannot count as a second independent
                // group. For fresh stores require one real operand for
                // the relay and exact widths at every other position.
                for (unsigned i=0;i<to->bytes.size();++i) {
                    if (from->bytes[i]!=(i<copied ? to->bytes[i] : 0)) return false;
                    if (i<use.count && (!WinEntryReads::physical_width(to->needed[i]) ||
                        (to->needed[i]&~to->bytes[i]))) return false;
                }
                if (appended) proof.relayed=slot;
                else proof.excluded_owner=entry;
                use.relayed=15;
                use.physical=!appended || !to->relay_operand || to->gpr!=to->demanded ||
                    !to->observed_positions(use,15,true);
            } else {
                if (from->bytes!=to->bytes || stack_peers<(relay ? 1u : 2u)) return false;
                const auto expected=1u<<(use.count-1);
                if (direct) {
                    --stack_peers;
                    if (win64_trial_peers(image,target,proof,entry).stack_seen&~expected) return false;
                } else if (from->gpr!=to->gpr) return false;
                --stack_peers;
                proof.required=15;
                proof.excluded_owner=relay ? entry : target;
                const auto other=win64_trial_peers(image,relay ? target : entry,proof,entry);
                return other.stack_seen==expected && other.matching_owner && other.matching_owner!=proof.excluded_owner;
            }
        }
        proof.bank=pointer ? WinCallTrial::Bank::FirstLoad : WinCallTrial::Bank::Consumed;
        proof.required=15;
        bool longer=false;
        return accepts(image,target,entry,proof,use.count,true,longer);
    }
};

WinStackCalls::WinStackCalls()=default;
WinStackCalls::~WinStackCalls()=default;

bool WinStackCalls::imported(const Image &image,const FunctionCode &code,U32 entry,U32 pc,Known &call) {
    if (!code.bound || code.inferred || code.fragment || code.windowed || code.overlap ||
        code.resume_rva || !code.partial.empty() || !image.import_directory.present) return false;
    if (!index) index=std::make_unique<Index>(image,code,nullptr,entry);
    const auto found=index->imports.find(pc);
    if (found==index->imports.end()) return false;
    call=found->second;
    return true;
}

bool WinStackCalls::bind_registers(const Image &image,const FunctionCode &code,U32 entry,
                                   const CallWindow *window,U32 pc,CallInputs &layout,
                                   Known &call,bool setup) {
    if (layout.stack[0] || layout.trial.stack[0] || layout.stack_use.count || layout.alternatives ||
        layout.stack_use.physical || layout.trial.recursive || layout.bounded_body ||
        (code.windowed && !window)) return false;
    const auto op=code.ops.find(pc);
    if (op==code.ops.end() || !op->second.direct || op->second.non_branch_entry) return false;
    const auto target=*op->second.direct;
    if (!target || entry==target) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    const auto it=index->snapshot->sites.find(pc);
    if (it==index->snapshot->sites.end()) return false;
    auto s=it->second;
    const auto result_use=!layout.count && !setup ?
        win64_result_use(image,code,pc,index->forward_work) : WinResultUse{};
    s.consumes_result=layout.closed_stack && result_use.observed;
    if (const auto next=std::next(op);next!=code.ops.end() && !op->second.no_return &&
        !next->second.non_branch_entry && !next->second.remote_label && !next->second.incoming &&
        next->first==pc+op->second.ins.length) {
        const auto &consume=next->second;
        const auto numeric=[&](const FunctionOp &row,int copied=0) {
            const auto width=xmm_numeric_source_bits(row.ins);
            const auto lanes=width==32 ? 1u : 3u;
            if (row.indirect_entry || (width!=32 && width!=64) ||
                xmm_use_lanes(row.ins,row.ops,0)!=lanes) return;
            Byte combined=0;
            for (unsigned i=1;i<4;++i) if ((s.xmm&(1u<<i)) &&
                xmm_use_lanes(row.ins,row.ops,i)==lanes) combined|=static_cast<Byte>(1u<<i);
            if (copied && combined!=(1u<<copied)) return;
            s.next_scalar=static_cast<Byte>(width);
            s.combined=combined;
        };
        numeric(consume);
        // A reduction can first remember the *old* accumulator in
        // another vector. Neither the accumulator nor the result may
        // be overwritten before the operation that reads both.
        if (s.xmm && !s.next_scalar && !consume.indirect_entry &&
            consume.ins.operand_count_visible==2 && xmm_full_copy(consume.ins) &&
            consume.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            consume.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto dest=xmm_id(consume.ops[0].reg.value);
            const auto src=xmm_id(consume.ops[1].reg.value);
            const auto it=std::next(next);
            if (src>0 && src<4 && dest>0 && dest!=src && it!=code.ops.end() &&
                !it->second.incoming && !it->second.remote_label && !it->second.non_branch_entry &&
                it->first==next->first+consume.ins.length) numeric(it->second,src);
        }
    }
    Index::Save proof;
    if (s.stack) {
        // A caller may use the first position as a private spill
        // or pass its address to a register argument.
        const auto saved=index->snapshot->submissions.find(pc);
        if (saved==index->snapshot->submissions.end()) return false;
        const auto &state=saved->second;
        if (index->submitted_bank(image,target,entry,state,s,layout,call)) return true;
        const auto &slot=state.argument(0);
        if (slot.mixed || !slot.writer) return false;
        const auto follow=stack_continuation(image,code,pc,slot.writer,first,slot.bits);
        if (follow!=StackContinuation::Restored) {
            if (follow!=StackContinuation::Unknown) return false;
            if (!slot.used && slot.source && !slot.aliased &&
                guarded_stack_reload(image,code,pc,slot.writer,first,slot.bits,
                                     state.address[5]==state.frame_base ? state.frame_base : -1))
                proof.guarded=true;
            else if (!(proof.restored=index->entry_save(image,code,pc,state))) return false;
        }
        s.stack=false;
    }
    const auto use=index->select(image,target,entry,layout,s,proof,result_use.integer,code,pc,pc+op->second.ins.length);
    if (!use || (use->terminal && !op->second.no_return) ||
        (!use->count && (setup || op->second.no_return))) return false;
    const auto mask=(1u<<use->count)-1;
    CallInputs result;
    result.resolved=!use->physical;
    result.count=use->count;
    result.vectors=use->vectors;
    result.encoded=layout.encoded;
    Known::Literals literals;
    Known::PreparedValues values{};
    unsigned scalar=0;
    for (unsigned i=0;i<result.count;++i) {
        const auto bit=1u<<i;
        const unsigned width=use->bits[i];
        result.bits[i]=width;
        if (use->vectors&bit) {
            if (s.scalars[i]>=width) {
                values[Known::xmm_base+i]={Value::Scalar,truncate(s.floating[i],width)};
                scalar|=bit;
            }
        } else {
            if (!result.encoded && s.written[i]>width) result.bits[i]=s.written[i];
            if (s.literals&bit) {
                literals.values[i]=s.integer[i];
                literals.mask|=bit;
            }
        }
    }
    layout=result;
    call.count=use->count;
    call.inputs=mask;
    call.prepared=use->required;
    call.incomplete=use->physical;
    call.observed=true;
    call.vectors=use->vectors;
    if (literals.mask) call.literals=std::make_shared<Known::Literals>(literals);
    if (scalar) call.prepared_values=std::make_shared<Known::PreparedValues>(values);
    return true;
}

bool WinStackCalls::extra(const Image &image,const FunctionCode &code,U32 entry,const CallWindow *window,
                          U32 pc,const CallInputs &layout) {
    const auto use=proposal(layout);
    const bool single=layout.bounded_body && layout.resolved && layout.trial.site_only && !layout.stack[0];
    if (single) {
        if (code.windowed || layout.count!=1 || layout.bits[0]!=64 || layout.vectors) return true;
    } else if (!use || !use.count || use.count>slots || (code.windowed && !window)) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    if (single) {
        // A bounded object read needs a complete caller submission.
        // Keep indirect stores and competing setters on any arm.
        const auto &sites=index->snapshot->sites;
        const auto at=sites.find(pc);
        if (at==sites.end()) return true;
        const auto &s=at->second;
        return s.stack || s.partial_stack || s.unknown || s.frame_unknown ||
            s.assigned!=1 || !s.whole_group(1) || s.fresh[0]!=64 || s.written[0]!=64;
    }
    const auto it=index->snapshot->submissions.find(pc);
    if (it==index->snapshot->submissions.end()) return false;
    const auto &s=it->second;
    return s.closed && !s.skew && s.argument(use.count).aliased && !separate_object(s,use,use.count);
}

bool WinStackCalls::bind(const Image &image,const FunctionCode &code,U32 entry,const CallWindow *window,
                         U32 pc,CallInputs &layout,Known &call) {
    const auto it=code.ops.find(pc);
    if (it==code.ops.end() || !it->second.direct || it->second.non_branch_entry ||
        it->second.remote_label || it->second.indirect_entry) return false;
    const U32 target=*it->second.direct;
    const bool self=target==entry;
    if (it->second.destination && (!self || code.ops.begin()->first!=entry ||
        it->second.destination!=&code.ops.begin()->second)) return false;
    const bool external=!self && layout.trial.recursive;
    Binding binding{proposal(layout,true)};
    auto &use=binding.use;
    if (!target || !use || image.vectorcall_entry(target)) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    const auto at=index->snapshot->submissions.find(pc);
    if (at==index->snapshot->submissions.end()) return false;
    const auto &s=at->second;
    if (external && (window || code.windowed || code.overlap || code.fragment || code.inferred ||
        !code.bound || code.resume_rva || it->second.no_return || it->second.incoming ||
        layout.stack_use || layout.required || layout.entry_reads || layout.trial.required ||
        layout.trial.holes || layout.trial.typed_setup || layout.trial.site_only ||
        (image.has_entry() && (image.pe.entry_rva==entry || image.pe.entry_rva==target)) ||
        abi_at(image,entry).id!=AbiId::Win64 || abi_at(image,target).id!=AbiId::Win64 ||
        !binding.integer_group(s,Binding::IntegerGroup::Caller))) return false;
    std::optional<WinEntryReads> audit;
    if (self || external || use.recheck || use.check_return || use.discover || binding.needs_lanes(s) ||
        (use.open && (s.unplaced(use.count) || s.argument(use.count).possible))) {
        const auto *owner=self && !window && (!code.switches.empty() || !code.jumps.empty()) ? &code : nullptr;
        audit=index->inputs(image,target,false,owner);
        if (audit && !self && use.recheck && !use.declared && !use.physical && !use.untyped &&
            !use.gaps && !use.floating && !use.vectors && !s.duplicates) {
            const bool full=s.continuous==15 && (s.assigned==15 || (s.common==15 && s.recent==15)) &&
                std::ranges::all_of(s.regs,[](const auto &r){return r.integer_live && !r.vector_live;});
            const bool compared=!full && binding.compared_group(s,*audit);
            if ((full || compared) && win64_addressed_reads(image,*audit,use.stack,index->address_work,
                                                           compared ? use.relayed : 0)) {
                if (compared && !audit->observed_positions(use,15u^use.relayed)) return false;
                binding.compared_relay=compared;
                binding.addressed=binding.peer=true;
            }
        }
        if (!audit || !audit->corroborate(use)) return false;
        if ((self || external) && !index->all_self_calls(image,code,window,entry,target,layout,use,*audit))
            return false;
        if (external) {
            if (!binding.match(s,layout) || binding.peer || binding.holes || binding.missing) return false;
            binding.apply(s,layout,call);
            return true;
        }
        binding.restrict_lanes(s,*audit);
        // Identical peer setups do not override a direct contradiction
        // between a scalar producer and a closed downstream consumer.
        if (!self && use.relayed && use.untyped<=8 && std::has_single_bit(use.untyped) &&
            use.untyped==use.vectors) {
            const auto arg=std::countr_zero(use.untyped);
            const auto typed=s.regs[arg].typed;
            auto check=use;
            if (std::has_single_bit(typed) && win64_scalar_relay(image,*audit,check,index->extra_work) &&
                check.bits[arg]!=32*typed) return false;
        }
    }
    if (!self) binding.continuation(image,code,pc,s,index->snapshot->locals);
    unsigned carried=self ? use.vectors : 0;
    if (!self && use.open && use.vectors && audit && audit->registers_only && audit->normal &&
        !audit->escaped && !audit->conflict && !use.gaps && !use.untyped && !use.physical &&
        !s.duplicates && !s.unplaced(use.count) && !s.frame_unknown) {
        // Dynamic indexing can leave the stack walk open while
        // register inspection is complete. An unchanged XMM value
        // still needs the same typed consumer in both functions.
        unsigned pending=0;
        for (unsigned i=0;i<4;++i)
            if (s.regs[i].inherited && (use.vectors&audit->typed&(1u<<i))) pending|=1u<<i;
        if (pending) {
            const auto before=index->inputs(image,entry,true);
            if (before && before->normal && before->complete && !before->escaped && !before->conflict)
                for (unsigned i=0;i<4;++i)
                    if ((pending&before->typed&(1u<<i)) && !before->gpr[i] &&
                        before->xmm[i]==audit->xmm[i] && audit->xmm[i]==(use.bits[i]==64 ? 3u : 1u))
                        carried|=1u<<i;
        }
    }
    const auto physical=[&] {
        if (self || !audit || layout.unsupported_vectors) return false;
        auto proof=binding;
        if (!proof.observed_stores(s,*audit,layout)) return false;
        proof.apply(s,layout,call);
        return true;
    };
    if (!binding.match(s,layout,carried,!self)) {
        if (physical()) return true;
        if (self || window || code.windowed || code.overlap || code.fragment || code.inferred ||
            !code.bound || !code.partial.empty() || code.resume_rva || it->second.no_return ||
            it->second.incoming) return false;
        if (!audit && use.count<slots && s.argument(use.count).possible) audit=index->inputs(image,target,false);
        if (audit && (index->classified_submission(image,code,target,entry,pc,s,layout,*audit,binding) ||
                      index->saved_submission(image,code,target,entry,pc,s,layout,*audit,binding))) {
            binding.apply(s,layout,call);
            return true;
        }
        Binding forwarded{proposal(layout)};
        if (!index->forwarded_submission(image,target,entry,s,layout,forwarded)) return false;
        forwarded.apply(s,layout,call);
        return true;
    }
    if (binding.stale_bank || binding.checked_reload || binding.shifted) {
        if (binding.competing && !binding.prepared(s)) return false;
        if (!index->consumers(image,entry,target,binding,15)) return false;
    }
    if (!self && binding.peer) {
        auto proof=binding.evidence(layout,s);
        if (binding.open_reload) {
            if (!proof.projected) return false;
            proof.saved_site=pc;
        }
        // An earlier clobber cannot erase a later complete group, but
        // the owner then contributes no vote for its extent. Require
        // matching preparations in two distinct caller bodies.
        if (binding.addressed && (!binding.prepared(s) || (s.frame_unknown && !binding.compared_relay) ||
                                  s.unbounded_store || use.physical || binding.holes)) return false;
        if (binding.compared_relay) {
            proof.projected=true;
            proof.required=15;
            proof.excluded_owner=entry;
        }
        const bool exact=binding.holes || binding.open_tail || binding.open_reload || binding.addressed;
        bool longer=false;
        if (!index->accepts(image,target,entry,proof,use.count,exact,longer)) {
            if (!longer && physical()) return true;
            if (longer || exact || use.physical || use.untyped || use.gaps || use.setters) return false;
            // A complete independent entry walk may account for an
            // operand a shorter trial could not follow. Never ignore
            // a longer preparation observed at another call.
            const auto required=proof.required|binding.missing|use.relayed;
            if (!index->consumers(image,entry,target,binding,required)) return false;
        }
    }
    if (use.physical && !self && audit && binding.tested_receiver(s,*audit,layout.stack_use))
        use.physical=false;
    // An immediate reload into the original register shows a caller
    // save. It cannot limit what a nested helper reads before return.
    if (binding.restores_next && !use.physical && !use.declared) {
        const auto extent=index->saved_extent(image,code,entry,pc,target,s,use,first+8*(use.count+1));
        use.physical=extent==WinExtent::Open;
        binding.assumed_frame=!use.physical && (extent==WinExtent::Assumed || (audit && audit->escaped));
    }
    binding.apply(s,layout,call);
    if (use.physical && !self) {
        // Optional hints cannot spend another site's proof budget.
        if (!audit && index->buffer_work>win64_read_limit) {
            --index->buffer_work;
            audit=cached_stack_reads(image,target,index->buffer_work);
        }
        if (audit && audit->complete && audit->normal && !audit->conflict && !audit->scalar_result &&
            !audit->escaped && !audit->self_call)
            call.result_buffer_candidates=static_cast<Byte>(
                audit->returned_storage&~audit->buffer_exclusions&~use.vectors&3u);
    }
    return true;
}
} // namespace dfa::native
