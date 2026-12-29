#include "native_abi.hpp"
#include "native_stack_calls.hpp"
#include "native_call_predecessors.hpp"
#include "native_local.hpp"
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
#include <functional>
#include <iterator>
#include <vector>

namespace dfa::native {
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
constexpr unsigned first=32;
constexpr unsigned limit=first+8*(slots+1); // Keep a possible extra argument as well.
constexpr int outside=INT_MIN,unknown=INT_MIN+1;
constexpr int ceiling=INT_MAX/4;

int position(int id) {
    return id==1 || id==2 ? id-1 : id==8 || id==9 ? id-6 : -1;
}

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
    Byte xmm=0,typed=0;          // 1: float, 2: double
    // Widths compatible with every *pending* vector definition.
    // Unlike xmm, this never proves a setup on every path.
    Byte pending_lanes=0;
    // Each path either kept this incoming scalar or supplied a new
    // definition covering its low lanes. This does not prove freshness.
    Byte xmm_cover=0;
    bool vector_live=false,inherited=false;
    bool operator==(const Register &) const = default;
    void merge(const Register &other) {
        Integer::merge(other);
        xmm&=other.xmm;
        typed&=other.typed;
        xmm_cover&=other.xmm_cover;
        if (other.vector_live)
            pending_lanes=vector_live ? pending_lanes&other.pending_lanes : other.pending_lanes;
        vector_live|=other.vector_live;
        inherited&=other.inherited;
    }
};

// One union for the entire caller, including reads reached through
// branches after a call. Only an otherwise unread trailing position
// needs this test. All offsets use the frame after its allocation.
struct LocalSlots {
    unsigned space=0,mask=0;
    void touch(unsigned room,int at,unsigned bytes=0) {
        if (at==outside || at==unknown || !space) return;
        const auto pos=std::int64_t(at)+space-room;
        if (pos>=first+slots*8) return;
        const auto lo=pos<first ? 0u : static_cast<unsigned>(pos-first)/8;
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

struct Slot {
    U64 value=0;
    U32 writer=0;
    int pointer=unknown;
    Byte bits=0,source=0,literal=0; // literal is the common low width
    Byte entry=0; // original Win64 ordinal saved without conversion
    bool possible:1=false,used:1=false,mixed:1=false,aliased:1=false,forwarded:1=false;
    bool operator==(const Slot &) const = default;

    void clobber(bool low=false) {
        const bool prior=possible,alias=aliased;
        *this={};
        possible=prior || low;
        aliased=alias || low;
    }
    void merge(const Slot &other) {
        possible|=other.possible;
        aliased|=other.aliased;
        forwarded&=other.forwarded;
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

// A local output pointer may have been moved out of the Win64
// argument bank. Check all paths while its saved copy is live.
// Any value read, spill, implicit argument or unknown edge vetoes
// this proof. A store through the pointer does not return it.
constexpr U64 frame_arguments=win64_abi.arguments();
bool saved_output_only(std::span<const Byte> code,unsigned start,U64 live,unsigned &work) {
    constexpr U64 saved=(1u<<3)|(7u<<5)|(15u<<12);
    if (live&~(saved|frame_arguments)) return false;
    std::map<unsigned,U64> seen;
    std::vector<std::pair<unsigned,U64>> todo{{start,live}};
    while (!todo.empty()) {
        auto [pc,regs]=todo.back();
        todo.pop_back();
        while (regs) {
            if (!work || pc>=code.size()) return false;
            --work;
            auto &known=seen[pc];
            if (!(regs&~known)) break;
            known|=regs;
            Ins ins;
            Operand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(code.subspan(pc),ins,v) || !ins.length ||
                ins.length>code.size()-pc) return false;
            pc+=ins.length;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.length==1) break;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
                if (!ins.raw.imm[0].is_relative) return false;
                const auto dst=std::int64_t(pc)+ins.raw.imm[0].value.s;
                if (dst<0 || std::uint64_t(dst)>=code.size()) return false;
                todo.emplace_back(static_cast<unsigned>(dst),regs);
                if (ins.mnemonic==ZYDIS_MNEMONIC_JMP) break;
            } else if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE &&
                       (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !ins.raw.imm[0].is_relative ||
                        (regs&~saved))) return false;
            U64 overwritten=0;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &arg=v[i];
                if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (regs&(frame_operand(arg.mem.base)|frame_operand(arg.mem.index))) &&
                    arg.actions!=ZYDIS_OPERAND_ACTION_WRITE) return false;
                if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto bit=frame_operand(arg.reg.value);
                if (!(regs&bit)) continue;
                if (arg.actions!=ZYDIS_OPERAND_ACTION_WRITE || arg.size<((bit&65535) ? 32 : 128)) return false;
                overwritten|=bit;
            }
            regs&=~overwritten;
        }
    }
    return true;
}

// An earlier direct frame address can otherwise survive indefinitely
// around a loop in RAX. Exclude that derivation only after a definite
// full write before the first read, possibly in a direct helper.
// An opaque result can still alias every exposed byte of this frame.
// An explicit copy of another incoming frame address remains a veto.
std::optional<bool> initial_frame_result(const Image &image,U32 pc,const Ins &ins,
                                         U64 sources,unsigned &work,U64 &killed) {
    if (!work || !ins.raw.imm[0].value.s || !image.loader_unchanged(pc,ins.length)) return {};
    auto dest=std::int64_t(pc)+ins.length+ins.raw.imm[0].value.s;
    const auto first_target=dest;
    unsigned depth=0;
    const U64 passed=sources&frame_arguments;
    U64 live=passed;
    while (work && dest>0 && dest<image.pe.image_size) {
        --work;
        const auto target=static_cast<U32>(dest);
        const auto piece=image.runtime_piece(target);
        if (!piece || !piece->win64_unwind || piece->begin!=target || piece->entry!=target ||
            piece->end!=piece->entry_end || piece->end<=target || piece->handler_flags ||
            piece->handler || piece->handler_data || image.go_code(target)) return {};
        auto code=image.at(target,true);
        if (code.size()<piece->end-target) return {};
        code=code.first(piece->end-target);
        unsigned used=0;
        const auto base_depth=depth;
        const auto valid=[&](unsigned size) {
            return image.readonly_section(target,size,true) && image.contiguous_code(target,size) &&
                image.loader_unchanged(target,size);
        };
        bool defined=false;
        const auto finish=[&](unsigned start,bool returning=false) -> std::optional<bool> {
            if (!defined || !valid(used)) return {};
            if (live && !returning && (!valid(piece->end-target) ||
                !saved_output_only(code,start,live,work))) return {};
            killed=passed&~sources;
            return (sources&1)!=0;
        };
        for (;;) {
            if (!work || used==code.size()) return {};
            --work;
            Ins step;
            Operand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(code.subspan(used),step,v) || !step.length ||
                step.length>code.size()-used) return {};
            const auto start=used;
            used+=step.length;
            if (address_hint(step)) continue;
            if (!defined && (step.mnemonic==ZYDIS_MNEMONIC_CALL || step.mnemonic==ZYDIS_MNEMONIC_JMP) &&
                step.length==5 && step.raw.imm[0].is_relative && step.raw.imm[0].value.s && valid(used)) {
                if (step.mnemonic==ZYDIS_MNEMONIC_CALL) {
                    const auto allocation=depth-base_depth;
                    if (work<2 || depth>ceiling-8 || allocation<first || allocation%16!=8) return {};
                    work-=2;
                    Ins leave;
                    Operand tail[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                    if (!intel_decoder().read(code.subspan(used),leave,tail) ||
                        leave.mnemonic!=ZYDIS_MNEMONIC_ADD || tail[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                        tail[0].reg.value!=ZYDIS_REGISTER_RSP || tail[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                        tail[1].imm.value.u!=allocation || used+leave.length>=code.size() ||
                        code[used+leave.length]!=0xc3 || !valid(used+leave.length+1)) return {};
                    depth+=8;
                }
                dest=std::int64_t(target)+used+step.raw.imm[0].value.s;
                if (dest==first_target || dest==target) return {};
                break;
            }
            if (step.mnemonic==ZYDIS_MNEMONIC_RET && step.length==1 && depth==base_depth)
                return finish(start,true);
            if (step.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                (step.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return finish(start);
            switch (step.mnemonic) {
            case ZYDIS_MNEMONIC_PUSH: case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX:
            case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
            case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_CMP:
                break;
            default: return finish(start);
            }
            U64 written=0;
            bool relative=false,carry=false,store=false;
            for (unsigned j=0;j<step.operand_count;++j) {
                const auto &arg=v[j];
                if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto mask=frame_operand(arg.mem.base)|frame_operand(arg.mem.index);
                    if (!defined && (mask&1)) return {};
                    store|=(arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
                    if (step.mnemonic==ZYDIS_MNEMONIC_LEA || (arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) {
                        carry|=(mask&live)!=0;
                        const bool own=arg.mem.base==ZYDIS_REGISTER_RSP &&
                            arg.mem.index==ZYDIS_REGISTER_NONE && arg.mem.disp.value>=0 &&
                            std::uint64_t(arg.mem.disp.value)<depth;
                        relative|=(mask&sources) && !own;
                    }
                }
                if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                const auto bit=frame_operand(arg.reg.value);
                if (arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ) {
                    if (!defined && bit==1) return {};
                    relative|=(sources&bit)!=0;
                    carry|=(live&bit)!=0;
                }
                if (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                    if (arg.size<32 || (arg.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                        if (bit==1) return {};
                        if (!(sources&bit)) written|=bit;
                    } else written|=bit;
                }
            }
            if (written&(1u<<4)) {
                if (step.mnemonic==ZYDIS_MNEMONIC_PUSH && step.operand_width==64 && depth<=ceiling-8)
                    depth+=8;
                else if (step.mnemonic==ZYDIS_MNEMONIC_SUB && v[0].reg.value==ZYDIS_REGISTER_RSP &&
                         v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.u<=ceiling-depth)
                    depth+=static_cast<unsigned>(v[1].imm.value.u);
                else if (step.mnemonic==ZYDIS_MNEMONIC_ADD && v[0].reg.value==ZYDIS_REGISTER_RSP &&
                         v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.u==depth-base_depth)
                    depth=base_depth;
                else return finish(start);
            }
            if (step.mnemonic==ZYDIS_MNEMONIC_XOR && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==v[1].reg.value && v[0].size>=32)
                relative=carry=false;
            if (carry && store) return {};
            if (carry) live|=written;
            else live&=~written;
            if (relative) sources|=written;
            else sources&=~written;
            defined|=(written&1)!=0;
        }
    }
    return {};
}

struct CallProof {
    DirectLeafCache leaves;
    unsigned leaf_work,frame_work,prefix_work;
    explicit CallProof(unsigned ops):leaf_work(ops*16+256),frame_work(ops*32+256),prefix_work(ops*8+256) {}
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
        const auto i=position(id);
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
    U32 incoming=0,incoming64=0,zero_extended=0;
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
        Byte slot=0;
        bool operator==(const Condition &) const = default;
    } condition;
    Byte tested=0,predicates=0;
    WinPreservedInputs prior;
    void prepare(Byte bit,bool definite=true) {
        assigned|=bit;
        residual|=bit;
        tested&=static_cast<Byte>(~bit);
        predicates&=static_cast<Byte>(~bit);
        recent|=bit;
        common=static_cast<Byte>(definite ? common|bit : common&~bit);
        continuous=static_cast<Byte>(definite ? continuous|bit : continuous&~bit);
    }
    bool reset=false,saved_input=false,saved_memory=false,unbounded_store=false,rbp_defined=false;
    bool frame_unknown=false,unknown_submission=false;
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
        }
    }
    void merge(const State &other) {
        room=std::min(room,other.room);
        frame_sources|=other.frame_sources;
        frame_spills|=other.frame_spills;
        if (entry_sp!=other.entry_sp) entry_sp=unknown;
        incoming&=other.incoming;
        incoming64&=other.incoming64;
        if (previous!=other.previous) previous=0;
        guard&=other.guard;
        if (condition!=other.condition) condition={};
        // This mask qualifies a *pending* definition. A predecessor
        // without one imposes no condition. On every predecessor with
        // a definition the same register must actually have been used.
        Byte still_tested=0;
        for (unsigned i=0;i<4;++i) {
            const auto bit=static_cast<Byte>(1u<<i);
            if ((regs[i].integer_live || other.regs[i].integer_live) &&
                (!regs[i].integer_live || (tested&bit)) &&
                (!other.regs[i].integer_live || (other.tested&bit))) still_tested|=bit;
        }
        tested=still_tested;
        predicates&=other.predicates;
        assigned|=other.assigned;
        accessed&=other.accessed;
        residual|=other.residual;
        prior.merge(other.prior);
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
    }

    void overwrite(unsigned id) {
        if (id>=32) return;
        incoming&=~(1u<<id);
        incoming64&=~(1u<<id);
        if (!(sources&(1u<<id))) return;
        for (auto &cell:stack) if (cell.source==id+1) cell.source=0;
        sources&=~(1u<<id);
    }
    // Some guarded paths copy a value into a volatile register before
    // testing the original. Others branch on arithmetic flags while
    // leaving a result in that bank (e.g. MUL and its high half).
    // Keep these definitions available to positive consumers. Only a
    // separate, closed getter proof may treat them as temporaries.
    void test_result(const Ins &ins,const Operand *v) {
        const auto before=condition;
        condition={};
        const auto flags=ins.cpu_flags;
        // The comparison can drive a data selection instead of a
        // branch. Keep this weaker observation out of positive argument
        // inference. A write below still removes it, even a partial one.
        if (guard && flags && flags->tested &&
            (ins.meta.category==ZYDIS_CATEGORY_CMOV || ins.meta.category==ZYDIS_CATEGORY_SETCC))
            tested|=static_cast<Byte>(guard&15);
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (flags && flags->tested && !(flags->tested&~before.flags)) tested|=before.slot;
            return;
        }
        const auto n=ins.operand_count_visible;
        if (!n) return;
        const auto m=ins.mnemonic;
        if (v[0].size<32) {
            // SETcc can start a byte-sized condition, but a late
            // partial overwrite of a real setter cannot erase it.
            if (flags && v[0].size==8 && n==2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(v[0].reg.value) &&
                (m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND)) {
                const auto arg=position(gpr_number(v[0].reg.value));
                if (arg>=0 && (predicates&(1u<<arg)))
                    condition={flags->modified,ZYDIS_REGISTER_NONE,static_cast<Byte>(1u<<arg)};
            }
            return;
        }
        if (n==1 && (m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL)) {
            condition={ZYDIS_CPUFLAG_OF|ZYDIS_CPUFLAG_CF,ZYDIS_REGISTER_NONE,2};
            return;
        }
        if (n!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
        if (before.copy!=ZYDIS_REGISTER_NONE && flags && v[0].reg.value==before.copy &&
            ((m==ZYDIS_MNEMONIC_TEST && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
              v[1].reg.value==before.copy) ||
             (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE))) {
            condition={flags->modified,ZYDIS_REGISTER_NONE,before.slot};
            return;
        }
        const auto arg=position(gpr_number(v[0].reg.value));
        if (arg<0 || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
        const auto slot=static_cast<Byte>(1u<<arg);
        if (m==ZYDIS_MNEMONIC_MOV && gpr_number(v[1].reg.value)==0)
            condition={0,v[1].reg.value,slot};
        else if (flags && v[0].reg.value!=v[1].reg.value &&
                 (m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_ADD ||
                  m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR))
            condition={flags->modified,ZYDIS_REGISTER_NONE,slot};
    }
    // The guard consumes the comparison, not every previous
    // assignment. Preserve competition on a plain CMP without a
    // branch, a redefinition before the branch, and a direct copy
    // between the two banks (as in a variadic call).
    void compare(const Ins &ins,const Operand *v) {
        const auto flags=ins.cpu_flags;
        if (!flags) return;
        if (guard && ins.meta.category==ZYDIS_CATEGORY_COND_BR && flags->tested) {
            for (unsigned i=0;i<4;++i) {
                if (duplicates&(1u<<i)) continue;
                if (guard&(1u<<i)) regs[i].integer_live=false;
                if (guard&(16u<<i)) {
                    regs[i].vector_live=false;
                    regs[i].pending_lanes=0;
                }
            }
            continuous&=static_cast<Byte>(~guard);
            guard=0;
        }
        if (!(flags->modified|flags->set_0|flags->set_1|flags->undefined)) return;
        guard=0;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
        case ZYDIS_MNEMONIC_COMISS: case ZYDIS_MNEMONIC_COMISD:
        case ZYDIS_MNEMONIC_UCOMISS: case ZYDIS_MNEMONIC_UCOMISD:
        case ZYDIS_MNEMONIC_VCOMISS: case ZYDIS_MNEMONIC_VCOMISD:
        case ZYDIS_MNEMONIC_VUCOMISS: case ZYDIS_MNEMONIC_VUCOMISD:
            break;
        default: return;
        }
        for (unsigned j=0;j<ins.operand_count_visible;++j) {
            if (v[j].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            auto g=position(gpr_number(v[j].reg.value)),x=xmm_id(v[j].reg.value);
            if (g>=0) guard|=static_cast<Byte>(1u<<g);
            if (x>=0 && x<4) guard|=static_cast<Byte>(16u<<x);
        }
    }
    void forget_stack(int lower=unknown,bool unbased=false,bool indirect=false) {
        // A possible clobber is not evidence of an additional
        // argument. Drop values and aliases to their sources, but
        // keep any real competing assignments on the path.
        clobber_from=clobber_from==outside ? lower : std::min(clobber_from,lower);
        if (!unbased) frame_unknown=true;
        if (!indirect) unknown_submission=true;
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
        condition={};
        guard=recent=common=continuous=tested=predicates=0;
        above=true;
        sources=0;
        clobber_from=outside;
        entry_sp=frame_base=frame_limit=unknown;
        for (auto &a:address) if (a!=outside) a=unknown;
        address[4]=0;
    }
    void clobber(const Image &image,U32 ip,const FunctionOp &op,CallProof &proof) {
        const auto &ins=op.ins;
        const bool direct=closed && !skew && room>=first && ins.length==5 &&
            ins.raw.imm[0].is_relative && !op.names && !op.no_return;
        WinPreservedInputs candidates;
        if (direct) for (unsigned i=0;i<4;++i) {
            const auto bit=static_cast<Byte>(1u<<i);
            const auto &r=regs[i];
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
            for (unsigned i=0;i<4;++i) if (kept&(1u<<bank[i]))
                prior.gpr|=static_cast<Byte>(candidates.gpr&(1u<<i));
            prior.f32=static_cast<Byte>(candidates.f32&(kept>>16));
            prior.f64=static_cast<Byte>(candidates.f64&(kept>>16));
            prior.competing=static_cast<Byte>(candidates.competing&(prior.f32|prior.f64));
        }
        constexpr unsigned volatile_regs=win64_abi.volatile_gpr;
        if (direct && (frame_sources&(volatile_regs|frame_arguments))) {
            U64 killed=0;
            const auto initial=initial_frame_result(image,ip,ins,frame_sources,proof.prefix_work,killed);
            frame_sources&=~killed;
            if (initial.value_or((frame_sources&(frame_arguments|1u))!=0)) frame_sources|=1;
            else frame_sources&=~U64{1};
        }
        residual=closed && !skew && room>=first && !op.no_return ?
            win64_residual_inputs(image,ip,op,residual) : 255;
        // A subsequent call owns its home area and may use every
        // outgoing slot. No stack or literal facts pass through it.
        stack={};
        entry_sp=unknown;
        condition={};
        guard=duplicates=assigned=recent=common=continuous=tested=predicates=accessed=0;
        reset=true;
        saved_input=saved_memory=non_home_save=unbounded_store=frame_unknown=unknown_submission=false;
        incoming=incoming64=0;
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
        address.fill(unknown);
        address[4]=0;
        condition={};
        guard=duplicates=recent=common=continuous=tested=predicates=0;
        assigned=residual=255;
        accessed=0;
        prior={};
        reset=false;
        incoming=incoming64=0;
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
            for (auto &s:stack) s.pointer=offset(s.pointer,-delta);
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
    void stack_access(U32 ip,const FunctionOp &op,unsigned operand,const Operand &v,int at);
    struct Pushed {
        U64 value=0;
        unsigned remaining=0;
    };
    bool repeat_transfer(const Ins &);
    void step(const Image &image,U32 ip,const FunctionOp &op,Pushed &top,LocalSlots &locals,
              CallProof &proof);
    void define_xmm(const Image &,U32 ip,const FunctionOp &,int id,bool direct);
    void exchange(int a,int b,unsigned width);
    void define_gpr(const FunctionOp &op,Byte width,bool conditional,int id,bool direct,
                    int pointer,std::optional<U64> literal,bool full_result=false);
};

void State::stack_access(U32 ip,const FunctionOp &op,unsigned operand,const Operand &v,int at) {
    const auto &ins=op.ins;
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
        !op.names && !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
        const auto arg=position(gpr_number(v.mem.base));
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
    const bool fixed=!operand && fixed_memory_assignment(ins,op.ops);
    const bool ordinary=!operand && (v.actions==ZYDIS_OPERAND_ACTION_WRITE || fixed) && !(at%8) &&
        at>=0 && end<=int(limit) && !op.names &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
        ((v.size<=64 && std::has_single_bit(unsigned(v.size)) &&
          (fixed || ins.mnemonic==ZYDIS_MNEMONIC_MOV || stack_setcc(ins,v) || xmm_store_copy(ins,op.ops))) ||
         (v.size>64 && !(v.size%64) && xmm_store_copy(ins,op.ops) && op.ops[1].size==v.size));
    for (unsigned i=low;i<high;++i) {
        auto &s=stack[i];
        if (write) {
            if (read && !fixed) s.used=true;
            if (at>int(8*i)) {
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
                    s.forwarded=false;
                    s.pointer=unknown;
                    s.mixed=true;
                    s.literal=std::min(s.literal,s.bits);
                    s.value=truncate(s.value,s.literal);
                }
                continue;
            }
            const bool competing=frame_store && s.bits && s.bits!=v.size;
            s={};
            s.possible=true;
            s.used=read && !fixed;
            // Only a store through an alias can contradict the direct
            // store check. An unrelated temporary does not turn an
            // older RSP/RBP spill into an extra argument.
            s.aliased=v.mem.index!=ZYDIS_REGISTER_NONE ||
                (v.mem.base!=ZYDIS_REGISTER_RSP && !frame_store);
            if (!ordinary || competing) continue;
            s.bits=static_cast<Byte>(std::min<unsigned>(v.size,64));
            if (v.size>64) continue;
            s.writer=ip;
            if (ins.operand_count_visible<2) continue;
            const auto &src=op.ops[1];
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
                        s.forwarded=((v.size==64 ? incoming64 : incoming)&(1u<<(16+x)))!=0;
                        s.source=static_cast<Byte>(17+x);
                        sources|=1u<<(16+x);
                    }
                    continue;
                }
                if (base!=4 && !high_byte(src.reg.value) && src.size==v.size) {
                    if (v.size==64 && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        position(base)>=0 && integer(base).entry==position(base)+1)
                        s.entry=integer(base).entry;
                    if (v.size>=32) s.forwarded=((v.size==64 ? incoming64 : incoming)&(1u<<base))!=0;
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

void State::define_gpr(const FunctionOp &op,Byte width,bool conditional,int id,bool direct,
                       int pointer,std::optional<U64> literal,bool full_result) {
    const auto bit=1u<<id;
    // A register CMOV is the meet of the old destination and the
    // selected source. It cannot turn a missing assignment, a
    // partial write or an unmodified input into a definite setter.
    // Do not carry a literal, pointer alias or ordinal through it.
    const auto &ins=op.ins;
    const bool bias=direct && !conditional && width==64 && address[id]==outside &&
        ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        op.ops[1].imm.value.s &&
        (ins.mnemonic==ZYDIS_MNEMONIC_ADD || ins.mnemonic==ZYDIS_MNEMONIC_SUB);
    const auto selected=conditional && direct && (width==32 || width==64) &&
        ins.meta.category==ZYDIS_CATEGORY_CMOV && ins.operand_count_visible==2 &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].size==width ?
        gpr_number(op.ops[1].reg.value) : -1;
    const auto supplied=[&](int reg) {
        const auto &r=integer(reg);
        return r.fresh==64 && r.written>=width && (width==32 || address[reg]==outside);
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
        ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto mask=truncate(op.ops[1].imm.value.u,width);
        if ((ins.mnemonic==ZYDIS_MNEMONIC_SHR && (mask&(width-1))) ||
            (ins.mnemonic==ZYDIS_MNEMONIC_AND && mask && mask!=truncate(~U64{},width) &&
             std::has_single_bit(mask+1))) field=width;
    }
    if (choice) pointer=address[id]==outside && address[selected]==outside ? outside : unknown;
    // In a frame-pointer-omitted function RBP can be a general
    // pointer. Only a complete, independent definition establishes
    // that use. Partial updates or a missing predecessor do not.
    if (id==5 && direct && !conditional && width>=32 &&
        !(op.ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
        (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA || literal))
        rbp_defined=true;
    overwrite(id);
    constants&=~bit;
    const bool copy=direct && width==64 && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
        op.ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
    const auto from=copy ? gpr_number(op.ops[1].reg.value) : -1;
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
    const auto arg=position(id);
    if (arg>=0) {
        const bool predicate=direct && width==8 && !conditional && !(assigned&(1u<<arg)) &&
            op.ins.meta.category==ZYDIS_CATEGORY_SETCC && !high_byte(op.ops[0].reg.value);
        const auto mask=static_cast<Byte>(1u<<arg);
        prepare(mask,direct && width && (!conditional || (choice && (common&mask))));
        if (predicate) predicates|=static_cast<Byte>(1u<<arg);
        guard&=static_cast<Byte>(~(1u<<arg));
    }
    auto &r=integer(id);
    // A positional copy can explain a shifted wrapper input, but
    // does not claim that the destination kept its own entry value.
    const auto source=position(from);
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
    const auto &v=op.ops[0];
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
        bool known,bounded,input,wide;
    };
    const auto read=[&](unsigned id) {
        const auto bit=1u<<id;
        return Source{integer(id),constant[id],address[id],bool(constants&bit),
                      bool(zero_extended&bit),bool(incoming&bit),bool(incoming64&bit)};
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
        if (src.input) incoming|=bit;
        if (src.wide && width==64) incoming64|=bit;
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
        const auto i=position(id);
        if (i<0) return;
        guard&=static_cast<Byte>(~(1u<<i));
        if (a!=b) prepare(static_cast<Byte>(1u<<i),value.fresh==64 && value.written>=32);
    };
    write(a,right);
    if (a!=b) write(b,left);
}

// The value of an XMM lane and its numeric interpretation are separate.
// MOVQ and MOVD preserve bits, but cannot by themselves select the ABI
// bank of an unread argument. Packed upper elements do not supply proof.
void State::define_xmm(const Image &image,U32 ip,const FunctionOp &op,int id,bool direct) {
    if (id>=16) return;
    overwrite(16+id);
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    Byte available=0,typed=0,known=0;
    U64 value=0;
    if (direct) for (unsigned bits:{32u,64u}) {
        const auto need=bits==32 ? 1u : 3u;
        const auto effect=xmm_write(ins,op.ops,need);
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
        const auto &src=op.ops[last];
        std::optional<U64> raw;
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==bits && xmm_load_copy(ins,op.ops)) {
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

void State::step(const Image &image,U32 ip,const FunctionOp &op,Pushed &top,LocalSlots &locals,
                 CallProof &proof) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    test_result(ins,op.ops);
    compare(ins,op.ops);
    if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) recent=common=0;
    // The window and the independent peer walk see the original bytes,
    // not the transient push/pop rewrites of a small function. Keep
    // both SP adjustments and discard the pending copy on a block edge.
    if (top.remaining) {
        const bool clear=!op.names && !op.folded && !op.non_branch_entry && !op.remote_label;
        if (clear && popped_gpr(ins,op.ops)) {
            top.remaining=0;
            adjust(8);
            frame_sources&=~frame_operand(op.ops[0].reg.value);
            return define_gpr(op,64,false,gpr_number(op.ops[0].reg.value),true,outside,top.value);
        }
        if (!clear || !between_stack_copies(ins,op.ops)) top.remaining=0;
        else --top.remaining;
    }
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        for (auto i:bank) {
            escaped|=address[i]!=outside;
            locals.touch(room,address[i]);
        }
        for (const auto &s:stack) escaped|=s.bits==64 && s.pointer!=outside && !s.literal;
        return clobber(image,ip,op,proof);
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
    const auto &dst=op.ops[0],&src=op.ops[1];
    const auto n=ins.operand_count_visible;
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
            (m!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.ops))) non_home_save=true;
    };
    if (n==2) {
        save(dst,src);
        if (exchange_pair) save(src,dst);
    }
    if (n==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==64 &&
        ((m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==src.reg.value) ||
         (m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 &&
          src.mem.base==dst.reg.value && !src.mem.disp.value && src.mem.index==ZYDIS_REGISTER_NONE))) return;
    if (m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64) {
        if (!op.names && !op.folded && pushed_literal(ins,op.ops)) top={pushed_number(op),8};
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
        return define_gpr(op,0,false,gpr_number(dst.reg.value),false,unknown,{});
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
        incoming&=65535;
        incoming64&=65535;
        for (auto bits=sources&0xffff0000u;bits;bits&=bits-1) overwrite(std::countr_zero(bits));
        for (auto &r:regs) {
            r.xmm=r.typed=r.xmm_cover=r.pending_lanes=0;
            r.inherited=false;
            r.vector_live=m!=ZYDIS_MNEMONIC_VZEROALL;
        }
    }
    Operand scratch[ZYDIS_MAX_OPERAND_COUNT];
    const auto all=data_operands(image,ip,op,scratch);
    if (!all.data()) return uncertain();
    const bool lea=m==ZYDIS_MNEMONIC_LEA;
    // A prior MOVQ between the two alternatives is no longer a
    // duplicated argument after an independent overwrite. Inspect
    // both operands of this instruction before adding new pairs.
    if (duplicates && n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        dst.actions==ZYDIS_OPERAND_ACTION_WRITE && dst.size>=32) {
        const auto id=position(gpr_number(dst.reg.value));
        const auto i=id>=0 ? id : xmm_id(dst.reg.value);
        if (i>=0 && i<4) duplicates&=static_cast<Byte>(~(1u<<i));
    }
    const auto consume=[&](Reg reg) {
        // A comparison leaves both candidate registers in place.
        // In particular it cannot exclude an integer/FP duplicate.
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
            m==ZYDIS_MNEMONIC_UCOMISS || m==ZYDIS_MNEMONIC_UCOMISD ||
            m==ZYDIS_MNEMONIC_COMISS || m==ZYDIS_MNEMONIC_COMISD ||
            m==ZYDIS_MNEMONIC_VCOMISS || m==ZYDIS_MNEMONIC_VCOMISD ||
            m==ZYDIS_MNEMONIC_VUCOMISS || m==ZYDIS_MNEMONIC_VUCOMISD) return;
        if (const auto i=position(gpr_number(reg));i>=0) {
            regs[i].integer_live=false;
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
            const auto source=position(gpr_number(v.reg.value));
            const bool pair=j && n && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ((source>=0 && source==xmm_id(dst.reg.value)) ||
                 (xmm_id(v.reg.value)>=0 && xmm_id(v.reg.value)==position(gpr_number(dst.reg.value)))) &&
                !(j+1==n && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && xmm_integer_conversion(ins));
            if (pair) duplicates|=static_cast<Byte>(1u<<(source>=0 ? source : xmm_id(v.reg.value)));
            if (!pair && !exchange_pair && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) consume(v.reg.value);
        } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            consume(v.mem.base);
            consume(v.mem.index);
            const auto at=memory(ins,v);
            const bool relative=(frame_sources&(frame_operand(v.mem.base)|frame_operand(v.mem.index)))!=0;
            // An LEA can merely address a single store. If the
            // pointer escapes, touch the rest of the object too.
            if (lea) {
                from_frame|=relative;
                locals.touch(room,at,1);
            }
            else {
                const auto range=at==unknown && relative ? ~U64{} : frame_words(at,v.size);
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) from_frame|=(frame_spills&range)!=0;
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) stored|=range;
                if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (j || !fixed_memory_assignment(ins,op.ops)))
                    locals.touch(room,at,v.size/8);
                stack_access(ip,op,j,v,at);
            }
        }
    }

    const auto expose=[&](const Operand &to,const Operand &from) {
        if (to.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(to.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
            from.type!=ZYDIS_OPERAND_TYPE_REGISTER) return;
        const auto id=gpr_number(from.reg.value);

        if (id>=0 && from.size==64 && address[id]!=outside) {
            locals.touch(room,address[id]);
            escaped=true;
        }
    };
    if (n>=2) expose(dst,src);
    if (exchange_pair) {
        expose(src,dst);
        // For memory XCHG the normal read/write tracking above must
        // run first. The loaded register below loses all setter facts.
        if (!op.names && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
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
        const auto value=fixed_width::gpr_definition(ins,op.ops,[&](Reg reg,unsigned * =nullptr) {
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
    bool self=false;
    if (n>=2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)>=0) {
        const auto id=gpr_number(dst.reg.value);
        if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto source=gpr_number(src.reg.value);
            if (source>=0) {
                if (dst.size==64) pointer=address[source];
                self=source==id && dst.reg.value==src.reg.value;
            }
        } else if (lea && src.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.size==64) {
            pointer=memory(ins,src);
            self=src.mem.base==dst.reg.value && !src.mem.disp.value && src.mem.index==ZYDIS_REGISTER_NONE;
        } else if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.size==64) {
            const auto at=memory(ins,src);
            if (at>=0 && at<int(limit) && !(at%8) && stack[at/8].bits==64)
                pointer=stack[at/8].pointer;
            else if (!escaped && !partial_alias(at,8)) pointer=outside;
        } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                   src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && dst.size==64 &&
                   src.imm.value.s>=-ceiling && src.imm.value.s<=ceiling)
            pointer=offset(address[id],(m==ZYDIS_MNEMONIC_ADD ? 1 : -1)*src.imm.value.s);
        else if (dst.size==64 && ins.address_width==64 && !op.names &&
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
                op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) pointer=outside;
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
    } else if (n==1 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && !op.names) {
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
    U32 via=0,wide=0;
    if (n==2 && !op.names && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        dst.actions==ZYDIS_OPERAND_ACTION_WRITE) {
        const auto to=gpr_number(dst.reg.value);
        const auto x=xmm_id(dst.reg.value);
        if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && entry_sp>=0 && !escaped &&
            (src.size==32 || src.size==64) && src.actions==ZYDIS_OPERAND_ACTION_READ &&
            ((to>=0 && m==ZYDIS_MNEMONIC_MOV) || (x>=0 && x<16 && xmm_load_copy(ins,op.ops)))) {
            const auto pos=memory(ins,src);
            if (!(pos%8) && pos>=entry_sp+40 && pos<entry_sp+40+int(slots*8)) {
                via=1u<<(to>=0 ? to : 16+x);
                if (src.size==64) wide=via;
            }
        } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto from=gpr_number(src.reg.value),lane=xmm_id(src.reg.value);
            if (to>=0 && from>=0 && m==ZYDIS_MNEMONIC_MOV && dst.size>=32) {
                if (incoming&(1u<<from)) via=1u<<to;
                if (dst.size==64 && (incoming64&(1u<<from))) wide=via;
            } else if (x>=0 && x<16 && lane>=0 && lane<16 && xmm_full_copy(ins)) {
                if (incoming&(1u<<(16+lane))) via=1u<<(16+x);
                if (incoming64&(1u<<(16+lane))) wide=via;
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
            const bool direct=!j && n && !op.names && m!=ZYDIS_MNEMONIC_XCHG && !self;
            const auto width=high_byte(v.reg.value) ? 0 : static_cast<Byte>(v.size);
            if (self && !j && width==64) continue;
            // The high product and the remainder are new values even
            // when the dividend reads the old RDX:RAX pair. A hidden
            // update of a string cursor or a conditional write isn't.
            const bool product=!op.names && !conditional && width>=32 && (
                (j>=n && id==2 && (m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO ||
                 (n==1 && (m==ZYDIS_MNEMONIC_DIV || m==ZYDIS_MNEMONIC_IDIV ||
                           m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL)))) ||
                (m==ZYDIS_MNEMONIC_MULX && j==1 && n==3));
            // MOV edx,edx is a real zero extension. It neither supplies
            // a fresh argument nor turns an independent integer into an
            // escaping frame pointer. Keep uncertain frame aliases open.
            const bool narrow_self=!j && self && !op.names && width==32 && !conditional &&
                m==ZYDIS_MNEMONIC_MOV && address[id]==outside;
            // CDQE is a sign extension of EAX, often the second
            // factor of a scaled address. It does not create a fresh
            // setter or preserve a literal or the high zero bits.
            const bool extend=!n && !op.names && !conditional && m==ZYDIS_MNEMONIC_CDQE &&
                !id && width==64 && !escaped && (zero_extended&1u) && address[0]==outside;
            define_gpr(op,static_cast<Byte>(width),conditional,id,direct || product,
                       direct ? pointer : (narrow_self || extend || (product && width==32)) ? outside : unknown,
                       direct ? literal : std::nullopt,product);
        } else if (const auto x=xmm_id(v.reg.value);x>=0) {
            define_xmm(image,ip,op,x,!j && n && !conditional && !op.names);
        }
    }
    incoming|=via;
    incoming64|=wide;
}

// Only basic-block entries carry a full state. Keep the worklist and
// the original branch multiplicities independent: a repeated switch
// destination needs one transfer but may explain many incoming edges.
struct Point {
    FlowInstruction flow;
    const FunctionOp *op;
    U32 incoming=0,expected=0;
    U32 resume=0,group=0;
    bool preserves=false,descent=false;
    std::uint16_t block=UINT16_MAX;
    // Index range in Caller::successors. There are at most 32768
    // distinct transfers in the bounded graph.
    std::uint16_t begin=0,end=0;
};
struct Block {
    State before;
    bool pending=false,addresses_only=false;
};
using Submissions=std::map<U32,State>;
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
    result.saved_input=s.saved_input;
    result.saved_memory=s.saved_memory;
    result.non_home_save=s.non_home_save;
    result.original=s.original();
    result.accessed=s.accessed;
    result.assigned=s.assigned;
    result.residual=s.residual;
    result.tested=s.tested;
    result.common=s.common;
    result.continuous=s.continuous;
    result.recent=s.recent;
    result.duplicates=s.duplicates;
    if (s.reset && s.closed && !s.skew) result.prior=s.prior;
    for (unsigned i=0;i<4;++i) {
        const auto &r=s.regs[i];
        const auto bit=static_cast<Byte>(1u<<i);
        result.bits[i]=r.bits;
        if (r.adjusted==i+1) result.adjusted|=bit;
        result.fresh[i]=r.fresh;
        result.written[i]=r.written;
        result.lanes[i]=r.xmm;
        result.pending_lanes[i]=r.pending_lanes;
        result.typed[i]=r.typed;
        if (r.integer_live) result.gpr|=bit;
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

struct Caller {
    const Image &image;
    const FunctionCode &code;
    const CallWindow *window;
    U32 entry;
    std::span<const FlowInstruction> peer{};
    Image::StackAllocation frame{};
    LocalSlots locals;
    int bias=outside;
    bool padded=false,checked_loops=false,project_roots=false;
    std::map<U32,const std::vector<U32> *> conditional;
    std::vector<Point> ops;
    struct Common {
        U32 count=0;
        bool indexed=false,visited=false;
        std::uint16_t begin=0,end=0;
        State before;
    };
    std::vector<Common> common;
    std::vector<Block> blocks;
    std::vector<unsigned> successors,pending;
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
        if (!peer.empty()) {
            if (peer.front().ip!=entry) return false;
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
            owner->end!=owner->entry_end || (!window && peer.empty() && owner->end!=*code.bound) ||
            (!peer.empty() && owner->handler_flags) ||
            owner->end<=entry || !image.contiguous_code(entry,owner->end-entry)) return false;
        if (auto f=image.fixed_stack_allocation(owner->end-1)) frame=*f;
        // Use the same intact prefix with or without a rendering
        // window. graph() separately rejects prologue re-entry,
        // interior calls and edges bypassing the allocation.
        else if (auto fp=checked_pointer_frame(image,entry,owner->end)) {
            frame={entry,fp->body,owner->end,fp->bytes,fp->probe_call,fp->first_save};
            bias=static_cast<int>(fp->bias);
        } else frame=outgoing_prefix(image,entry,owner->end);
        if (frame.begin!=entry || frame.end!=owner->end || frame.body<=entry ||
            frame.body>=frame.end || (!frame.bytes && frame.first_save) ||
            frame.bytes>ceiling || !local_coverage()) return false;
        if (frame.probe_call) {
            Ins ins;
            Operand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(frame.probe_call,true),ins,args) ||
                ins.mnemonic!=ZYDIS_MNEMONIC_CALL || ins.length!=5 || !ins.raw.imm[0].is_relative) return false;
            const auto target=std::int64_t(frame.probe_call)+ins.length+ins.raw.imm[0].value.s;
            if (target<=0 || target>UINT32_MAX ||
                !preserved_probe_call(image,frame.probe_call,static_cast<U32>(target),96)) return false;
            if (!intel_decoder().read(image.at(frame.probe_call+5,true),ins,args) ||
                ins.mnemonic!=ZYDIS_MNEMONIC_SUB || ins.operand_count_visible!=2 ||
                args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || args[0].reg.value!=ZYDIS_REGISTER_RSP ||
                !((args[1].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].reg.value==ZYDIS_REGISTER_RAX) ||
                  (args[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && args[1].imm.value.u==frame.bytes))) return false;
        }
        return true;
    }

    unsigned find(U32 ip) const {
        const auto it=std::lower_bound(ops.begin(),ops.end(),ip,
            [](const Point &p,U32 ip){return p.flow.ip<ip;});
        return it!=ops.end() && it->flow.ip==ip ? static_cast<unsigned>(it-ops.begin()) : UINT32_MAX;
    }

    template<class Visit> bool edges(const FlowInstruction &op,const Visit &visit) const {
        if (op.flow==Flow::Jump || op.flow==Flow::Conditional) {
            // A tail transfer and a jump back to the function entry
            // start a new call context. An interior edge may not bypass
            // the prologue which established the private frame.
            if (op.target==entry || op.target==UINT32_MAX) return false;
            if (op.target<entry || op.target>=frame.end) return true;
            return visit(op.target,1);
        }
        if (op.flow!=Flow::IndirectJump) return true;
        if (auto it=switches().find(op.ip);it!=switches().end()) {
            const auto &table=it->second;
            if (table.possible() && !table.checked_local_domain() && !checked_loops) return false;
            bool ok=true;
            table.each_transfer([&](U32 to,unsigned n) {if (ok) ok=visit(to,n);});
            // Uncertain case labels are harmless only when all local
            // destinations have been enumerated. Join those states too.
            if (table.possible()) for (auto ip:table.other_local)
                if (!visit(ip,1)) return false;
            return ok;
        }
        if (!conditional.empty()) {
            const auto &tables=window ? window->listing.byte_tables : code.byte_tables;
            if (!tables.contains(op.ip)) return false;
        }
        if (const auto *next=targets(op.ip)) {
            for (auto to:*next) if (!visit(to,1)) return false;
        } else if (!conditional.empty()) return false;
        return true;
    }

    // A threaded dispatcher may repeat the same hundreds of edges at
    // every program point. Factor the meet over identical destination
    // sets. Keep the real number of incoming edges at each destination.
    void group_edges() {
        if (jumps().size()+conditional.size()<2) return;
        using Key=const std::vector<U32> *;
        auto less=[](Key a,Key b){return *a<*b;};
        std::map<Key,unsigned,decltype(less)> ids(less);
        std::size_t total=0;
        for (auto &node:ops) {
            if (node.flow.flow!=Flow::IndirectJump || switches().contains(node.flow.ip)) continue;
            const auto *found=targets(node.flow.ip);
            if (!found || found->size()<8) continue;
            total+=found->size();
            if (total>1024*1024 || ids.size()>=64) break;
            const auto [it,added]=ids.try_emplace(found,static_cast<unsigned>(common.size()+1));
            if (added) common.emplace_back();
            node.group=it->second;
            ++common[node.group-1].count;
        }
    }

    void checked_allocations() {
        // A direct call to a verified probing routine, followed by
        // SUB RSP,RAX, is not an ordinary clobber. Reject side entries
        // into either half and preserve alignment only if the length
        // itself is known aligned on every path.
        for (unsigned i=1;i+1<ops.size();++i) {
            auto &here=ops[i],&after=ops[i+1];
            const auto &before=ops[i-1].flow;
            const auto &call=here.flow;
            if (call.flow!=Flow::Call || call.length!=5 || call.no_return || call.ip<frame.body ||
                !call.target || call.target==UINT32_MAX || (call.target>=entry && call.target<frame.end) ||
                here.incoming || after.incoming || before.ip+before.length!=call.ip ||
                after.flow.ip!=call.ip+5 || after.flow.flow!=Flow::Next || before.flow!=Flow::Next) continue;
            FunctionOp raw;
            const auto read=[&](const FlowInstruction &op) {
                return intel_decoder().read(image.at(op.ip,true),raw.ins,raw.ops) &&
                       raw.ins.length==op.length && raw.ins.operand_count_visible==2 &&
                       !(raw.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT));
            };
            const auto &a=raw.ops[0],&b=raw.ops[1];
            if (!read(after.flow) || raw.ins.mnemonic!=ZYDIS_MNEMONIC_SUB ||
                a.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.reg.value!=ZYDIS_REGISTER_RSP ||
                b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value!=ZYDIS_REGISTER_RAX ||
                !read(before) || a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (a.reg.value!=ZYDIS_REGISTER_RAX && a.reg.value!=ZYDIS_REGISTER_EAX) ||
                b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || (b.imm.value.u&15) ||
                (raw.ins.mnemonic!=ZYDIS_MNEMONIC_AND && raw.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) ||
                !verified_stack_descent(image,call.target)) continue;
            here.preserves=true;
            after.descent=true;
        }
    }

    bool graph() {
        if (!frame_at_entry()) return false;
        if (!peer.empty()) {
            ops.reserve(peer.size());
            for (const auto &op:peer) ops.push_back({op,nullptr});
        } else if (window) {
            const auto &list=window->listing;
            if (list.incoming.size()!=list.labels.size()) return false;
            if (!project_roots && !list.call_entries.empty()) return false;
            std::vector<U32> roots=list.call_entries;
            std::sort(roots.begin(),roots.end());
            auto root=roots.begin();
            ops.reserve(list.ops.size());
            auto label=list.labels.begin();
            for (auto &op:list.ops) {
                while (label!=list.labels.end() && *label<op.ip) ++label;
                const auto count=label!=list.labels.end() && *label==op.ip ? list.incoming[label-list.labels.begin()] : 0;
                // Never mix a page's rewritten operands or names into
                // an index shared with other windows.
                while (root!=roots.end() && *root<op.ip) ++root;
                const auto provisional=root!=roots.end() && *root==op.ip;
                ops.push_back({op,nullptr,0,provisional ? 0u : count});
            }
        } else {
            ops.reserve(code.ops.size());
            for (const auto &[ip,op]:code.ops) {
                // Only discard discovery's extra labels for already
                // accounted jumps. Actual direct interior calls are
                // rejected below, including calls to the same address.
                const bool provisional=project_roots && op.indirect_entry;
                if ((op.non_branch_entry && ip!=entry && !provisional) || op.remote_label) return false;
                auto flow=op.as_flow(ip,image.pe.subsystem);
                flow.interrupt=op.ins.meta.category==ZYDIS_CATEGORY_INTERRUPT && !op.no_return;
                ops.push_back({flow,&op,0,provisional ? 0u : op.incoming});
            }
        }
        group_edges();
        U32 end=entry;
        unsigned room=32768,block_count=1;
        for (auto &node:ops) {
            auto &op=node.flow;
            if (op.ip<end || op.ip>=frame.end || !op.length || op.length>frame.end-op.ip) return false;
            end=op.ip+op.length;
            if (op.ip<frame.body && (end>frame.body || op.interrupt ||
                (op.flow!=Flow::Next && op.ip!=frame.probe_call))) return false;
            if (op.interrupt) {
                const auto bytes=image.at(op.ip,true);
                if (op.length!=1 || bytes.empty() || bytes[0]!=0xcc) return false;
                if (end!=frame.end) {
                    // A resumed breakpoint may change registers. Feed
                    // unknown state into its successor, even if that
                    // instruction is also reachable by another edge.
                    // The ordinary decoder may leave out padding
                    // after a stop. Rejoin only across literal NOPs.
                    const auto next=std::next(&node);
                    if (next==ops.data()+ops.size() || next->flow.ip<end ||
                        next->flow.ip-end>15) return false;
                    node.resume=next->flow.ip;
                    while (end<node.resume) {
                        Ins pad;
                        if (!intel_decoder().read(image.at(end,true),pad,nullptr) || !pad.length ||
                            pad.mnemonic!=ZYDIS_MNEMONIC_NOP || pad.length>node.resume-end) return false;
                        end+=pad.length;
                    }
                    op.flow=Flow::Next;
                    op.no_return=false;
                }
            }
            unsigned scale=1;
            if (node.group) {
                auto &group=common[node.group-1];
                if (group.indexed) {
                    node.begin=group.begin;
                    node.end=group.end;
                    continue;
                }
                scale=group.count;
                group.indexed=true;
            }
            node.begin=static_cast<std::uint16_t>(successors.size());
            if (!edges(op,[&](U32 to,unsigned n) {
                if (!room || to<frame.body || !n || n>UINT32_MAX/scale) return false;
                n*=scale;
                --room;
                const auto i=find(to);
                if (i==UINT32_MAX || n>UINT32_MAX-ops[i].incoming) return false;
                if (!ops[i].incoming) ++block_count;
                ops[i].incoming+=n;
                successors.push_back(i);
                return true;
            })) return false;
            node.end=static_cast<std::uint16_t>(successors.size());
            if (node.group) {
                auto &group=common[node.group-1];
                group.begin=node.begin;
                group.end=node.end;
            }
            if (op.flow==Flow::Call && (op.target==end || (op.target>entry && op.target<frame.end)))
                return false;
        }
        for (const auto &node:ops)
            if (node.flow.ip!=entry && node.expected>node.incoming) return false;
        checked_allocations();
        // Only explicit destinations and the entry start blocks.
        // Keep sparse graphs sparse, even for very long functions.
        blocks.reserve(std::min(block_count,8192u));
        return find(frame.body)!=UINT32_MAX;
    }

    bool propagate(unsigned i,const State &state,unsigned &work) {
        if (i>=ops.size() || !work) return false;
        --work;
        bool addresses_only=false;
        auto &index=ops[i].block;
        if (index==UINT16_MAX) {
            if (blocks.size()>=8192) return false;
            index=static_cast<std::uint16_t>(blocks.size());
            blocks.push_back({state});
        } else {
            auto &before=blocks[index].before;
            auto merged=before;
            merged.merge(state);
            if (merged.frame_sources!=before.frame_sources || merged.frame_spills!=before.frame_spills) {
                before.frame_sources=merged.frame_sources;
                before.frame_spills=merged.frame_spills;
                addresses_only=merged==before;
            }
            else if (merged==before) return true;
            before=merged;
        }
        auto &block=blocks[index];
        if (!block.pending) {
            // Visit forward arms before their join. Only an actual
            // back edge normally needs to re-run a completed block.
            pending.push_back(i);
            std::push_heap(pending.begin(),pending.end(),std::greater<>{});
            block.pending=true;
            block.addresses_only=addresses_only;
        } else block.addresses_only&=addresses_only;
        return true;
    }

    bool run(Submissions &out,RegisterSites *sites=nullptr,ImportedSites *imports=nullptr,
             FollowingSites *following=nullptr) {
        if (!graph()) return false;
        locals.space=frame.outgoing();
        // Charge passes caused solely by the extra address masks
        // independently. Every other visit still has the original
        // budget, including when a new alias invalidates an input.
        unsigned ordinary=static_cast<unsigned>(ops.size())*8+256;
        unsigned addresses=ordinary;
        CallProof proof(static_cast<unsigned>(ops.size()));
        if (!propagate(0,State{},ordinary)) return false;
        while (!pending.empty()) {
            std::pop_heap(pending.begin(),pending.end(),std::greater<>{});
            unsigned i=pending.back();
            pending.pop_back();
            auto &block=blocks[ops[i].block];
            block.pending=false;
            auto &work=block.addresses_only ? addresses : ordinary;
            State state=block.before;
            State::Pushed top;
            for (;;) {
                if (!work) return false;
                --work;
                const auto &point=ops[i];
                const auto &op=point.flow;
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
                        out.insert_or_assign(op.ip,state);
                    } else out.erase(op.ip);
                }
                if (imports && point.op && op.flow==Flow::Call && !point.op->direct &&
                    op.ip>=frame.body && !point.preserves)
                    import_site(image,op.ip,*point.op,state,*imports);
                if (op.interrupt) {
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
                    if (point.op) state.step(image,op.ip,*point.op,top,locals,proof);
                    else {
                        FunctionOp decoded;
                        if (!intel_decoder().read(image.at(op.ip,true),decoded.ins,decoded.ops) ||
                            decoded.ins.length!=op.length) return false;
                        state.step(image,op.ip,decoded,top,locals,proof);
                    }
                }
                if (following && op.flow==Flow::Call)
                    state.previous=!point.preserves && !op.interrupt && op.ip>=frame.body &&
                        op.length==5 && op.target!=UINT32_MAX ? op.ip : 0;
                const auto next=point.resume ? point.resume : op.ip+op.length;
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
                if (point.group) {
                    auto &group=common[point.group-1];
                    if (group.visited) {
                        auto merged=group.before;
                        merged.merge(state);
                        if (merged==group.before) break;
                        state=merged;
                    }
                    group.visited=true;
                    group.before=state;
                }
                for (unsigned j=point.begin;j<point.end;++j)
                    if (!propagate(successors[j],state,work)) return false;
                if (op.stops() || (padded && next==frame.end)) break;
                ++i;
                if (i==ops.size() || ops[i].flow.ip!=next) return false;
                if (ops[i].incoming) {
                    if (!propagate(i,state,work)) return false;
                    break;
                }
            }
        }
        return true;
    }
};

// There is one placement per ordinal on Win64. Never concatenate
// register banks or let a store decide the floating-point convention.
WinStackUse proposal(const CallInputs &in,bool self=false) {
    if (in.encoded || in.alternatives || in.bounded_body || in.caller_trial || in.empty_trial ||
        in.count>4 || (!self && in.trial.recursive)) return {};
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

unsigned width(Byte bytes) {
    if (!bytes || (bytes&(bytes+1u))) return 0;
    const auto length=std::bit_width(unsigned(bytes));
    return std::has_single_bit(unsigned(length)) ? 8u*length : 0;
}

bool corroborate(WinStackUse &use,const WinEntryReads &audit) {
    if (audit.conflict || (use.recheck && !audit.normal) ||
        (use.discover && (!audit.normal || !audit.complete))) return false;
    if (!audit.scalar_result && (audit.returned_storage || (use.check_return && !audit.complete)))
        use.physical=true;
    for (unsigned i=0;i<4;++i) {
        const auto bit=static_cast<Byte>(1u<<i);
        if (audit.gpr[i] && audit.xmm[i]) return false;
        if (!use.bits[i]) {
            if (audit.gpr[i]) {
                use.bits[i]=static_cast<Byte>(width(audit.gpr[i]));
                if (!use.bits[i]) return false;
            } else if (audit.xmm[i]) {
                if (audit.xmm[i]!=1 && audit.xmm[i]!=3) {
                    // A whole-register copy into a forwarding call
                    // gives no scalar width. Require a typed producer
                    // and an independent caller at the same ordinal.
                    if (audit.xmm[i]!=15 || audit.consumed[i]) return false;
                    use.vectors|=bit;
                    use.untyped|=bit;
                    continue;
                }
                use.bits[i]=audit.xmm[i]==1 ? 32 : 64;
                use.vectors|=bit;
                if (!(audit.typed&bit)) use.untyped|=bit;
            }
        } else if (use.vectors&bit) {
            if (audit.gpr[i] || (audit.consumed[i]&~(use.bits[i]==64 ? 3u : 1u))) return false;
        } else if (audit.xmm[i]) return false;
    }
    for (unsigned i=0;i<slots;++i) {
        const auto observed=width(audit.bytes[i]);
        if (!observed && audit.bytes[i]) return false;
        if (use.declared) {
            if (observed>use.stack[i] || ((audit.floating&~use.floating)&(1u<<i))) return false;
            if (observed) use.gaps&=static_cast<std::uint16_t>(~(1u<<i));
            else if (use.recheck && use.stack[i] && !(use.gaps&(1u<<i))) return false;
            continue;
        }
        if (use.recheck && use.stack[i]>observed) return false;
        if (observed>use.stack[i]) {
            if (use.stack[i] || !use.open) return false;
            use.stack[i]=static_cast<Byte>(observed);
            if (audit.floating&(1u<<i)) use.floating|=1u<<i;
            use.count=std::max(use.count,static_cast<Byte>(i+1));
        }
    }
    if (audit.complete && audit.normal) use.open=false;
    return true;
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

// A byte seen in a transport is not by itself the witness for a
// missing position. Require a live path to a real consumer, including
// through saves and reloads. Copies can be wider than that use.
bool observed_bank(const WinStackUse &use,const WinEntryReads &audit,unsigned must_use) {
    if (!audit.complete || !audit.normal || audit.conflict ||
        audit.returned_storage || use.physical || !use.count || use.untyped || use.gaps) return false;
    for (unsigned i=0;i<4;++i) {
        const auto bit=1u<<i;
        if (!use.bits[i]) return false;
        if (use.vectors&bit) {
            if (audit.gpr[i] || !(audit.typed&bit) || audit.xmm[i]!=(use.bits[i]==64 ? 3u : 1u))
                return false;
        } else {
            if (audit.xmm[i]) return false;
            const auto raw=width(audit.gpr[i]),actual=width(audit.demanded[i]);
            if (must_use&bit) {
                if (!actual || actual>use.bits[i] || actual<std::min<unsigned>(use.bits[i],32)) return false;
            } else if (raw!=use.bits[i] && (!actual || actual!=use.bits[i])) return false;
        }
    }
    for (unsigned i=0;i<slots;++i) {
        const auto bits=width(audit.bytes[i]);
        if (i>=use.count) {
            if (audit.bytes[i]) return false;
        } else if (!use.stack[i] || !bits ||
            (bits!=use.stack[i] && (bits>=32 || use.stack[i]!=32 || (use.floating&(1u<<i))))) return false;
    }
    return true;
}

struct Binding {
    WinStackUse use;
    unsigned missing=0,holes=0,fresh=0;
    bool peer=false,restores_next=false,open_tail=false,stale_bank=false;
    bool checked_reload=false,open_reload=false,addressed=false,shifted=false;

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
                width(audit.bytes[i])!=bits) continue;
            const auto needed=width(audit.needed[i]);
            if (needed && needed<=cell.bits) bits=cell.bits;
        }
    }

    bool match(const State &s,const CallInputs &in,unsigned carried=0) {
        const auto &trial=in.trial;
        const auto group=(15u&~use.vectors)|(unsigned(use.vectors)<<4);
        const bool complete_group=s.common==group && s.recent==group && !s.duplicates &&
            !use.untyped && !use.physical && !use.gaps && !use.relayed && !use.setters &&
            std::ranges::all_of(use.bits,[](Byte width){return width!=0;});
        if (!use.count || use.count>slots || s.room<first+8*use.count || !s.closed || s.skew) return false;
        if (!restores_next && s.argument(use.count).possible && !separate_object(s,use,use.count)) return false;
        // An unresolved write discards every potentially affected slot.
        // A later complete submission on all paths proves those bytes
        // again, but does not settle the end of an open prototype. A
        // separate caller must establish the same extent in that case.
        open_tail=s.unplaced(use.count) && use.open && !use.declared;
        for (unsigned i=0;i<use.count;++i) {
            const auto &cell=s.argument(i);
            if (!cell.bits || cell.bits<use.stack[i]) return false;
            if (open_tail && (!cell.writer || cell.mixed || cell.used || !use.stack[i] ||
                              separate_object(s,use,i))) return false;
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
                    if (!complete_group) return false;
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

    bool independent(const State &s) const {
        return !s.unplaced(use.count) && prepared(s);
    }

    // A wrapper can leave a prefix of the original GPRs untouched.
    // Never substitute a possible incoming value for a definition
    // lost on a branch or at an intervening call. The entire stack
    // group must consist of distinct, unambiguous submissions.
    bool incoming_group(const State &s) {
        const auto n=unsigned(use.count);
        if (!n || n>slots || !s.closed || s.skew || s.room<first+8*n || s.reset ||
            s.frame_unknown || s.unplaced(n) || s.unbounded_store || s.duplicates ||
            use.vectors || use.floating || use.untyped || use.gaps || use.setters ||
            use.declared || use.discover || use.physical || use.relayed || use.check_return ||
            (s.argument(n).possible && !separate_object(s,use,n))) return false;
        const unsigned incoming=s.original()&~s.assigned;
        if (!incoming || incoming==15 || (incoming&(incoming+1))) return false;
        const auto group=15u^incoming;
        if ((s.assigned&15u)!=group || s.continuous!=group) return false;
        for (unsigned i=0;i<4;++i) {
            const auto &reg=s.regs[i];
            const auto width=use.bits[i];
            if ((width!=32 && width!=64) || reg.vector_live || reg.bits<width) return false;
            if (incoming&(1u<<i)) {
                if (reg.integer_live || reg.fresh || reg.written) return false;
            } else if (!reg.integer_live || reg.fresh<width || reg.written<32) return false;
        }
        for (unsigned i=0;i<n;++i) {
            const auto &cell=s.argument(i);
            if (!cell.writer || cell.used || cell.mixed || cell.aliased ||
                (cell.bits!=32 && cell.bits!=64) || cell.bits!=use.stack[i] ||
                separate_object(s,use,i)) return false;
        }
        fresh=group;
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
            const auto &slot=s.argument(i);
            auto &v=values[i];
            if (slot.literal>=use.stack[i]) {
                const auto written=slot.literal==slot.bits && !slot.mixed ? slot.bits : Byte{};
                v={Value::Number,truncate(slot.value,written ? written : use.stack[i]),written};
                any=true;
            } else if (!slot.mixed && use.stack[i]==64 && slot.pointer>=0) {
                v={Value::Address,static_cast<U64>(slot.pointer)};
                any=true;
            } else if (slot.source && !slot.mixed && (slot.source<=16 || use.stack[i]>=32)) {
                if (slot.source<=16) {
                    v={Value::Register,static_cast<U64>(ZYDIS_REGISTER_RAX+slot.source-1),slot.bits};
                    v.writer=slot.writer;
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
    std::map<U32,unsigned> by_address;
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
                cache.by_address[site.previous]|=1u<<n;
        }
    }
}

static void project_peer(const Image &image,std::span<const FlowInstruction> ops,bool registers,
                         std::shared_ptr<const StackCallCache> &cache,bool check_locals=false) {
    if (cache) return;
    auto saved=std::make_shared<StackCallCache>();
    cache=saved;
    if (ops.empty() || ops.size()>peer_instruction_limit ||
        std::ranges::any_of(ops,[](const auto &op) {
            return op.flow==Flow::IndirectJump || op.interrupt;
        })) return;
    const FunctionCode empty{std::pmr::get_default_resource()};
    Caller caller{image,empty,nullptr,ops.front().ip,ops};
    FollowingSites next;
    if (!caller.run(saved->submissions,registers ? &saved->sites : nullptr,nullptr,
                    check_locals ? &next : nullptr)) {
        saved->sites.clear();
        saved->submissions.clear();
    } else if (check_locals) later_objects(image,ops,*saved,next);
    saved->locals=caller.locals;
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

bool confirm_register_peer(const Image &image,std::span<const FlowInstruction> ops,U32 pc,
                           const WinCallTrial &trial,std::shared_ptr<const StackCallCache> &cache,
                           bool &passed_pointer) {
    if (!trial || !trial.projected || trial.stack[0]) return false;
    project_peer(image,ops,true,cache);
    const auto &sites=cache->sites;
    const auto it=sites.find(pc);
    if (it==sites.end()) return false;
    const auto &s=it->second;
    passed_pointer=pointer_peer(s,trial);
    // Ordinary evidence always requires the entire group. Keep
    // forwarded pointers out of both the count and the fresh mask.
    if (s.stack || s.unknown || s.duplicates) return false;
    unsigned group=0;
    for (unsigned i=0;i<4;++i) {
        const auto bits=trial.bits[i];
        if (!bits) break;
        const auto bit=1u<<i;
        if (trial.vectors&bit) {
            if ((bits!=32 && bits!=64) || !(s.typed[i]&(bits/32))) return false;
            group|=bit<<4;
        } else {
            if (s.fresh[i]<bits) return false;
            group|=bit;
        }
    }
    return s.whole_group(group);
}

bool confirm_stack_peer(const Image &image,std::span<const FlowInstruction> ops,U32 pc,
                        const WinCallTrial &trial,unsigned &seen,std::shared_ptr<const StackCallCache> &cache) {
    if (!trial.holes && !trial.projected) return false;
    project_peer(image,ops,false,cache,trial.consumed_bank);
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
        if (full && trial.consumed_bank && !trial.holes && trial.projected && trial.required==15) {
            const auto later=cache->by_address.find(pc);
            if (later!=cache->by_address.end() && (later->second&(1u<<n))) {
                bool group=true;
                for (unsigned i=0;i<n;++i) {
                    const auto &arg=s.argument(i);
                    group&=!arg.mixed && !arg.used && arg.bits==trial.stack[i];
                }
                for (unsigned i=0;i<4;++i)
                    group&=s.regs[i].fresh>=trial.bits[i] && !s.regs[i].vector_live;
                if (group) return false;
            }
        }
        if (full) seen|=1u<<n;
        return false;
    }
    if ((trial.holes&(1u<<(n-1))) && !cache->locals.available(s.room,n-1)) return false;
    if (trial.consumed_bank && !trial.holes && trial.projected && trial.required==15 &&
        !ops.empty() && !(image.has_entry() && image.pe.entry_rva==ops.front().ip) &&
        !image.vectorcall_entry(ops.front().ip) && !image.go_code(ops.front().ip) &&
        binding.incoming_group(s)) return true;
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

struct WinStackCalls::Index {
    LocalSlots locals;
    Submissions local;
    RegisterSites local_sites;
    ImportedSites imports;
    const RegisterSites *sites=&local_sites;
    const Submissions *submissions=&local;
    unsigned work=16384,extra_work=8192,stack_peers=12;
    unsigned buffer_work=4096,address_work=2048;
    unsigned register_work=24576,register_peers=16,forward_work=12288,path_work=6144;

    // Charge every site, including hits in the image's read / peer
    // caches. A short, frequently repeated callee must not be penalized
    // merely for sharing its caller with many unrelated call sites.
    void allocate_work() {
        const auto count=static_cast<unsigned>(std::min<std::size_t>(sites->size(),256));
        // Only sites with real outgoing slots can request a stack
        // audit. A single site needs one primary inspection and at
        // most two independent rechecks. Even a cached inspection can
        // spend the full entry limit. Account for that before walking
        // the caller so earlier sites cannot starve a later one.
        constexpr unsigned inspection=win64_read_limit+1;
        const auto stack=static_cast<unsigned>(std::min<std::size_t>(
            submissions->size(),(UINT_MAX-16384u)/(2*inspection)));
        // Reserve an entry walk and an independent peer comparison
        // for every projected register site, including repeated calls.
        // The caller graph already bounds the number of sites. Hits
        // still cost the full walk, irrespective of earlier queries.
        const auto calls=static_cast<unsigned>(std::min<std::size_t>(
            sites->size(),(UINT_MAX-24576u)/inspection));
        register_work+=inspection*calls;
        register_peers+=calls;
        forward_work+=inspection*calls;
        path_work+=32*count;
        work+=inspection*stack;
        extra_work+=2*inspection*stack;
        buffer_work+=32*stack;
        address_work+=64*stack;
        stack_peers+=stack;
    }
    std::optional<WinEntryReads> inputs(const Image &image,U32 target,bool extra,
                                        const FunctionCode *owner=nullptr) {
        auto &left=extra ? extra_work : work;
        if (!left || (extra && left<=win64_read_limit)) return {};
        --left;
        // Never cache a graph-assisted conclusion as an answer to a
        // different caller. A self edge is private to this index.
        return owner ? win64_stack_reads(image,target,left,owner) : cached_stack_reads(image,target,left);
    }

    Index(const Image &image,const FunctionCode &code,const CallWindow *window,U32 entry) {
        if (window && window->sources.stack_calls) {
            submissions=&window->sources.stack_calls->submissions;
            sites=&window->sources.stack_calls->sites;
            locals=window->sources.stack_calls->locals;
            allocate_work();
            return;
        }
        Caller caller{image,code,window,entry};
        if (!caller.run(local,&local_sites,!window && image.import_directory.present ? &imports : nullptr)) {
            imports.clear();
            local.clear();
            local_sites.clear();
        }
        locals=caller.locals;
        if (window) {
            auto cache=std::make_shared<StackCallCache>();
            cache->locals=locals;
            cache->sites=std::move(local_sites);
            sites=&cache->sites;
            cache->submissions=std::move(local);
            submissions=&cache->submissions;
            window->sources.stack_bytes=sizeof(StackCallCache)+
                sites->size()*(sizeof(RegisterSites::value_type)+4*sizeof(void *))+submissions->size()*
                (sizeof(Submissions::value_type)+4*sizeof(void *));
            window->sources.stack_calls=std::move(cache);
        }
        allocate_work();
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
        WinPathInputs inputs;
        for (unsigned i=0;i<4;++i) if ((s.literals&(1u<<i)) && s.fresh[i]==64) {
            inputs.mask|=1u<<i;
            inputs.values[i]=s.integer[i];
        }
        if (!inputs.mask || path_work<=384) return {};
        --path_work;
        const auto reads=win64_path_reads(image,target,path_work,inputs);
        const auto use=reads.complete ? win64_register_use(image,target,layout,reads) : WinRegisterUse{};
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
    Byte entry_save(const FunctionCode &code,U32 pc,const State &state) {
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
        const auto &stored=save->second.ops[0];
        if (stored.mem.base!=ZYDIS_REGISTER_RSP || stored.mem.disp.value!=first ||
            save->second.ins.address_width!=64) return 0;
        const auto reg=save->second.ops[1].reg.value;
        for (unsigned n=0;n<8 && register_work && at!=code.ops.begin();++n) {
            --register_work;
            const auto end=at->first;
            const auto &[ip,op]=*--at;
            if (ip<=cell.writer || ip+op.ins.length!=end || op.incoming || op.non_branch_entry ||
                op.remote_label || op.indirect_entry) return 0;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            const auto &a=op.ops[0],&b=op.ops[1];
            const auto m=op.ins.mnemonic;
            if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_XOR) ||
                op.ins.operand_count_visible!=2 || a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                gpr_number(a.reg.value)<0 || gpr_number(a.reg.value)==4) return 0;
            if (gpr_number(a.reg.value)==gpr_number(reg)) {
                if (m==ZYDIS_MNEMONIC_MOV && a.reg.value==reg && op.ins.address_width==64 &&
                    b.type==ZYDIS_OPERAND_TYPE_MEMORY && b.mem.base==ZYDIS_REGISTER_RSP &&
                    b.mem.index==ZYDIS_REGISTER_NONE && b.mem.disp.value==first &&
                    !(op.ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)))
                    return cell.entry;
                return 0;
            }
            if (b.type!=ZYDIS_OPERAND_TYPE_REGISTER && b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
        }
        return 0;
    }

    std::optional<WinRegisterUse> select(const Image &image,U32 target,U32 entry,
                                         const CallInputs &layout,const WinRegisterSetup &s,Save save,bool integer_use) {
        // A register-only audit must never displace a later stack
        // proof. Only raw, caller-independent bytes enter the cache.
        if (register_work<=win64_read_limit) return {};
        --register_work;
        auto reads=cached_stack_reads(image,target,register_work);
        if (layout.empty_trial && layout.resolved && layout.fresh_result && layout.closed_stack &&
            !layout.count && !layout.unresolved && !reads.complete && !reads.normal && !reads.conflict)
            reads=win64_unframed_return(image,target,register_work);
        win64_forwarded_reads(image,reads,forward_work);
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
        auto use=win64_register_use(image,target,layout,reads);
        if (use.valid && use.peers && use.count && use.count<=4 && !use.terminal &&
            !use.require_group && !use.vectors && !use.relayed && use.corroborated &&
            !use.partial && reads.normal && !reads.escaped && !reads.indexed && !reads.self_call &&
            !reads.returned_storage && reads.links && !s.duplicates && !s.stack && !s.xmm) {
            const unsigned all=(1u<<use.count)-1;
            const auto others=static_cast<Byte>(reads.through&~all);
            if (others && !(others&reads.untraced) && use.demanded==all &&
                win64_unused_bank(image,entry,reads,others,forward_work)) {
                reads.through&=static_cast<Byte>(~others);
                use=win64_register_use(image,target,layout,reads);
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
            win64_empty_chain(image,entry,reads,integer_use,forward_work)) {
            if (deferred) {
                reads.through=0;
                use=win64_register_use(image,target,layout,reads);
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
        trial.projected=true;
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
            const auto bits=width(r.gpr[i]|r.demanded[i]);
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
            const auto bits=width(r.bytes[i]);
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
    std::optional<bool> recursion;
    bool all_self_calls(const FunctionCode &code,const CallWindow *window,U32 entry,
                        const CallInputs &in,const WinStackUse &use,const WinEntryReads &audit) {
        if (recursion) return *recursion;
        recursion=false;
        const auto indirect=use.relayed|in.trial.required|in.required;
        if (!audit.independent_return || use.open || use.setters || !observed_bank(use,audit,indirect))
            return false;
        unsigned count=0;
        const auto supports=[&](U32 ip) {
            const auto it=submissions->find(ip);
            if (it==submissions->end() || ++count>128) return false;
            Binding proof{use};
            return proof.match(it->second,in,use.vectors) && !proof.missing && !proof.holes;
        };
        if (window) {
            if (!window->listing.partial.empty()) return false;
            for (const auto &op:window->listing.ops)
                if (op.flow==Flow::Call && op.target==entry && !supports(op.ip)) return false;
        } else {
            if (!code.partial.empty()) return false;
            for (const auto &[ip,op]:code.ops)
                if (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.direct==entry && !supports(ip)) return false;
        }
        recursion=count!=0;
        return *recursion;
    }

    bool accepts(const Image &image,U32 target,U32 entry,const WinCallTrial &trial,unsigned count,
                 bool exact,bool &longer) {
        const auto accept=[&](const CallPeers &p) {
            const auto expected=1u<<(count-1);
            if (exact && p.stack_seen!=expected) return false;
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

    // A stopped entry walk cannot close a prototype. It can still
    // supply positive consumers for a *particular* integer call.
    // Require exact consumers of every GPR and every stack byte, a
    // separate owner with the same complete stack group and no
    // observed conflicting extent. This cannot fill an unused hole.
    bool consumed_submission(const Image &image,U32 target,U32 entry,const State &s,
                             const CallInputs &layout,Binding &binding) {
        const auto &trial=layout.trial;
        const auto &use=binding.use;
        if (!trial || !trial.peers || !trial.stack[0] || trial.required!=15 || trial.site_only ||
            trial.recursive || trial.relayed || trial.holes || trial.forwardable || trial.typed_setup ||
            !use.open || use.recheck || layout.encoded || layout.required || layout.entry_reads ||
            (image.has_entry() && image.pe.entry_rva==entry) || image.go_code(entry) ||
            image.vectorcall_entry(entry) || !binding.incoming_group(s) ||
            !(trial.required&~binding.fresh)) return false;
        const auto piece=image.runtime_piece(target);
        if (!piece || piece->handler_flags) return false;
        const auto r=inputs(image,target,true);
        if (!r || !r->normal || !r->independent_return || !r->scalar_result || r->returned_storage ||
            r->conflict || r->indexed || r->escaped || r->self_call || r->untraced || r->modified ||
            r->floating || r->typed || r->scalar_slots) return false;
        for (unsigned i=0;i<4;++i) {
            if (r->xmm[i] || r->consumed[i] || width(r->demanded[i])!=use.bits[i] ||
                (r->gpr[i] && width(r->gpr[i])!=use.bits[i])) return false;
        }
        for (unsigned i=0;i<slots;++i) {
            if (r->bytes[i]!=r->needed[i] || (i>=use.count && r->bytes[i]) ||
                width(r->bytes[i])!=use.stack[i]) return false;
        }
        auto proof=binding.evidence(layout,s);
        proof.projected=proof.consumed_bank=true;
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
                                   Known &call,bool setup,bool consumes_result) {
    if (layout.stack[0] || layout.trial.stack[0] || layout.stack_use.count || layout.alternatives ||
        layout.stack_use.physical || layout.trial.recursive || layout.bounded_body ||
        (code.windowed && !window)) return false;
    const auto op=code.ops.find(pc);
    if (op==code.ops.end() || !op->second.direct || op->second.non_branch_entry) return false;
    const auto target=*op->second.direct;
    if (!target || entry==target) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    const auto it=index->sites->find(pc);
    if (it==index->sites->end()) return false;
    auto s=it->second;
    s.consumes_result=consumes_result;
    bool integer_use=false;
    if (const auto next=std::next(op);next!=code.ops.end() && !op->second.no_return &&
        !next->second.non_branch_entry && !next->second.remote_label && !next->second.incoming &&
        next->first==pc+op->second.ins.length) {
        const auto &consume=next->second;
        if (!layout.count && !setup) {
            auto at=next;
            while (at!=code.ops.end() && index->forward_work) {
                --index->forward_work;
                const auto &[where,row]=*at;
                if (row.incoming || row.remote_label || row.non_branch_entry || row.indirect_entry) break;
                integer_use=win64_integer_use(row.ins,row.ops);
                if (integer_use) break;
                // Earlier outgoing stores may precede the store of
                // EAX itself. They cannot supply a definition, change
                // RSP, consume XMM0 or carry an edge to this use.
                const auto &a=row.ops[0],&b=row.ops[1];
                if (row.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || row.ins.operand_count_visible!=2 ||
                    !frame_slot(a,row.ins.address_width) || a.mem.base!=ZYDIS_REGISTER_RSP ||
                    a.mem.disp.value<0 || (row.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                    (b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                     (b.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(b.reg.value)<=0))) break;
                if (++at==code.ops.end() || where+row.ins.length!=at->first) break;
            }
        }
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
        const auto saved=index->submissions->find(pc);
        if (saved==index->submissions->end()) return false;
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
            else if (!(proof.restored=index->entry_save(code,pc,state))) return false;
        }
        s.stack=false;
    }
    const auto use=index->select(image,target,entry,layout,s,proof,integer_use);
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
    if (!use || !use.count || use.count>slots || (code.windowed && !window)) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    const auto it=index->submissions->find(pc);
    if (it==index->submissions->end()) return false;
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
    Binding binding{proposal(layout,self)};
    auto &use=binding.use;
    if (!target || !use || image.vectorcall_entry(target)) return false;
    if (!index) index=std::make_unique<Index>(image,code,window,entry);
    const auto at=index->submissions->find(pc);
    if (at==index->submissions->end()) return false;
    const auto &s=at->second;
    std::optional<WinEntryReads> audit;
    if (self || use.recheck || use.check_return || use.discover || binding.needs_lanes(s) ||
        (use.open && (s.unplaced(use.count) || s.argument(use.count).possible))) {
        const auto *owner=self && !window && (!code.switches.empty() || !code.jumps.empty()) ? &code : nullptr;
        audit=index->inputs(image,target,false,owner);
        if (audit && !self && use.recheck && !use.declared && !use.physical && !use.untyped &&
            !use.gaps && !use.floating && !use.vectors && !s.duplicates &&
            s.continuous==15 && (s.assigned==15 || (s.common==15 && s.recent==15)) &&
            std::ranges::all_of(s.regs,[](const auto &r){return r.integer_live && !r.vector_live;}) &&
            win64_addressed_reads(image,*audit,use.stack,index->address_work))
            binding.addressed=binding.peer=true;
        if (!audit || !corroborate(use,*audit)) return false;
        if (self && !index->all_self_calls(code,window,entry,layout,use,*audit)) return false;
        binding.restrict_lanes(s,*audit);
    }
    if (!self) binding.continuation(image,code,pc,s,index->locals);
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
    if (!binding.match(s,layout,carried)) {
        if (self || window || code.windowed || code.overlap || code.fragment || code.inferred ||
            !code.bound || !code.partial.empty() || code.resume_rva || it->second.no_return ||
            it->second.incoming) return false;
        Binding forwarded{proposal(layout)};
        if (!index->consumed_submission(image,target,entry,s,layout,forwarded)) return false;
        forwarded.apply(s,layout,call);
        return true;
    }
    if (binding.stale_bank || binding.checked_reload || binding.shifted) {
        const auto extra=index->inputs(image,target,true);
        if (!extra || !observed_bank(use,*extra,15)) return false;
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
        if (binding.addressed && (!binding.prepared(s) || s.frame_unknown || s.unbounded_store ||
                                  use.physical || binding.holes)) return false;
        const bool exact=binding.holes || binding.open_tail || binding.open_reload || binding.addressed;
        bool longer=false;
        if (!index->accepts(image,target,entry,proof,use.count,exact,longer)) {
            if (longer || exact || use.physical || use.untyped || use.gaps || use.setters) return false;
            // A complete independent entry walk may account for an
            // operand a shorter trial could not follow. Never ignore
            // a longer preparation observed at another call.
            auto extra=index->inputs(image,target,true);
            const auto required=proof.required|binding.missing|use.relayed;
            if (!extra) return false;
            if (!observed_bank(use,*extra,required)) {
                win64_integer_consumers(image,*extra,required&~use.vectors,index->forward_work);
                if (!observed_bank(use,*extra,required)) return false;
            }
        }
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
