#include "native_switch.hpp"
#include "native_micro_ir.hpp"
#include "native_abi.hpp"
#include "cfg/transfer_coverage.hpp"
#include "native_conditions.hpp"
#include "native_call_inputs.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_known_write.hpp"
#include "native_noreturn.hpp"
#include "native_runtime_contract.hpp"
#include "native_unwind.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <limits>
#include <type_traits>
#include <mutex>

namespace dfa::native {
namespace {
constexpr auto unknown_rva=UINT32_MAX;
struct Value {
    std::uint64_t maximum=UINT64_MAX;
    std::uint32_t rva=unknown_rva;
    // CMP ecx,N constrains only ECX. Keep that bound separate until an
    // instruction such as SHR ecx,k or MOV eax,ecx clears the high half.
    std::uint32_t low_maximum=UINT32_MAX;
    std::uint64_t upper(unsigned width) const {
        return width<=32 ? low_maximum : maximum;
    }
    void constrain(std::uint64_t limit,unsigned width) {
        if (width==64 || maximum<=UINT32_MAX) maximum=std::min(maximum,limit);
        if (limit<low_maximum) low_maximum=static_cast<std::uint32_t>(limit);
    }
    bool operator==(const Value &) const = default;
};
struct Compare {
    int reg=-1;
    std::uint16_t width=0;
    // For BT, bit names the index and limit holds the tested mask.
    // Keep reg invalid so scalar compare consumers see no equality.
    std::int16_t bit=-1;
    std::uint64_t limit=0;
    Compare()=default;
    Compare(int id,unsigned bits,std::uint64_t rhs) : reg(id),width(static_cast<std::uint16_t>(bits)),limit(rhs) {}
    bool operator==(const Compare &) const = default;
};
// Each arm can expose new facts at a shared target. Keep byte-sized
// maxima for one revisit per destination. This delays widening without
// assuming an upper bound.
bool widen(unsigned back_edges,std::uint64_t value,unsigned rows) {
    if (rows<=32 && value<=UINT8_MAX && back_edges<rows) return false;
    return back_edges>=6 || (back_edges>=4 && value>UINT8_MAX);
}
// Widen towards a previously seen comparison before abandoning a
// growing counter. A hint is never an assumption. Every incoming
// value must fit and the entire body is reprocessed after widening.
using WidenLimits=std::array<std::uint32_t,16>;
// A loop can check BP once, then use MOVZX on each trip. The local
// comparison flags expire on the next arithmetic operation, but the
// bound on BP survives until BP is changed. It says nothing about EBP.
struct Parts {
    std::uint16_t word=UINT16_MAX;
    std::uint8_t byte=UINT8_MAX;
    // BT on a bounded index supplies a low-byte floor for its next use.
    std::uint8_t minimum=0;
    void constrain(unsigned width,std::uint64_t high) {
        if (width==16 && high<word) word=static_cast<std::uint16_t>(high);
        if (high<byte) byte=static_cast<std::uint8_t>(high);
    }
    bool operator==(const Parts &) const = default;
    bool merge(Parts added,std::uint32_t previous,std::uint32_t incoming,unsigned edges,unsigned rows) {
        if (*this==Parts{} && added==Parts{}) return false;
        // Join a checked word on one edge with a bounded dword on
        // another (e.g. a case resets the state with XOR ebx,ebx).
        auto joined=*this;
        joined.constrain(16,previous);
        added.constrain(16,incoming);
        if (added.word>joined.word) joined.word=widen(edges,added.word,rows) ? UINT16_MAX : added.word;
        if (added.byte>joined.byte) joined.byte=widen(edges,added.byte,rows) ? UINT8_MAX : added.byte;
        if (*this==joined) return false;
        *this=joined;
        return true;
    }
};
struct SelectorRegisters {
    std::array<Value,16> regs{};
    std::array<Parts,16> parts{};
    // -Oz materializes small constants with PUSH imm / POP reg.
    // A single unchanged top word suffices across intervening tests.
    std::optional<std::int32_t> pushed;
    Compare compare;
    unsigned restoring=0;
    // For these registers a nonnegative low dword implies zero high
    // bits. A 32-bit compare alone never establishes that relation.
    unsigned extended32=0;
    std::uint64_t upper(unsigned i,unsigned width) const {
        const auto high=regs[i].upper(width);
        if (width==16) return std::min<std::uint64_t>(high,parts[i].word);
        if (width==8) return std::min<std::uint64_t>(high,parts[i].byte);
        return high;
    }
    void narrow(unsigned i,std::uint64_t limit) {
        auto &reg=regs[i];
        reg.constrain(limit,32);
        if ((extended32&(1u<<i)) && reg.low_maximum<=INT32_MAX)
            reg.constrain(reg.low_maximum,64);
    }
};
int number(ZydisRegister r) {
    return gpr_number(r);
}
int number(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER ? number(v.reg.value) : -1;
}
bool high_byte(ZydisRegister r) { return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH; }
std::uint64_t mask(unsigned width) { return width==64 ? UINT64_MAX : (UINT64_C(1)<<width)-1; }

// A single walk carries register facts and exact spill witnesses. Keep
// unsigned lower bounds for the low dwords and a small set of exact stack
// locations. Coordinates are relative to RSP on entry, never to the last
// store. A missing definition on just one incoming edge kills the spill.
struct Spill {
    std::int32_t at=0; // Only negative offsets within the current frame.
    std::uint8_t width=0;
    bool saved_index=false;
    std::uint16_t copies=0;
    std::uint32_t minimum=0,maximum=UINT32_MAX,rva=unknown_rva;
};

// This state is stored once per point and register. Retain up to four
// alternatives here and use the wider set for a single demanded query.
using Values=fixed_width::SmallConstSet<std::uint32_t,4>;

// A materialized unsigned comparison can survive the flags being
// overwritten. Track only the low byte produced by SETcc. The flag
// outcomes for that byte and the original comparison are independent.
struct SavedCondition {
    Compare source;
    int byte=-1;
    unsigned char on_one=0,on_zero=0,one_flags=0,zero_flags=0;
    bool operator==(const SavedCondition &) const = default;

    void update(const SelectorRegisters &s,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                bool writes_flags) {
        const auto m=ins.mnemonic;
        const auto cat=ins.meta.category;
        if (byte<0 && cat!=ZYDIS_CATEGORY_SETCC) return;
        const auto low=[](const auto &op) {
            const auto reg=number(op);
            return reg>=0 && !high_byte(op.reg.value) ? reg : -1;
        };
        const auto dst=ins.operand_count_visible ? low(ops[0]) : -1;
        if (cat==ZYDIS_CATEGORY_SETCC && dst>=0 && s.compare.reg>=0 &&
            s.compare.reg!=dst && s.compare.width>=32) {
            // Bit (CF*2 + ZF) encodes a possible CMP outcome.
            const auto yes=static_cast<unsigned char>(
                xref::conditions::carry_zero_set(xref::conditions::flag_code(m))&7);
            if (yes) {
                *this={s.compare,dst,yes,static_cast<unsigned char>(7^yes)};
                return;
            }
        }
        if (byte<0) return;
        if (cat==ZYDIS_CATEGORY_CALL) { *this={}; return; }
        bool overwritten=false;
        for (unsigned i=0;i<ins.operand_count;++i) {
            if (!(ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto reg=number(ops[i]);
            if (reg==source.reg) { *this={}; return; }
            overwritten|=reg==byte;
        }
        if (writes_flags) one_flags=zero_flags=0;
        if (ins.operand_count_visible==2 && dst>=0) {
            const auto src=low(ops[1]);
            const auto width=ops[0].size;
            if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                 m==ZYDIS_MNEMONIC_MOVSX) && src==byte) {
                byte=dst;
                return;
            }
            if (m==ZYDIS_MNEMONIC_AND && width==8 && (dst==byte || src==byte)) {
                // (predicate & mask) == 1 implies predicate, but a
                // zero can also come from the other operand.
                if (src!=byte || dst!=byte) on_zero=7;
                byte=dst;
                one_flags=1;
                zero_flags=2;
                return;
            }
            // MOVZX need only prove that bytes above the saved bit's
            // byte are zero. SETcc already limits the byte to {0,1}.
            if (dst==byte && (width==8 || s.regs[byte].upper(width)<=UINT8_MAX)) {
                const bool imm=ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
                if ((m==ZYDIS_MNEMONIC_TEST && (src==byte || (imm && (ops[1].imm.value.u&1)))) ||
                    (m==ZYDIS_MNEMONIC_CMP && imm && ops[1].imm.value.u==0)) {
                    one_flags=1;
                    zero_flags=2;
                } else if (m==ZYDIS_MNEMONIC_CMP && imm && ops[1].imm.value.u==1) {
                    one_flags=2;
                    zero_flags=4;
                }
            }
        }
        if (overwritten) *this={};
    }
};

// A taken range check can branch to a separate block that reloads
// the same field. Hold one memory operand only until that read. No
// store, call, address change or second branch may intervene.
struct MemoryGuard {
    std::int32_t displacement=0;
    std::uint16_t maximum=0;
    std::uint8_t width=0;
    bool checked=false;
    ZydisRegister base=ZYDIS_REGISTER_NONE,segment=ZYDIS_REGISTER_NONE;
    bool operator==(const MemoryGuard &) const = default;

    static bool field(const ZydisDecodedOperand &op,unsigned address_width) {
        return address_width==64 && op.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            op.mem.type==ZYDIS_MEMOP_TYPE_MEM && op.mem.index==ZYDIS_REGISTER_NONE &&
            (op.mem.segment==ZYDIS_REGISTER_DS || op.mem.segment==ZYDIS_REGISTER_SS) &&
            ZydisRegisterGetClass(op.mem.base)==ZYDIS_REGCLASS_GPR64;
    }
    void compare(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
        *this={};
        if (ins.mnemonic!=ZYDIS_MNEMONIC_CMP || ins.operand_count_visible!=2 ||
            !field(v[0],ins.address_width) || v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return;
        const auto limit=v[1].imm.value.u&mask(v[0].size);
        if (limit>UINT16_MAX) return;
        *this={static_cast<std::int32_t>(v[0].mem.disp.value),static_cast<std::uint16_t>(limit),
               static_cast<std::uint8_t>(v[0].size),false,v[0].mem.base,v[0].mem.segment};
    }
    void refine(ZydisMnemonic branch,bool taken) {
        if (!width) return;
        const bool inclusive=branch==(taken ? ZYDIS_MNEMONIC_JBE : ZYDIS_MNEMONIC_JNBE);
        const bool exclusive=branch==(taken ? ZYDIS_MNEMONIC_JB : ZYDIS_MNEMONIC_JNB);
        if (checked || (!inclusive && !(exclusive && maximum))) { *this={}; return; }
        checked=true;
        maximum-=exclusive;
    }
    void apply(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,Value &value,bool copy) {
        if (!width || ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.mnemonic==ZYDIS_MNEMONIC_NOP) return;
        if (ins.operand_count_visible==2 && number(v[0])>=0) {
            const auto m=ins.mnemonic;
            if (checked && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX) &&
                v[0].size>=32 && field(v[1],ins.address_width) && (copy || (v[1].size==width &&
                v[1].mem.base==base && v[1].mem.segment==segment && v[1].mem.disp.value==displacement)))
                value.constrain(maximum,64);
            else if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA) && number(v[0])!=number(base))
                return;
        }
        *this={};
    }
};

struct State : SelectorRegisters {
    SavedCondition condition;
    MemoryGuard memory;
    // The fallback of a conditional move can wrap before the guard,
    // yet be nonnegative everywhere that fallback is actually used.
    struct Difference {
        int source=-1,destination=-1;
        std::uint32_t amount=0;
        bool operator==(const Difference &) const = default;
    } difference;
    // A checked register still contains a dword read above entry RSP.
    // This records equality with memory, never a value supplied by the caller.
    struct StackRead {
        std::int32_t at=0;
        int reg=-1;
        bool operator==(const StackRead &) const = default;
    } input;
    static constexpr auto unknown=INT32_MIN;
    // Track one narrow value and its exact zero extension. Once both
    // copies reside in the frame, registers no longer witness identity.
    // An unknown store on a later iteration can at most justify showing
    // the initially proved destinations as conditional alternatives.
    struct Pair {
        std::int32_t narrow=unknown,wide=unknown;
        std::int8_t source=-1,extended=-1;
        std::uint8_t bits=0,stored=0;
        bool possible=false;
        bool operator==(const Pair &) const = default;
        bool complete() const { return narrow!=unknown && wide!=unknown; }
        bool overlaps(std::int32_t at,unsigned width) const {
            const auto end=std::int64_t(at)+width/8;
            return (narrow!=unknown && at<std::int64_t(narrow)+bits/8 && narrow<end) ||
                   (wide!=unknown && at<std::int64_t(wide)+stored/8 && wide<end);
        }
        void alias(bool trial) {
            if (trial && complete()) possible=true;
            else *this={};
        }
        bool merge(const Pair &other) {
            if (!bits || *this==other) return false;
            auto next=other;
            next.possible=possible;
            if (next!=*this) *this={};
            else if (possible) return false;
            else possible=true;
            return true;
        }
    } pair;
    std::array<std::uint32_t,16> lower{};
    std::array<Values,16> values{};
    // Low dword identity is preserved by either a 32- or 64-bit copy.
    // It says nothing about an uncleared upper half at an address use.
    std::array<std::uint16_t,16> copies{};
    // MOV r64,r64 keeps all address bits. A dword copy, even a write
    // to the same register, only witnesses equality of the low half.
    std::array<std::uint16_t,16> wide{};
    // A zero extension may be hoisted before the compare that checks
    // the source byte or word. Only those low bits are equal.
    struct Extension {
        // One relation per destination. Keeping only the requested
        // selector made the same graph depend on sibling query order.
        std::uint8_t source=0,width=0;
        // A lost source on another path is safe only if its destination
        // already lies in [0,limit). Width is always 8 or 16.
        std::uint16_t limit=0;
        bool operator==(const Extension &) const = default;
        Extension including(std::uint64_t maximum) const {
            if (maximum>=mask(width)) return {};
            return {source,width,std::max(limit,static_cast<std::uint16_t>(maximum+1))};
        }
        Extension merge(const Extension &other,std::uint64_t before,std::uint64_t added) const {
            if (*this==other) return *this;
            if (!width) {
                // Joining an already covered path cannot add facts.
                if (!other.width || before>=added) return {};
                return other.including(before);
            }
            if (source==other.source && width==other.width)
                return {source,width,std::max(limit,other.limit)};
            return including(added);
        }
    };
    std::array<Extension,16> extensions{};
    unsigned active=0;
    void relation(unsigned dst,Extension ext) {
        extensions[dst]=ext;
        if (ext.width) active|=1u<<dst;
        else active&=~(1u<<dst);
    }
    std::uint16_t selector=0;
    // A full-width test can exclude zero while the low dword is zero.
    // Do not use this fact for narrower reads or across any rewrite.
    std::uint16_t nonzero64=0;
    // Bit (CF*2 + ZF) denotes one possible combination of the flags.
    unsigned outcomes=15;
    std::array<Spill,4> slots{};
    std::int32_t sp=unknown,bp=unknown;
    bool exposed=true;

    unsigned aliases(unsigned reg) const { return copies[reg] | (1u<<reg); }
    static void detach(auto &peers,unsigned reg) {
        if (!peers[reg]) return;
        const auto keep=static_cast<std::uint16_t>(~(1u<<reg));
        for (auto &group:peers) group&=keep;
        peers[reg]=0;
    }
    void forget(unsigned reg) {
        if (input.reg==static_cast<int>(reg)) input={};
        if (difference.source==static_cast<int>(reg) || difference.destination==static_cast<int>(reg))
            difference={};
        for (auto pending=active;pending;pending&=pending-1) {
            const auto dst=static_cast<unsigned>(std::countr_zero(pending));
            if (dst==reg || extensions[dst].source==reg) relation(dst,{});
        }
        // MOV and SETcc preserve flags. A surviving dword copy can
        // still witness a comparison against the overwritten register.
        if (compare.bit==static_cast<int>(reg)) compare={};
        if (compare.reg==static_cast<int>(reg)) {
            const auto live=compare.width==64 ? wide[reg] : copies[reg];
            if (live) compare.reg=std::countr_zero(live);
            else compare={};
        }
        detach(wide,reg);
        detach(copies,reg);
        const auto keep=static_cast<std::uint16_t>(~(1u<<reg));
        for (auto &slot:slots) slot.copies&=keep;
        selector&=keep;
        nonzero64&=keep;
        values[reg]={};
        lower[reg]=0;
    }
    void copy(unsigned dst,unsigned src,bool full) {
        if (dst==src) {
            if (!full) detach(wide,dst);
            return;
        }
        const auto link=[&](auto &peers) {
            const unsigned group=peers[src]|(1u<<src)|(1u<<dst);
            for (auto members=group;members;members&=members-1) {
                const auto i=std::countr_zero(members);
                peers[i]=static_cast<std::uint16_t>(group^(1u<<i));
            }
        };
        link(copies);
        if (full) link(wide);
        if (selector&(1u<<src)) selector|=static_cast<std::uint16_t>(1u<<dst);
        for (auto &slot:slots) if (slot.copies&(1u<<src)) slot.copies|=static_cast<std::uint16_t>(1u<<dst);
    }
    Values domain(unsigned reg) const {
        if (lower[reg]==regs[reg].low_maximum) return {{lower[reg]},1};
        return values[reg];
    }
    bool contains(unsigned reg,std::uint32_t x) const {
        return x>=lower[reg] && x<=regs[reg].low_maximum && values[reg].allows(x);
    }
    // A low-dword equality applies to all its copies. Only copies with
    // independent extension evidence may also narrow the full address.
    bool select(unsigned group,std::uint32_t x) {
        for (unsigned i=0;i<regs.size();++i) if (group&(1u<<i)) {
            if (!contains(i,x)) return false;
            lower[i]=x;
            narrow(i,x);
            values[i]={};
        }
        return true;
    }

    const Spill *find(std::int32_t at,unsigned width) const {
        for (const auto &slot:slots) if (slot.at && slot.at==at && slot.width==width) return &slot;
        return nullptr;
    }
    const Spill *reload(const ZydisDecodedOperand &op,unsigned address_width) const {
        const auto at=location(op,address_width);
        for (const auto &slot:slots) {
            if (!slot.at || slot.at!=at || slot.width<op.size) continue;
            // A low byte/word of a wider little-endian store is sufficient
            // only when the discarded bits are already known to be zero.
            if (slot.width==op.size || (slot.rva==unknown_rva && slot.maximum<=mask(op.size))) return &slot;
        }
        return nullptr;
    }
    bool merge(const State &other,unsigned back_edges,unsigned rows,const WidenLimits &limits) {
        bool changed=false;
        changed|=pair.merge(other.pair);
        for (auto pending=active|other.active;pending;pending&=pending-1) {
            const auto dst=static_cast<unsigned>(std::countr_zero(pending));
            const auto joined=extensions[dst].merge(other.extensions[dst],regs[dst].maximum,
                                                     other.regs[dst].maximum);
            if (joined!=extensions[dst]) { relation(dst,joined); changed=true; }
        }
        if (condition.byte>=0 && condition!=other.condition) { condition={}; changed=true; }
        if (memory.width && memory!=other.memory) { memory={}; changed=true; }
        if (difference.amount && difference!=other.difference) { difference={}; changed=true; }
        if (input.at && input!=other.input) { input={}; changed=true; }
        if ((outcomes|other.outcomes)!=outcomes) { outcomes|=other.outcomes; changed=true; }
        auto intersect=[&](auto &mask,auto incoming) {
            if (mask&~incoming) { mask&=incoming; changed=true; }
        };
        intersect(selector,other.selector);
        intersect(nonzero64,other.nonzero64);
        intersect(extended32,other.extended32);
        auto combine=[&](auto &minimum,auto added) {
            if (added>=minimum) return;
            minimum=back_edges>=4 ? 0 : added;
            changed=true;
        };
        for (unsigned i=0;i<regs.size();++i) {
            intersect(copies[i],other.copies[i]);
            intersect(wide[i],other.wide[i]);
            if (values[i].count || lower[i]==regs[i].low_maximum) {
                const auto a=domain(i),b=other.domain(i);
                if (a!=b) {
                    const auto both=back_edges>=6 ? Values{} : a.join(b);
                    if (values[i]!=both) { values[i]=both; changed=true; }
                }
            }
            combine(lower[i],other.lower[i]);
            combine(parts[i].minimum,other.parts[i].minimum);
            auto &old=regs[i];
            const auto &added=other.regs[i];
            changed|=parts[i].merge(other.parts[i],old.low_maximum,added.low_maximum,back_edges,rows);
            auto upper=[&](auto &maximum,auto incoming) {
                if (maximum>=incoming) return;
                const auto fallback=incoming<=limits[i] ? limits[i] : std::numeric_limits<decltype(incoming)>::max();
                maximum=widen(back_edges,incoming,rows) ? fallback : incoming;
                changed=true;
            };
            upper(old.maximum,added.maximum);
            upper(old.low_maximum,added.low_maximum);
            if (old.rva!=unknown_rva && old.rva!=added.rva) { old.rva=unknown_rva; changed=true; }
        }
        if (pushed && pushed!=other.pushed) { pushed.reset(); changed=true; }
        if ((compare.reg>=0 || compare.bit>=0) && compare!=other.compare) { compare={}; changed=true; }
        if (restoring && restoring!=other.restoring) { restoring=0; changed=true; }
        if (sp!=unknown && sp!=other.sp) { sp=unknown; slots={}; changed=true; }
        if (bp!=unknown && bp!=other.bp) { bp=unknown; changed=true; }
        if (!exposed && other.exposed) { exposed=true; changed=true; }
        for (auto &slot:slots) if (slot.at) {
            const auto *added=other.find(slot.at,slot.width);
            if (!added || slot.rva!=added->rva) { slot={}; changed=true; continue; }
            if (slot.saved_index && !added->saved_index) { slot.saved_index=false; changed=true; }
            intersect(slot.copies,added->copies);
            combine(slot.minimum,added->minimum);
            if (added->maximum>slot.maximum) {
                if (widen(back_edges,added->maximum,rows)) slot={};
                else slot.maximum=added->maximum;
                changed=true;
            }
        }
        return changed;
    }
    std::int32_t coordinate(ZydisRegister base,std::int64_t displacement=0) const {
        const auto pos=base==ZYDIS_REGISTER_RSP ? sp : base==ZYDIS_REGISTER_RBP ? bp : unknown;
        if (pos==unknown || displacement<INT32_MIN || displacement>INT32_MAX) return unknown;
        const auto result=pos+displacement;
        return result>unknown && result<=INT32_MAX ? static_cast<std::int32_t>(result) : unknown;
    }
    std::int32_t location(const ZydisDecodedOperand &v,unsigned width) const {
        if (!frame_slot(v,width)) return unknown;
        return coordinate(v.mem.base,v.mem.disp.value);
    }
    bool paired_read(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) const {
        return pair.complete() && memory.checked && memory.segment==ZYDIS_REGISTER_SS &&
            memory.width==pair.bits && coordinate(memory.base,memory.displacement)==pair.narrow &&
            ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 && number(v[0])>=0 &&
            v[1].size==pair.stored && location(v[1],ins.address_width)==pair.wide;
    }
    void observe_pair(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,bool trial) {
        if (sp==unknown) { pair={}; return; }
        const auto m=ins.mnemonic;
        const auto mov=m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2;
        const auto dst=ins.operand_count_visible ? number(v[0]) : -1;
        if (pair.bits) for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &op=v[i];
            if (!(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto at=location(op,ins.address_width);
                if (i || !op.size || op.size%8 || bit_string_index(ins,v) ||
                    (!mov && ins.meta.category!=ZYDIS_CATEGORY_LOGICAL &&
                     ins.meta.category!=ZYDIS_CATEGORY_BINARY && !xmm_store_copy(ins,v))) {
                    pair={}; return;
                }
                if (at==unknown) {
                    pair.alias(trial && !frame_slot(op,ins.address_width)); return;
                }
                if (pair.overlaps(at,op.size)) { pair={}; return; }
                if (pair.complete() || !mov || at<sp || std::int64_t(at)+op.size/8>0) return;
                const auto src=number(v[1]);
                if (src<0 || high_byte(v[1].reg.value)) return;
                if (op.size==pair.bits && (src==pair.source || src==pair.extended)) pair.narrow=at;
                if (src==pair.extended && op.size>pair.bits && op.size>=32) {
                    pair.wide=at;
                    pair.stored=static_cast<std::uint8_t>(op.size);
                }
                if (pair.complete()) pair.source=pair.extended=-1;
                return;
            }
            const auto reg=number(op);
            if (reg<0) continue;
            if (reg==number(ZYDIS_REGISTER_RSP)) { pair={}; return; }
            if (reg==pair.extended) pair.extended=-1;
            if (reg==pair.source) pair.source=-1;
        }
        if (pair.complete() || dst<0 || v[0].size<32 ||
            !(mov || m==ZYDIS_MNEMONIC_MOVZX) || v[1].size>32) return;
        // MOV r32,[slot] and MOVZX both clear every untested high bit.
        // A short register source can be saved after the extension.
        const auto at=location(v[1],ins.address_width);
        const auto src=number(v[1]);
        if (at!=unknown && at>=sp && (at>=8 || std::int64_t(at)+v[1].size/8<=0))
            pair={at,unknown,-1,static_cast<std::int8_t>(dst),static_cast<std::uint8_t>(v[1].size)};
        else if (m==ZYDIS_MNEMONIC_MOVZX && src>=0 && !high_byte(v[1].reg.value))
            pair={unknown,unknown,static_cast<std::int8_t>(src),static_cast<std::int8_t>(dst),
                  static_cast<std::uint8_t>(v[1].size)};
    }
    // Only isolated spill trials can set saved_index. The normal closure
    // drops every possible alias, even after a successful trial.
    void possible_alias() {
        for (auto &slot:slots) if (!slot.saved_index) slot={};
    }
    void store(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned i,int trial,unsigned witness) {
        const auto at=location(v[i],ins.address_width);
        const auto bits=v[i].size;
        // Reject unknown aliases, implicit writes and instructions whose
        // effective range may be larger than the decoded memory operand.
        const auto cat=ins.meta.category;
        const bool simple=ins.mnemonic==ZYDIS_MNEMONIC_MOV || cat==ZYDIS_CATEGORY_BINARY ||
            cat==ZYDIS_CATEGORY_LOGICAL || cat==ZYDIS_CATEGORY_SETCC || xmm_store_copy(ins,v);
        const bool direct=!i && simple && !bit_string_index(ins,v);
        if (input.at && (at==unknown || !bits || bits%8 || !direct ||
            (at<std::int64_t(input.at)+4 && input.at<std::int64_t(at)+bits/8))) input={};
        if (at==unknown && direct && !frame_slot(v[i],ins.address_width)) {
            possible_alias(); return;
        }
        if (at==unknown || !bits || bits%8 || !direct) {
            slots={}; return;
        }
        const auto end=std::int64_t(at)+bits/8;
        for (auto &slot:slots)
            if (slot.at && at<std::int64_t(slot.at)+slot.width/8 && slot.at<end) slot={};
        if (sp==unknown || at<sp || end>0 || bits>64 || !(v[0].actions & ZYDIS_OPERAND_ACTION_WRITE)) return;
        Spill next{at,static_cast<std::uint8_t>(bits)};
        if (cat==ZYDIS_CATEGORY_SETCC) next.maximum=1;
        else if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2) return;
        else if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto literal=v[1].imm.value.u & mask(bits);
            if (literal>UINT32_MAX) return;
            next.maximum=next.minimum=static_cast<std::uint32_t>(literal);
        } else if (const auto src=number(v[1]);src>=0 && !high_byte(v[1].reg.value)) {
            const auto &value=regs[src];
            if (bits==64 && value.rva!=unknown_rva) next.rva=value.rva;
            else {
                const auto limit=upper(src,bits);
                if (limit>UINT32_MAX || limit>mask(bits)) return;
                next.maximum=static_cast<std::uint32_t>(limit);
                next.saved_index=bits>=32 && ((src==trial && limit<256) || (copies[src]&witness));
                if (bits>=32) next.copies=static_cast<std::uint16_t>(aliases(src));
                if (value.upper(bits)<=mask(bits)) next.minimum=lower[src];
                if (!next.saved_index && !next.minimum && next.maximum==mask(bits)) return;
            }
        } else return;
        for (auto &slot:slots) if (!slot.at) { slot=next; break; }
    }
};

// A probe has its own bounded body walk. The enclosing instruction was
// already charged by the propagation loop, irrespective of this lookup.
// A collision just replaces an answer. Never deny a later callee a proof.
template<class Key,class T,unsigned Bits> struct WalkSlots {
    struct Entry { Key key{}; T value{}; bool valid=false; };
    std::vector<Entry> entries;
    Entry &at(Key key) {
        if (entries.empty()) entries.resize(1u<<Bits);
        return entries[(std::uint64_t(key)*0x9e3779b97f4a7c15ull)>>(64-Bits)];
    }
    template<typename F> T get(Key key,F compute) {
        auto &hit=at(key);
        if (!hit.valid || hit.key!=key) hit={key,compute(),true};
        return hit.value;
    }
};

// Only allocate a helper cache when verifying a focused local write.
struct LocalSpills {
    bool checked=false;
    unsigned fuel=32768;
    // Cache completed positive proofs only. Active ancestors are distinct
    // from memoized results. Evicting an entry cannot break cycle detection.
    struct Proof {unsigned cost,levels;};
    WalkSlots<std::uint64_t,Proof,6> helpers;
    std::array<std::uint64_t,32> active;
    std::array<unsigned,32> height;
    unsigned depth=0;
    bool verify(const Image &,std::uint32_t target,unsigned first);
    bool below(const Image &,std::uint32_t target,unsigned first);
};

// This query asks the direct leaf checker about *memory* (no register
// and no ABI fallback). An RSP change or a write outside fixed image
// data, including through an argument pointer, fails that check.
struct CallProofs {
    int trial=-1;
    int reader=-1;
    bool pairs=false,trial_pairs=false,used_trial=false;
    LocalSpills *local=nullptr;
    struct Preserved { bool slots=false,base=false; };
    WalkSlots<std::uint32_t,Preserved,5> sites;
    WalkSlots<std::uint64_t,bool,7> addresses;
    unsigned loop_bases=0,selectors=0,witness=0;
    bool all_selectors=false;
    WalkSlots<std::uint32_t,unsigned,6> helpers;
    WalkSlots<std::uint32_t,unsigned,12> *shared=nullptr;
    bool untouched(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,unsigned reg) {
        if (!ins.raw.imm[0].is_relative || !ins.raw.imm[0].value.s ||
            ins.operand_width!=64 || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
        const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (target<0 || target>=image.pe.image_size) return false;
        // Only direct near calls with a nonzero relative displacement
        // reach this point. Both proofs inspect the immutable callee,
        // independent of the caller graph or which register was selected.
        const auto callee=static_cast<std::uint32_t>(target);
        const auto prove=[&] {
            return verified_stack_descent(image,callee)
                ? (0xffffu & ~(1u<<4)) : direct_selector_untouched(image,ip,ins);
        };
        const auto kept=shared ? shared->get(callee,prove) : helpers.get(callee,prove);
        return kept&(1u<<reg);
    }
    // Optimizers may keep an invariant table base in a volatile register
    // across a private leaf. Check that exact register without ABI fallback.
    bool keeps_address(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,unsigned reg) {
        if (!(loop_bases & (1u<<reg)) || !ins.raw.imm[0].is_relative || !ins.raw.imm[0].value.s || ins.operand_width!=64 ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
        const auto key=(std::uint64_t(ip)<<4)|reg;
        return addresses.get(key,[&] {
            const auto r=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,reg);
            return direct_call_preserves(image,ip,ins,r,false) || untouched(image,ip,ins,reg);
        });
    }
    Preserved check(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
        if (!ins.raw.imm[0].is_relative || !ins.raw.imm[0].value.s) return {};
        return sites.get(ip,[&] {
            const bool slots=direct_call_preserves(image,ip,ins,ZYDIS_REGISTER_NONE,false);
            return Preserved{slots,slots && direct_call_preserves(image,ip,ins,ZYDIS_REGISTER_RBP,false)};
        });
    }
};

void stack_effect(State &s,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                  const ZydisDecodedOperand *v,CallProofs &calls) {
    const auto m=ins.mnemonic;
    const auto unknown=State::unknown;
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        s.input={};
        const bool normal=ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_width==64 &&
            !(ins.raw.imm[0].is_relative && !ins.raw.imm[0].value.s);
        if (!normal || image.go_code(ip)) { s.sp=s.bp=unknown; s.slots={}; s.pair={}; return; }
        const auto reserved=image.sysv_abi() ? 0 : 32;
        // No red zone or Win64 home space value is kept across a call.
        for (auto &slot:s.slots) if (slot.at && slot.at<s.sp+reserved) slot={};
        const bool live=s.pair.complete() || std::any_of(s.slots.begin(),s.slots.end(),[](auto &slot) {return slot.at;});
        const auto kept=s.bp!=unknown || (live && !s.exposed) ? calls.check(image,ip,ins) : CallProofs::Preserved{};
        if (s.sp%16!=-8) s.slots={};
        else if (s.exposed || !kept.slots) s.possible_alias();
        if (s.pair.bits) {
            if (!s.pair.complete() || s.sp%16!=-8 || s.pair.narrow<s.sp+reserved || s.pair.wide<s.sp+reserved)
                s.pair={};
            else if (s.exposed || !kept.slots) {
                const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
                const auto first=std::int64_t(std::min(s.pair.narrow,s.pair.wide))-s.sp;
                if (calls.local && !s.exposed && ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s &&
                    dest>0 && dest<image.pe.image_size && first>=32 && first<=65536 &&
                    calls.local->below(image,static_cast<std::uint32_t>(dest),static_cast<unsigned>(first)))
                    calls.local->checked=true;
                else s.pair.alias(calls.trial_pairs && ins.raw.imm[0].is_relative);
            }
        }
        if (!kept.base) s.bp=unknown;
        return;
    }
    const bool push=m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64;
    const bool pop=m==ZYDIS_MNEMONIC_POP && ins.operand_width==64 &&
        number(v[0])>=0 && v[0].reg.value!=ZYDIS_REGISTER_RSP;
    // Once both values are saved, a normal PUSH writes below the live
    // frame. A POP into a GPR can only discard that bottom word. Keep
    // entry-relative coordinates, and check both slots after adjusting SP.
    if (calls.pairs && !((push || pop) && s.pair.complete() && s.sp!=unknown &&
        s.pair.narrow>=s.sp && s.pair.wide>=s.sp)) s.observe_pair(ins,v,calls.trial_pairs);
    const auto dst=ins.operand_count_visible ? number(v[0]) : -1;
    const bool frame_dst=(dst==number(ZYDIS_REGISTER_RSP) || dst==number(ZYDIS_REGISTER_RBP)) && v[0].size==64;
    auto next_sp=s.sp,next_bp=s.bp;
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto &op=v[i];
        if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                if (!push) s.store(ins,v,i,calls.trial,calls.witness);
            } else if (m==ZYDIS_MNEMONIC_LEA && (!frame_dst || calls.local) &&
                       (s.coordinate(op.mem.base)!=unknown || s.coordinate(op.mem.index)!=unknown)) s.exposed=true;
            continue;
        }
        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto r=number(op);
        if (r!=number(ZYDIS_REGISTER_RSP) && r!=number(ZYDIS_REGISTER_RBP)) continue;
        const auto base=r==number(ZYDIS_REGISTER_RSP) ? ZYDIS_REGISTER_RSP : ZYDIS_REGISTER_RBP;
        if (i<ins.operand_count_visible && (op.actions & ZYDIS_OPERAND_ACTION_MASK_READ) &&
            (!frame_dst || (calls.local && dst!=r)) && s.coordinate(base)!=unknown) s.exposed=true;
        if (!(op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        auto &next=base==ZYDIS_REGISTER_RSP ? next_sp : next_bp;
        next=unknown;
        if ((push || pop) && base==ZYDIS_REGISTER_RSP) next=s.coordinate(base,push ? -8 : 8);
        else if (i==0 && frame_dst && ins.operand_count_visible==2) {
            if (m==ZYDIS_MNEMONIC_MOV && number(v[1])>=0) next=s.coordinate(v[1].reg.value);
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[1].mem.index==ZYDIS_REGISTER_NONE)
                next=s.coordinate(v[1].mem.base,v[1].mem.disp.value);
            if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                next=s.coordinate(base,m==ZYDIS_MNEMONIC_SUB ? -v[1].imm.value.s : v[1].imm.value.s);
        }
    }
    s.bp=next_bp;
    s.sp=next_sp>0 ? unknown : next_sp;
    if (s.sp==unknown) s.input={};
    if (s.pair.complete() && (s.sp==unknown || s.pair.narrow<s.sp || s.pair.wide<s.sp)) s.pair={};
    for (auto &slot:s.slots) if (s.sp==unknown || slot.at<s.sp) slot={};
}

// Use the same fixed-width domain as branches, origins and arguments.
// A successful check on a low subregister alone cannot prove that the
// upper half is zero. Project only the bits consumed at this use.
fixed_width::KnownFacts input_fact(const State &s,unsigned id,unsigned width,std::uint32_t minimum=0) {
    using F=fixed_width::KnownFacts;
    using B=fixed_width::Facts;
    const auto &r=s.regs[id];
    const auto lo=std::max(s.lower[id],minimum);
    // Enumerated alternatives describe the low dword only.
    if (width<=32 || r.maximum<=UINT32_MAX) {
        const auto choices=s.domain(id);
        if (choices.count>0) {
            F::Set finite;
            for (unsigned i=0;i<choices.size();++i) {
                const auto n=choices.items[i];
                if (n>=lo && n<=r.low_maximum && (n&255u)<=s.parts[id].byte &&
                    (n&65535u)<=s.parts[id].word) finite.insert(n);
            }
            if (finite.count) return F::finite(finite);
        }
    }
    const auto high=r.upper(width);
    auto bits=B::top().range(lo,high);
    if (width==64 && (high>UINT32_MAX || r.low_maximum<high))
        bits=bits.restrict_low(32,lo,r.low_maximum);
    if (s.parts[id].word<UINT16_MAX) bits=bits.restrict_low(16,0,s.parts[id].word);
    if (s.parts[id].byte<UINT8_MAX) bits=bits.restrict_low(8,0,s.parts[id].byte);
    // Restricting a lane while its parent is unknown retains a bit
    // mask, not necessarily the exact endpoint. Restore the interval
    // when the consuming instruction explicitly selects this lane.
    if (width==8 || width==16) bits=bits.slice(width).range(0,s.upper(id,width));
    return bits.is_bottom() ? F{} : F(bits);
}

// Materialize KnownFacts only during the transfer. The per-frontier
// state remains compact when scanning a large function for the first time.
struct IndexDefinition {
    Value value;
    Parts parts;
    Values choices;
    std::uint32_t minimum=0;
};

IndexDefinition index_definition(const State &s,const Image &image,std::uint32_t ip,
                                 const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                                 unsigned dst) {
    using F=fixed_width::KnownFacts;
    const auto width=v[0].size;
    const auto m=ins.mnemonic;
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    const MicroOp op{&ins,{v,ins.operand_count},{}};
    const auto access=op.gpr(dst);
    if (access.operand!=0 || !access.written) return {};
    auto read=[&](ZydisRegister reg,unsigned * =nullptr)->F {
        const auto src=number(reg);
        if (src<0) return {};
        // A partial write needs the old parent for insertion. Only
        // the low 32 bits of the address matter to a 32-bit LEA.
        const auto request=width<32 && static_cast<unsigned>(src)==dst ? 64u : high_byte(reg) ? 16u :
            std::min<unsigned>(width,ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,reg));
        return input_fact(s,static_cast<unsigned>(src),request,s.parts[src].minimum);
    };
    auto load=[](const auto &,unsigned)->std::optional<std::uint64_t> {return {};};
    auto fact=fixed_width::written_gpr(op,access,read,load,true,true);
    if (fact.is_bottom()) return {};
    if (width==32 && (access.zero>>32)==UINT32_MAX) fact=fact.slice(32);
    IndexDefinition result;
    auto &value=result.value;
    const auto low=fact.slice(32);
    value.maximum=fact.hi;
    value.low_maximum=static_cast<std::uint32_t>(low.hi);
    result.minimum=static_cast<std::uint32_t>(low.lo);
    result.parts.constrain(16,fact.slice(16).hi);
    result.parts.constrain(8,fact.slice(8).hi);
    if (width==8 && high_byte(v[0].reg.value) && !(access.written&0xff))
        result.parts.constrain(8,s.upper(dst,8));
    const auto src=ins.operand_count_visible>=2 ? number(v[1]) : -1;
    if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && width==64 &&
        v[1].mem.base==ZYDIS_REGISTER_RIP && v[1].mem.index==ZYDIS_REGISTER_NONE) {
        const auto at=std::int64_t(ip)+ins.length+v[1].mem.disp.value;
        if (at>=0 && at<image.pe.image_size) value.rva=static_cast<std::uint32_t>(at);
    }
    if (m==ZYDIS_MNEMONIC_MOV && src>=0 && width>=32) {
        if (width==64) value.rva=s.regs[src].rva;
        value.constrain(s.regs[src].low_maximum,32);
        result.parts=s.parts[src];
    }
    if (ins.meta.category==ZYDIS_CATEGORY_CMOV && width==64 && src>=0 &&
        s.regs[src].rva==s.regs[dst].rva) value.rva=s.regs[src].rva;
    // Preserve exact low alternatives only when the compact set
    // holds all of them. Never confuse an overflowing set with an
    // exhaustive prefix that can prune the remaining labels.
    const auto &domain=low.alternatives;
    if (domain.count>0 && domain.size()<=result.choices.items.size())
        for (unsigned i=0;i<domain.size();++i)
            result.choices.insert(static_cast<std::uint32_t>(domain.items[i]));
    if (width<32) return result;
    // Exclusions survive bijections, not masks or other projections.
    // Exact low values may still be available for a wide copy whose
    // high bits depend on the caller.
    if (m==ZYDIS_MNEMONIC_MOV && src>=0) {
        result.minimum=s.lower[src];
        result.choices=s.values[src];
    } else if (!result.choices.count) {
        int from=static_cast<int>(dst);
        std::uint32_t add=0;
        if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
            v[1].mem.index==ZYDIS_REGISTER_NONE) {
            from=number(v[1].mem.base);
            add=static_cast<std::uint32_t>(v[1].mem.disp.value);
        } else if (m==ZYDIS_MNEMONIC_INC) add=1;
        else if (m==ZYDIS_MNEMONIC_DEC) add=UINT32_MAX;
        else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                 v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto n=static_cast<std::uint32_t>(v[1].imm.value.u);
            add=m==ZYDIS_MNEMONIC_ADD ? n : 0u-n;
        } else from=-1;
        if (from>=0 && s.values[from].count<0)
            result.choices=s.values[from].project([&](std::uint32_t n){return n+add;},true);
    }
    // These refinements depend on relationships between the
    // selector and another definition, not just on its bits.
    if ((m==ZYDIS_MNEMONIC_TZCNT || m==ZYDIS_MNEMONIC_BSF) &&
        src>=0 && v[1].size==width && (s.lower[src] || (width==64 && (s.nonzero64&(1u<<src)))))
        value.constrain(width-1,64);
    if (m==ZYDIS_MNEMONIC_MOVZX && src>=0 && !high_byte(v[1].reg.value) &&
        s.compare.reg==src && s.compare.width==v[1].size && !(s.outcomes&4)) {
        const auto first=s.compare.limit+!(s.outcomes&2);
        if (first<=value.low_maximum)
            result.minimum=std::max(result.minimum,static_cast<std::uint32_t>(first));
    }
    const auto &cmp=s.compare;
    if (width==32 && src>=0 && cmp.width==32 && cmp.reg==src && (s.outcomes&4) &&
        (m==ZYDIS_MNEMONIC_CMOVB || m==ZYDIS_MNEMONIC_CMOVBE)) {
        const auto count=cmp.limit+(m==ZYDIS_MNEMONIC_CMOVBE);
        const auto maximum=s.regs[src].low_maximum;
        const auto &d=s.difference;
        const bool folded=d.source==src && d.destination==int(dst) && d.amount<=count &&
                          maximum<count+d.amount;
        if (count && !s.lower[src] && !s.values[src].count && maximum>=count-1 &&
            (s.regs[dst].maximum<count || folded)) value.constrain(count-1,64);
    }
    if (ins.operand_count_visible==2 && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
         m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
        if (const auto *slot=s.reload(v[1],ins.address_width)) {
            const bool sign=m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
            if (sign && slot->maximum>=(UINT64_C(1)<<(v[1].size-1))) return result;
            if (slot->rva!=unknown_rva) value.rva=slot->rva;
            else value.constrain(slot->maximum,64);
            result.minimum=slot->minimum;
        }
    }
    return result;
}

void compare_inputs(State &s,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    s.memory.compare(ins,v);
    const bool test=ins.mnemonic==ZYDIS_MNEMONIC_TEST;
    s.outcomes=test ? 3 : 7;
    s.compare={};
    if (ins.operand_count_visible!=2 || number(v[0])<0 || high_byte(v[0].reg.value)) return;
    const auto reg=number(v[0]),other=number(v[1]);
    const auto width=v[0].size;
    const auto bits=mask(width);
    std::uint64_t literal;
    if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) literal=v[1].imm.value.u & bits;
    else if (other==reg && v[1].reg.value==v[0].reg.value) {
        if (!test) { s.outcomes=2; return; }
        literal=bits;
    } else if (other>=0 && width<=32 && !high_byte(v[1].reg.value) &&
               s.lower[other]==s.regs[other].low_maximum) literal=s.lower[other]&bits;
    else return;
    if (!test || literal==bits) s.compare={reg,width,test ? 0 : literal};
    // A finite set may agree on flags even when it disagrees on every
    // concrete value. Keep those flags independently of later MOVs.
    if (width>32) return;
    const auto domain=s.domain(reg);
    if (domain.count<=0) return;
    s.outcomes=0;
    for (unsigned i=0;i<domain.size();++i) {
        const auto x=domain.items[i]&bits;
        if (test) s.outcomes|=(x&literal) ? 1 : 2;
        else s.outcomes|=x<literal ? 4 : x==literal ? 2 : 1;
    }
}

void update(State &s,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
            const ZydisDecodedOperand *v,CallProofs &calls) {
    const bool writes_flags=ins.cpu_flags && (ins.cpu_flags->modified|ins.cpu_flags->set_0|
                                              ins.cpu_flags->set_1|ins.cpu_flags->undefined);
    s.condition.update(s,ins,v,writes_flags);
    if (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST)
        return compare_inputs(s,ins,v);
    if (writes_flags || ins.meta.category==ZYDIS_CATEGORY_CALL) s.outcomes=15;
    if (writes_flags) s.compare={};
    if (writes_flags && ins.mnemonic==ZYDIS_MNEMONIC_BT && ins.operand_count_visible==2) {
        // BT on a register wraps its subscript modulo the operand width.
        // Use the known low mask only when all possible indices fit it.
        const auto bits=number(v[0]),index=number(v[1]);
        if (bits>=0 && index>=0 && s.lower[bits]==s.regs[bits].low_maximum &&
            s.regs[index].low_maximum < std::min(32u,unsigned(v[0].size))) {
            s.compare.bit=static_cast<std::int16_t>(index);
            s.compare.limit=s.lower[bits];
        }
    }
    stack_effect(s,image,ip,ins,v,calls);
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        s.pushed.reset();
        s.compare={};
        s.memory={};
        const bool all=image.go_code(ip);
        for (unsigned i=0;i<s.regs.size();++i) {
            if (!all && nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i),image.sysv_abi())) continue;
            if (!all && s.regs[i].rva!=unknown_rva && calls.keeps_address(image,ip,ins,i)) continue;
            if (!all && s.regs[i].maximum<=UINT32_MAX && ins.raw.imm[0].is_relative) {
                if ((calls.all_selectors || (calls.selectors&(1u<<i))) && calls.untouched(image,ip,ins,i)) continue;
            }
            s.regs[i]={};
            s.parts[i]={};
            s.extended32&=~(1u<<i);
            s.forget(i);
        }
        if (all) return;
    }
    if (ins.meta.category==ZYDIS_CATEGORY_SETCC) s.memory={};
    if (ins.mnemonic==ZYDIS_MNEMONIC_CDQE) {
        // The implicit EAX source is unchanged. A prior unsigned check
        // proves all of RAX only when it also excludes the sign bit.
        const auto bound=s.regs[0].low_maximum;
        s.regs[0]={};
        s.extended32|=1;
        s.narrow(0,bound);
        s.forget(0);
        return;
    }
    const auto dst=ins.operand_count_visible && ((v[0].actions&ZYDIS_OPERAND_ACTION_WRITE) ||
        ins.meta.category==ZYDIS_CATEGORY_CMOV || ins.mnemonic==ZYDIS_MNEMONIC_BSF)
        ? number(v[0]) : -1;
    auto definition=dst>=0 ? index_definition(s,image,ip,ins,v,static_cast<unsigned>(dst)) : IndexDefinition{};
    auto &[value,parts,values,minimum]=definition;
    auto result=dst;
    int copy=-1;
    std::int32_t read=0;
    const bool paired=calls.pairs && s.paired_read(ins,v);
    if (paired && s.pair.possible) calls.used_trial=true;
    s.memory.apply(ins,v,value,paired);
    if (result>=0) {
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].size>=32 && v[1].size==v[0].size) {
            copy=number(v[1]);
            if (v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (calls.reader>=0 && v[1].size==32) {
                    read=s.location(v[1],ins.address_width);
                    if (read>=8 && read==s.input.at && s.input.reg==s.compare.reg) {
                        copy=s.input.reg;
                        value.constrain(s.regs[copy].low_maximum,64);
                        minimum=s.lower[copy];
                        values=s.values[copy];
                    }
                }
                // A guard may still compare a surviving copy of the
                // spilled dword. Reconnect only unmodified aliases.
                if (const auto *slot=s.reload(v[1],ins.address_width))
                    if (const unsigned live=slot->copies&~(1u<<result)) copy=std::countr_zero(live);
            }
        }
        if (values.count>0) {
            minimum=std::max(minimum,values.items[0]);
            value.constrain(values.items[values.size()-1],32);
            if (values.count==1) values={};
        }
    }
    if (s.pushed && ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_width==64 &&
        number(v[0])>=0 && v[0].reg.value!=ZYDIS_REGISTER_RSP) {
        result=number(v[0]);
        minimum=static_cast<std::uint32_t>(*s.pushed);
        value={static_cast<std::uint64_t>(*s.pushed),unknown_rva,minimum};
    }
    for (unsigned i=0;i<ins.operand_count;++i) {
        if (!(v[i].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto reg=number(v[i]);
        if (s.pushed && (v[i].type==ZYDIS_OPERAND_TYPE_MEMORY || reg==number(ZYDIS_REGISTER_RSP)))
            s.pushed.reset();
        if (reg<0) continue;
        const bool written=i==0 && reg==result;
        bool extended_value=written && value.maximum<=UINT32_MAX;
        // Byte and word writes preserve bit 31 and all higher bits, so a
        // prior zero/sign extension still applies after a low-32 guard.
        if (v[i].size==8 || v[i].size==16)
            extended_value|=(s.extended32&(1u<<reg))!=0;
        if (written && v[0].size==64 && ins.operand_count_visible>=2) {
            if ((ins.mnemonic==ZYDIS_MNEMONIC_MOVSX || ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD) && v[1].size<=32)
                extended_value=true;
            else if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
                const auto src=number(v[1]);
                if (src>=0 && (s.extended32&(1u<<src))) extended_value=true;
            }
        }
        if (extended_value) s.extended32|=1u<<reg;
        else s.extended32&=~(1u<<reg);
        s.regs[reg]=written ? value : Value{};
        s.parts[reg]=written ? parts : Parts{};
        if (!written || copy!=reg) s.forget(reg);
        else {
            s.nonzero64&=static_cast<std::uint16_t>(~(1u<<reg));
            if (s.compare.reg==reg && s.compare.width>v[0].size) s.compare={};
        }
        if (written) {
            s.lower[reg]=minimum;
            s.values[reg]=values;
            if (reg==calls.reader && read>=8) s.input={read,reg};
            if (copy>=0) s.copy(reg,copy,v[0].size==64 && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER);
            if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v[0].size==32 && ins.address_width==64 &&
                v[1].mem.index==ZYDIS_REGISTER_NONE && v[1].mem.disp.value<0) {
                const int base=number(v[1].mem.base);
                if (base>=0 && base!=reg)
                    s.difference={base,reg,0u-static_cast<std::uint32_t>(v[1].mem.disp.value)};
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOVZX && v[0].size>=32 && number(v[1])>=0 &&
                !high_byte(v[1].reg.value) && number(v[1])!=reg) {
                if (calls.all_selectors || (calls.selectors&(1u<<reg)))
                    s.relation(reg,{static_cast<std::uint8_t>(number(v[1])),static_cast<std::uint8_t>(v[1].size)});
            }
        }
    }
    if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64 &&
        v[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        if (ins.raw.imm[0].size==8) s.pushed=static_cast<std::int8_t>(ins.raw.imm[0].value.u);
        if (ins.raw.imm[0].size==32) s.pushed=static_cast<std::int32_t>(ins.raw.imm[0].value.u);
    }
    // Logical operations set ZF from the result and clear CF and
    // OF, just like a TEST of the destination against itself.
    if (dst>=0 && v[0].size>=32 && (ins.mnemonic==ZYDIS_MNEMONIC_OR ||
        ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_AND)) {
        s.outcomes=3;
        s.compare={dst,v[0].size,0};
    }
}
// The four flag combinations are kept separately from register facts.
// A MOV can overwrite the compared input without changing the flags used
// by the next Jcc. A subsequent flag writer invalidates both constraints.
// Edge constraints use the same Jcc interpretation as a scalar SSA
// query. Keep the three possible comparison outcomes until the consuming
// edge so SETcc and an intervening flag-preserving MOV remain expressible.
bool constrain_comparison(State &s,const Compare &cmp,unsigned outcomes) {
    if (cmp.reg<0) return true;
    outcomes&=7;
    if (!outcomes || outcomes==7) return outcomes!=0;
    static constexpr unsigned cc[]={0,7,4,3,2,5,6,0};
    const fixed_width::Bound guard(cc[outcomes],cmp.width,0,cmp.limit,nullptr);
    const auto bits=mask(cmp.width);
    const auto lane=fixed_width::Facts::top().range(0,std::min(bits,s.upper(cmp.reg,cmp.width)));
    const auto checked=guard.apply(lane);
    if (checked.is_bottom()) return false;
    const auto high=checked.hi;
    auto &operand=s.regs[cmp.reg];

    if (cmp.width==64) {
        const unsigned whole=s.wide[cmp.reg] | (1u<<cmp.reg);
        for (auto live=whole;live;live&=live-1)
            s.regs[std::countr_zero(live)].constrain(high,64);
        if (checked.lo) s.nonzero64|=static_cast<std::uint16_t>(whole);
        if (outcomes==2) return s.select(s.aliases(cmp.reg),static_cast<std::uint32_t>(cmp.limit));
        if (operand.maximum>UINT32_MAX) return true;
    }
    auto group=s.aliases(cmp.reg);
    // A joined extension can be bounded on unrelated paths, but
    // it cannot inherit either equality or an exclusion from them.
    for (auto pending=s.active;pending;pending&=pending-1) {
        const auto dst=static_cast<unsigned>(std::countr_zero(pending));
        const auto &ext=s.extensions[dst];
        if (ext.width<cmp.width || ext.source!=cmp.reg) continue;
        if (!ext.limit) group|=1u<<dst;
        else if (ext.width==cmp.width)
            s.narrow(dst,std::max<std::uint64_t>(high,ext.limit-1));
    }
    for (;group;group&=group-1) {
        const auto i=static_cast<unsigned>(std::countr_zero(group));
        auto &lo=s.lower[i];
        auto &value=s.regs[i];
        auto &set=s.values[i];
        const auto filtered=input_fact(s,i,32).refine(guard);
        if (filtered.is_bottom()) return false;
        if (cmp.width<32) s.parts[i].constrain(cmp.width,high);
        const auto first=std::max<std::uint64_t>({lo,checked.lo,filtered.lo});
        if (first>value.low_maximum) return false;
        lo=static_cast<std::uint32_t>(first);
        s.narrow(i,filtered.hi);
        if (set.count>0) {
            set={};
            for (unsigned k=0;k<filtered.alternatives.size();++k)
                set.insert(static_cast<std::uint32_t>(filtered.alternatives.items[k]));
        }
        if (value.low_maximum<=bits) {
            s.narrow(i,high);
            if (guard.excluded && cmp.limit>=lo && cmp.limit<=value.low_maximum)
                set.insert(static_cast<std::uint32_t>(cmp.limit),true);
        }
        if (!set.trim(lo,value.low_maximum)) return false;
        s.narrow(i,value.low_maximum);
    }
    return true;
}

bool refine(State &s,ZydisMnemonic branch,bool taken) {
    s.memory.refine(branch,taken);
    auto &cmp=s.compare;
    const auto cc=xref::conditions::jump_code(branch);
    if (xref::conditions::signed_order(cc)) {
        const auto order=xref::conditions::ordered_jump(xref::conditions::comparison_set(cc),false);
        if (cmp.reg<0 || cmp.width!=32 || cmp.limit>INT32_MAX) return true;
        const bool lower=taken==(order==ZYDIS_MNEMONIC_JNB || order==ZYDIS_MNEMONIC_JNBE);
        if (!lower && s.regs[cmp.reg].low_maximum>INT32_MAX) return true;
        s.narrow(cmp.reg,INT32_MAX);
        branch=order;
    }
    const auto mask=xref::conditions::carry_zero_set(xref::conditions::jump_code(branch));
    if (!mask) return true;
    unsigned outcomes=(taken ? mask : ~mask)&15;
    s.outcomes&=outcomes;
    if (!s.outcomes) return false;
    outcomes=s.outcomes;
    const auto &saved=s.condition;
    if (saved.one_flags) {
        const unsigned parents=((outcomes&saved.one_flags) ? saved.on_one : 0u) |
            ((outcomes&saved.zero_flags) ? saved.on_zero : 0u);
        if (!parents || (parents!=7 && !constrain_comparison(s,saved.source,parents))) return false;
    }
    if (cmp.bit>=0 && (!(outcomes&3) || !(outcomes&12))) {
        const auto ones=static_cast<std::uint32_t>(cmp.limit);
        const auto last=std::min(s.regs[cmp.bit].low_maximum,31u);
        const auto positions=((outcomes&12) ? ones : ~ones)&(UINT32_MAX>>(31-last));
        if (!positions) return false;
        // BT constrains the byte consumed by a later normalization.
        // It does not establish the density of an unmodified selector.
        auto &lane=s.parts[cmp.bit];
        lane.minimum=std::max(lane.minimum,static_cast<std::uint8_t>(std::countr_zero(positions)));
        lane.constrain(16,31u-std::countl_zero(positions));
        return true;
    }
    return constrain_comparison(s,cmp,outcomes);
}

// Some large routines end in multiple tail jumps. Only admit a
// transfer to another runtime entry after the matching stack adjustment
// and the exact reverse of all prologue pushes, on every incoming path.
struct Frame {
    std::array<ZydisRegister,8> saved;
    unsigned count=0,bytes=0;
    static constexpr unsigned prologue=16,active=UINT32_MAX;
    std::uint32_t begin=0,body=0;
    // Schedulers can prepare outgoing integer arguments between saves
    // or restores. Restrict the instruction forms to one integer result
    // and flags. No memory access or stack/saved-register write is hidden.
    bool argument(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,bool saving) const {
        if (ins.operand_count_visible!=2 || number(v[0])<0 || v[0].size<32) return false;
        const auto reg=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v[0].reg.value);
        if (reg==ZYDIS_REGISTER_RSP || (nonvolatile_gpr(reg,!primary_frame) &&
            (!saving || std::find(saved.begin(),saved.begin()+count,reg)==saved.begin()+count))) return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_LEA:
            return v[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
        case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
            return number(v[1])>=0;
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
            return number(v[1])>=0 || v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        default: return false;
        }
    }

    // ELF has no Win64 unwind allocation record. Require a linear sequence
    // of saved nonvolatile registers and a fixed, aligned stack frame.
    static Frame sysv(const Image &image,std::uint32_t start,std::uint32_t end) {
        Frame f{};
        f.begin=start;
        auto ip=start;
        for (unsigned i=0;i<24 && ip<end;++i) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(ip,true),ins,ops) || ins.length>end-ip) return {};
            ip+=ins.length;
            if (ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 || ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            // A fast return may branch away before the first save.
            // The other arm must still execute every save in order.
            if (!f.count && (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
                (ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative &&
                 ins.raw.imm[0].value.s>0))) continue;
            const auto &a=ops[0],&b=ops[1];
            if (f.argument(ins,ops,true)) continue;
            if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH && number(a)>=0 && a.size==64 &&
                nonvolatile_gpr(a.reg.value,true) && f.count<f.saved.size()) {
                if (std::find(f.saved.begin(),f.saved.begin()+f.count,a.reg.value)!=f.saved.begin()+f.count) return {};
                f.saved[f.count++]=a.reg.value;
                continue;
            }
            if (ins.mnemonic!=ZYDIS_MNEMONIC_SUB || number(a)<0 || a.reg.value!=ZYDIS_REGISTER_RSP) {
                // A leaf may need only saves, or no stack at all. Track
                // changes starting with the first non-prologue instruction.
                f.body=f.count ? ip-ins.length : start;
                return f;
            }
            if (b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !b.imm.value.u || b.imm.value.u>65536) return {};
            f.bytes=static_cast<unsigned>(b.imm.value.u);
            if ((f.bytes+8*f.count)%16!=8) return {};
            f.body=ip;
            return f;
        }
        return {};
    }
    // GCC can encode a 128-byte frame with ADD RSP,-128 and its
    // inverse SUB RSP,-128. Use 64-bit modular arithmetic and require
    // the exact allocation recorded in the unwind information.
    static std::uint64_t rsp_change(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
        if (ins.operand_count_visible!=2 || number(v[0])<0 || v[0].reg.value!=ZYDIS_REGISTER_RSP ||
            v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
        if (ins.mnemonic==ZYDIS_MNEMONIC_ADD) return v[1].imm.value.u;
        if (ins.mnemonic==ZYDIS_MNEMONIC_SUB) return 0-v[1].imm.value.u;
        return 0;
    }
    // MSVC may save home registers before the pushes and record all
    // stores at the final SUB. A chained fragment shares the primary
    // prologue. Require an exact match with that record before using
    // a restored external jump as an exit in the switch proof.
    bool primary_frame=false;
    static Frame primary(const Image &image,std::uint32_t start,std::uint32_t end,std::uint32_t jump) {
        const auto owner=image.runtime_piece(jump);
        if (!owner || owner->entry!=start || owner->entry_end!=end || !owner->win64_unwind ||
            owner->handler_data || owner->begin!=start || owner->end!=end) return {};
        using Op=Image::FrameOp;
        std::array<Op,9> proof;
        Frame f{};
        unsigned used=0,slots=0;
        bool copied_rsp=false;
        auto ip=start;
        for (unsigned i=0;i<proof.size() && ip<owner->entry_end;) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(ip,true),ins,v) || ins.length>owner->entry_end-ip) return {};
            ip+=ins.length;
            const auto &a=v[0],&b=v[1];
            // A saved RBP may receive RSP as a local address register
            // without SET_FPREG. Never derive the restoration from RBP.
            if (!copied_rsp && f.count && f.saved[f.count-1]==ZYDIS_REGISTER_RBP &&
                ins.mnemonic==ZYDIS_MNEMONIC_MOV && number(a)>=0 && a.reg.value==ZYDIS_REGISTER_RBP &&
                number(b)>=0 && b.reg.value==ZYDIS_REGISTER_RSP) {
                copied_rsp=true;
                continue;
            }
            const auto allocation=0-rsp_change(ins,v);
            if (allocation && allocation<=65536) {
                f.bytes=static_cast<unsigned>(allocation);
                const auto depth=8*f.count+f.bytes;
                if (depth%16!=8) return {};
                proof[i]={Op::Allocate,ip-start,0,f.bytes};
                for (unsigned j=0;j<i;++j) if (proof[j].kind==Op::Save) proof[j].value+=depth;
                if (!image.matches_primary_frame(start,ip,std::span(proof).first(i+1))) return {};
                f.begin=start;
                f.body=ip;
                f.primary_frame=true;
                return f;
            }
            const bool push=ins.mnemonic==ZYDIS_MNEMONIC_PUSH;
            if (!push && !slots && image.matches_primary_frame(start,ip-ins.length,std::span(proof).first(i))) {
                f.begin=start;
                f.body=ip-ins.length;
                f.primary_frame=true;
                return f;
            }
            if (ins.operand_count_visible<(push ? 1 : 2)) return {};
            const auto &src=push ? a : b;
            if (number(src)<0 || src.size!=64 || !win64_nonvolatile_gpr(src.reg.value)) return {};
            const auto r=static_cast<unsigned>(number(src));
            if (used&(1u<<r)) return {};
            used|=1u<<r;
            if (push) {
                if (f.count==f.saved.size()) return {};
                f.saved[f.count++]=src.reg.value;
                proof[i]={Op::Push,ip-start,r,0};
            } else {
                if (f.count || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !frame_slot(a,ins.address_width) ||
                    a.mem.base!=ZYDIS_REGISTER_RSP || a.size!=64 || a.mem.disp.value<8 ||
                    a.mem.disp.value>32 || a.mem.disp.value%8) return {};
                const auto off=static_cast<unsigned>(a.mem.disp.value);
                if (slots&(1u<<(off/8))) return {};
                slots|=1u<<(off/8);
                proof[i]={Op::Save,ip-start,r,off};
            }
            ++i;
        }
        return {};
    }

    static Frame read(const Image &image,std::uint32_t start,std::uint32_t end,std::uint32_t jump) {
        Frame f{};
        if (image.go_code(start)) return {};
        if (image.sysv_abi()) return sysv(image,start,end);
        const auto layout=image.fixed_stack_allocation(jump);
        if (!layout || layout->begin!=start || layout->end!=end) {
            // Restoration uses the verified allocation and reverse POP
            // sequence only, even when RBP was set before later pushes.
            if (const auto pointer=checked_pointer_frame(image,start,end,nullptr,FrameAnchor::AnyVerified)) {
                f.saved=pointer->saved;
                f.count=pointer->count;
                f.bytes=pointer->bytes;
                f.begin=start;
                f.body=pointer->body;
                f.primary_frame=true;
                return f;
            }
            return primary(image,start,end,jump);
        }
        using Op=Image::FrameOp;
        std::array<Op,19> proof;
        unsigned used=0;
        for (auto ip=start;ip<layout->body;) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(image.at(ip,true),ins,v) || ins.length>layout->body-ip) return {};
            ip+=ins.length;
            if (used==proof.size()) return {};
            if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
                if (f.count==f.saved.size() ||
                    std::find(f.saved.begin(),f.saved.begin()+f.count,v[0].reg.value)!=f.saved.begin()+f.count) return {};
                f.saved[f.count++]=v[0].reg.value;
                proof[used++]={Op::Push,ip-start,static_cast<unsigned>(number(v[0])),0};
            } else if (ins.mnemonic==ZYDIS_MNEMONIC_SUB ||
                       (ins.mnemonic==ZYDIS_MNEMONIC_ADD && 0-rsp_change(ins,v)==layout->bytes)) {
                // fixed_stack_allocation also verifies SUB RSP,RAX
                // after a stack probe and ADD RSP,negative immediate.
                proof[used++]={Op::Allocate,ip-start,0,layout->bytes};
            } else if (xmm_store_copy(ins,v)) {
                proof[used++]={Op::SaveXmm,ip-start,static_cast<unsigned>(xmm_id(v[1].reg.value)),
                               static_cast<unsigned>(v[0].mem.disp.value)};
            }
        }
        const auto operations=std::span(proof).first(used);
        if (!image.matches_frame(start,end,operations) && !image.matches_cleanup_frame(start,end,operations))
            return primary(image,start,end,jump);
        f.bytes=layout->bytes;
        if ((f.bytes+8*f.count)%16!=8) return {};
        f.begin=start;
        f.body=layout->body;
        f.primary_frame=true;
        return f;
    }
    bool restored(unsigned n) const {
        return body && n==(!bytes && !count ? active : count+1);
    }
    unsigned advance(unsigned n,std::uint32_t ip,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) const {
        if (body) {
            // A jump into the prologue, an inconsistent join or a second
            // stack adjustment invalidates the candidate on this path.
            if (!n) return 0;
            if (begin<=ip && ip<body) {
                if (n!=prologue+ip-begin) return 0;
                return ip+ins.length==body ? active : n+ins.length;
            }
            // Besides SysV argument slots, size-optimized code uses
            // PUSH imm / POP reg as a short move. Track the depth
            // through scheduling and joins, never across a Win64 call.
            constexpr unsigned max_slots=32;
            if (n>=active-max_slots) {
                const auto slots=active-n;
                if (ins.meta.category==ZYDIS_CATEGORY_CALL)
                    return (bytes+8*(count+slots))%16==8 && (!primary_frame || (!slots && bytes>=32)) &&
                           ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                           ins.operand_width==64 ? n : 0;
                if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64)
                    return slots<max_slots && (!primary_frame || v[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                        ? n-1 : 0;
                const bool pop=ins.mnemonic==ZYDIS_MNEMONIC_POP && number(v[0])>=0 &&
                    v[0].size==64 && v[0].reg.value!=ZYDIS_REGISTER_RSP;
                const bool discard=pop && !nonvolatile_gpr(v[0].reg.value,!primary_frame);
                if (slots && pop && (discard || (primary_frame &&
                    std::find(saved.begin(),saved.begin()+count,v[0].reg.value)!=saved.begin()+count)))
                    return n+1;
                if (slots && ins.mnemonic==ZYDIS_MNEMONIC_ADD && number(v[0])>=0 &&
                    v[0].reg.value==ZYDIS_REGISTER_RSP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                    v[1].imm.value.u<=8*slots && !(v[1].imm.value.u%8))
                    return n+static_cast<unsigned>(v[1].imm.value.u)/8;
                bool changed=false;
                for (unsigned i=0;i<ins.operand_count;++i)
                    if (number(v[i])==number(ZYDIS_REGISTER_RSP) && (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                        changed=true;
                if (!changed) return n;
                if (slots) return 0;
                // A single unused stack slot may be discarded by popping
                // into a scratch register instead of ADD RSP,8.
                if (bytes==8 && discard) return 1;
                if (!bytes && count) n=1; // The first POP starts the epilogue.
            } else if (ins.mnemonic!=ZYDIS_MNEMONIC_POP) {
                return n<=count+1 && (ins.mnemonic==ZYDIS_MNEMONIC_NOP ||
                       ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER || argument(ins,v,false)) ? n : 0;
            }
        }
        if (bytes && (primary_frame || ins.mnemonic==ZYDIS_MNEMONIC_ADD) && rsp_change(ins,v)==bytes) return 1;
        if (n && n<=count && ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_width==64 && number(v[0])>=0 &&
            v[0].reg.value==saved[count-n]) return n+1;
        return 0;
    }
};

// A direct helper can reuse its caller's outgoing arguments before a
// tail call. Check its entire frame, including the next tail target,
// against the first protected byte. This proof assumes Win64 ownership
// of unexposed argument slots and is used only for local write queries.
bool LocalSpills::below(const Image &image,std::uint32_t target,unsigned first) {
    if (!fuel || depth==active.size()) return false;
    const auto key=(std::uint64_t(target)<<32)|first;
    const auto end=active.begin()+depth;
    if (std::find(active.begin(),end,key)!=end) return false;
    auto &hit=helpers.at(key);
    const auto before=fuel;
    unsigned levels;
    if (hit.valid && hit.key==key && hit.value.cost<=fuel && hit.value.levels<=active.size()-depth) {
        fuel-=hit.value.cost;
        levels=hit.value.levels;
    } else {
        active[depth]=key;
        height[depth++]=1;
        const bool safe=verify(image,target,first);
        levels=height[--depth];
        if (!safe) return false;
        hit={key,{before-fuel,levels},true};
    }
    if (depth) height[depth-1]=std::max(height[depth-1],levels+1);
    return true;
}

bool LocalSpills::verify(const Image &image,std::uint32_t target,unsigned first) {
    const auto owner=image.runtime_piece(target);
    if (!owner || owner->entry!=target || owner->begin!=target || owner->end!=owner->entry_end ||
        !owner->win64_unwind || owner->handler_data || owner->end<=target || owner->end-target>8192 ||
        image.go_code(target) || image.vectorcall_entry(target)) return false;
    const auto end=owner->end;
    if (!image.readonly_section(target,end-target,true) || !image.contiguous_code(target,end-target)) return false;
    // Only register pushes, home saves, a saved RBP copy and fixed
    // allocation can precede the body.
    const auto frame=Frame::primary(image,target,end,target);
    if (!frame.primary_frame || !frame.body || frame.body>=end) return false;
    const auto depth=std::int64_t(frame.bytes)+8*frame.count;
    constexpr auto interior=UINT32_MAX-256;
    std::vector<unsigned> states(end-frame.body);
    std::vector<std::uint32_t> work;
    auto enter=[&](std::uint32_t ip,unsigned state) {
        if (ip<frame.body || ip>=end || !state) return false;
        auto &prior=states[ip-frame.body];
        if (prior) return prior==state;
        prior=state;
        work.push_back(ip);
        return true;
    };
    enter(frame.body,Frame::active);
    while (!work.empty()) {
        if (!fuel) return false;
        --fuel;
        const auto ip=work.back();
        work.pop_back();
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data_selected(image.at(ip,true),ins,v) || ins.length>end-ip) return false;
        const auto at=ip-frame.body,after=ip+ins.length;
        for (unsigned i=1;i<ins.length;++i) {
            if (states[at+i]) return false;
            states[at+i]=interior;
        }
        const auto cat=ins.meta.category;
        const auto state=states[at];
        if (cat==ZYDIS_CATEGORY_RET) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                ins.operand_count_visible || ins.operand_width!=64 || !frame.restored(state)) return false;
            continue;
        }
        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            if (!ins.raw.imm[0].is_relative) return false;
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (dest>=frame.body && dest<end) {
                if (!enter(static_cast<std::uint32_t>(dest),state)) return false;
            } else if (dest<=0 || dest>=image.pe.image_size || !frame.restored(state) ||
                       !below(image,static_cast<std::uint32_t>(dest),first)) return false;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR) continue;
        }
        if (cat==ZYDIS_CATEGORY_CALL) {
            // A nested CALL has only this allocation for outgoing
            // arguments. A self-call with at least as much room reuses
            // the same proof. Imports rely on the normal Win64 ABI.
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (!ins.raw.imm[0].is_relative || !ins.raw.imm[0].value.s || dest<=0 ||
                dest>=image.pe.image_size || (dest>target && dest<end) || frame.bytes<32) return false;
            const auto next=static_cast<std::uint32_t>(dest);
            if (!(next==target && frame.bytes>=first) && !ordinary_import_thunk(image,next) &&
                !below(image,next,frame.bytes)) return false;
        } else {
            if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL ||
                cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_SYSTEM ||
                ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)) return false;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &op=v[i];
                if (op.type==ZYDIS_OPERAND_TYPE_REGISTER && number(op)==number(ZYDIS_REGISTER_RSP) &&
                    i<ins.operand_count_visible && !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
                if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || number(op.mem.base)!=number(ZYDIS_REGISTER_RSP)) continue;
                if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) return false;
                if (!(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (state!=Frame::active || i || !frame_slot(op,ins.address_width) || !op.size || op.size%8 ||
                    bit_string_index(ins,v) || op.mem.disp.value<0 ||
                    (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && cat!=ZYDIS_CATEGORY_BINARY &&
                     cat!=ZYDIS_CATEGORY_LOGICAL && !xmm_store_copy(ins,v))) return false;
                const auto last=op.mem.disp.value+op.size/8;
                // Neither the saved registers nor the return address
                // may be overwritten en route to a matching epilogue.
                if (last>frame.bytes && (op.mem.disp.value<depth+8 || last>depth+8+first)) return false;
            }
        }
        if (!enter(after,frame.advance(state,ip,ins,v))) return false;
    }
    return true;
}

// A Win64 leaf that only prepares arguments before a tail jump can
// legitimately lack an unwind record. Require forward branches to rejoin
// on decoded boundaries and the final jump to enter a distinct function.
bool tail_adapter(const Image &im,std::uint32_t ip,std::uint32_t caller) {
    const auto bytes=im.at(ip,true);
    const auto code=bytes.first(std::min<std::size_t>(bytes.size(),128));
    std::bitset<128> pending;
    unsigned off=0;
    for (unsigned i=0;i<24 && off<code.size();++i) {
        pending.reset(off);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data_selected(code.subspan(off),ins,ops) || im.runtime_piece(ip+off)) return false;
        const auto after=off+ins.length;
        if (ins.length>1 && im.runtime_piece(ip+after-1)) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP || ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            if (!ins.raw.imm[0].is_relative || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR ||
                !visible_data(ins)) return false;
            const auto dest=std::int64_t(ip)+after+ins.raw.imm[0].value.s;
            if (dest<0 || dest>=im.pe.image_size) return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
                const auto fn=im.runtime_piece(static_cast<std::uint32_t>(dest));
                return pending.none() && fn && fn->entry==dest && fn->begin==dest && fn->entry!=caller &&
                    !im.at(fn->entry,true).empty() && im.contiguous_code(ip,after);
            }
            if (dest<ip+after || dest-ip>=static_cast<std::int64_t>(code.size())) return false;
            pending.set(static_cast<unsigned>(dest-ip));
        } else {
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_LEA:
            case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_OR:
            case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_DEC:
            case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
            case ZYDIS_MNEMONIC_NOP: break;
            default: return false;
            }
            for (unsigned j=0;j<ins.operand_count;++j) if (ops[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                if (ops[j].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[j].reg.value==ZYDIS_REGISTER_RFLAGS) continue;
                const auto reg=number(ops[j]);
                if (reg<0 || reg==number(ZYDIS_REGISTER_RSP) ||
                    win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,reg))) return false;
            }
        }
        off=after;
    }
    return false;
}

// Split error arms can allocate, construct and clean up before a terminal
// call. Follow every ordinary fall-through. A bounded graph in a single
// Win64 runtime row allows shared cleanup tails and loops. No jump may
// enter the middle of an instruction or escape to an unchecked successor.
bool cold_path(const Image &image,NoReturnCalls &exits,std::int64_t target,bool restored,
               std::optional<std::uint32_t> &join,std::uint32_t caller,unsigned &fuel) {
    if (target<0 || target>=image.pe.image_size) return false;
    const auto first=static_cast<std::uint32_t>(target);
    const auto owner=image.runtime_piece(first);
    if (image.at(first,true).empty()) return false;
    if (restored && owner && first==owner->entry && first==owner->begin) return true;
    if (restored && image.is_elf() && sysv_import_thunk(image,first)) return true;
    if (restored && !owner && !image.sysv_abi() &&
        (!ordinary_import_thunk_name(image,first).empty() ||
         tail_adapter(image,first,caller) || win64_leaf_exit(image,first))) return true;
    const auto end=owner ? owner->end : image.pe.image_size;
    const bool split=owner && !image.sysv_abi() && owner->entry!=caller && !image.go_code(first) &&
        image.contiguous_code(owner->begin,end-owner->begin) && image.readonly_section(owner->begin,end-owner->begin,true);
    struct Point { std::uint32_t ip,length; };
    std::array<Point,64> points;
    points[0]={first,0};
    unsigned count=1,calls=0;
    bool copies=true,terminal=false;
    auto queue=[&](std::uint32_t at) {
        if (at>=end) return false;
        for (unsigned i=0;i<count;++i) {
            if (at==points[i].ip) return true;
            if (at>points[i].ip && at-points[i].ip<points[i].length) return false;
        }
        if (count==(split ? points.size() : 8u)) return false;
        points[count++]={at,0};
        return true;
    };
    for (unsigned n=0;n<count;++n) {
        if (!fuel) return false;
        --fuel;
        const auto ip=points[n].ip;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (ip>=end || !intel_decoder().read(image.at(ip,true),ins,v) || ins.length>end-ip) return false;
        points[n].length=ins.length;
        const auto after=ip+ins.length;
        for (unsigned i=0;i<count;++i) if (ip<points[i].ip && points[i].ip<after) return false;
        // A trap-only GCC cold arm may have no unwind row at all. Do not
        // cross into another function or infer a call contract in that case.
        if (!owner && (image.runtime_piece(ip) || image.runtime_piece(after-1))) return false;
        if (undefined_opcode(ins.mnemonic)) {
            terminal=true;
            continue;
        }
        if (owner && ins.mnemonic==ZYDIS_MNEMONIC_CALL && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (dest<0 || dest>=image.pe.image_size || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                ins.operand_width!=64 || ++calls>8) return false;
            const auto entry=static_cast<std::uint32_t>(dest);
            const auto callee=image.runtime_piece(entry);
            if (split && callee && (callee->entry==owner->entry || callee->entry==caller)) return false;
            if (exits.ends_cold_arm(ip,entry)) {
                terminal=true;
                continue;
            }
            // A regular call is never the proof. Require an independent
            // entry or an import stub and keep checking after it returns.
            if (!split || image.at(entry,true).empty()) return false;
            if (callee) {
                if (entry!=callee->entry || entry!=callee->begin) return false;
            } else if (ordinary_import_thunk_name(image,entry).empty()) return false;
        } else if (owner && (ins.mnemonic==ZYDIS_MNEMONIC_JMP || ins.meta.category==ZYDIS_CATEGORY_COND_BR)) {
            if (!ins.raw.imm[0].is_relative || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (dest<0 || dest>=image.pe.image_size) return false;
            const auto at=static_cast<std::uint32_t>(dest);
            // Only a short linear shuffle may re-enter a known local
            // continuation. require_join clears the entire incoming state.
            if (!split || at<owner->begin || at>=end) {
                if (!n || n>=4 || !copies || ins.mnemonic!=ZYDIS_MNEMONIC_JMP) return false;
                join=at;
                return true;
            }
            copies=false;
            if (!queue(at)) return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_JMP) continue;
        } else {
            switch (ins.mnemonic) {
            case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_NOP:
            case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_MOVZX:
            case ZYDIS_MNEMONIC_VZEROUPPER: break;
            case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_XOR:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_IMUL:
            case ZYDIS_MNEMONIC_VMOVD: case ZYDIS_MNEMONIC_MOVD:
                if (!split) return false;
                break;
            default:
                if (!split || !xmm_full_copy(ins)) return false;
                break;
            }
        }
        copies&=ins.operand_count_visible==2 && number(v[0])>=0 && v[0].size>=32 &&
                number(v[0])!=number(ZYDIS_REGISTER_RSP) &&
                ((ins.mnemonic==ZYDIS_MNEMONIC_MOV && (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                   (split && number(v[1])>=0))) || (split && (ins.mnemonic==ZYDIS_MNEMONIC_VMOVD ||
                   ins.mnemonic==ZYDIS_MNEMONIC_MOVD) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER));
        if (!queue(after)) return false;
    }
    return terminal;
}

} // namespace

// Reuse point storage across walks only for the duration of an xref
// traversal. Clearing a vector drops every old state. Only the explicit
// snapshots and exact negative keys below are used as evidence.
// Each proof walk has independent ordinary and path-sensitive instruction
// budgets. Account for the same two debits on replay. No caller completion
// state, predecessor list or selection from another image is cached here.
struct SwitchFacts::Memo {
    struct Budget {
        static unsigned limit(std::uint32_t extent) {
            return extent>192u*1024 ? 192u*1024 : std::clamp(2u*extent,16384u,192u*1024);
        }
        explicit Budget(std::uint32_t extent) : initial(limit(extent)),left(initial) {}
        unsigned initial;
        unsigned left;
    };
    // The index assigns a new generation at each insertion, even when
    // rebuilding the same owner after eviction. Revision zero means no graph.
    struct Key {
        std::uint32_t revision,start,end,load,jump;
        unsigned index,base;
        bool operator==(const Key &) const = default;
    };
    struct Entry {
        Key key;
        unsigned cost;
        std::optional<SwitchBound> value;
    };
    // Retain both an unqualified query and a graph revision at the
    // same jump without expanding either scope's storage.
    explicit Memo(Scope scope) : bits(scope==Scope::Function ? 5 : 13) {}
    unsigned bits;
    std::mutex mutex;
    std::vector<std::array<Entry,2>> entries;
    auto &bucket(const Key &key) {
        return entries[(key.jump*0x9e3779b9u)>>(32-bits)];
    }
    bool lookup(const Key &key,Budget &budget,std::optional<SwitchBound> &result) {
        std::lock_guard lock(mutex);
        if (entries.empty()) return false;
        auto &[entry,older]=bucket(key);
        if (entry.key!=key && older.key==key) std::swap(entry,older);
        if (entry.key!=key || !key.end || entry.cost>budget.left) return false;
        budget.left-=entry.cost;
        result=entry.value;
        return true;
    }
    void store(const Key &key,const Budget &budget,const std::optional<SwitchBound> &result) {
        std::lock_guard lock(mutex);
        if (entries.empty()) entries.resize(1u<<bits);
        auto &[entry,older]=bucket(key);
        if (entry.key!=key) older=entry;
        entry={key,budget.initial-budget.left,result};
    }
};

void SwitchFacts::prepare_memo() {
    if (!memo) memo=std::make_shared<Memo>(scope);
}

struct SwitchFacts::Workspace {
    // Sibling tables and retries can change the graph, never the instruction
    // bytes. Keep only exact, local PE decodes for the active function. All
    // paths, overlapping-boundary checks and incoming states are re-evaluated.
    struct Decoded {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        unsigned offset;
    };
    struct Instructions {
        static constexpr unsigned page_size=256;
        std::array<std::unique_ptr<Decoded[]>,128> pages;
        std::vector<const Decoded *> slots;
        std::uint32_t start=0,end=0;
        unsigned used=0,victim=0;

        void select(std::uint32_t first,std::uint32_t last) {
            if (start==first && end==last) return;
            slots.assign(last-first,nullptr);
            start=first;
            end=last;
            used=victim=0;
        }
        const Decoded *read(std::size_t at,std::span<const std::uint8_t> bytes) {
            if (auto *hit=slots[at]) return hit;
            // Round-robin replacement affects only immutable decodes. The
            // walk consumes a step for every lookup, including cache hits.
            constexpr unsigned capacity=128*page_size;
            const auto id=used<capacity ? used : victim;
            auto &page=pages[id/page_size];
            if (!page) page=std::make_unique_for_overwrite<Decoded[]>(page_size);
            auto &out=page[id%page_size];
            if (used==capacity) {
                if (slots[out.offset]==&out) slots[out.offset]=nullptr;
                victim=(victim+1)%capacity;
            } else ++used;
            out.offset=static_cast<unsigned>(at);
            if (!intel_decoder().read_data_selected(bytes,out.ins,out.ops)) return nullptr;
            slots[at]=&out;
            return &out;
        }
    } instructions;
    WalkSlots<std::uint32_t,unsigned,12> helpers;
    struct Point { State state; std::uint32_t ip; bool queued; unsigned revisits=0; };
    std::vector<Point> points;
    std::vector<std::uint32_t> pending;
    std::vector<int> positions;
    std::vector<std::uint8_t> boundaries;
    struct Read {
        std::uint32_t load;
        unsigned index,base;
        std::optional<SwitchBound> bound;
    };
    struct Snapshot {
        std::vector<Read> reads;
        std::vector<std::uint32_t> exits,unknown;
        struct Guard {std::uint32_t ip; unsigned narrowed;};
        std::vector<Guard> guards;
        std::vector<std::array<std::uint32_t,3>> copies;
        unsigned visits=0,remaining=0;
        bool complete=false,external_prefix=false;
        void clear() {
            reads.clear(); exits.clear(); unknown.clear(); guards.clear(); copies.clear();
            complete=external_prefix=false;
            visits=0;
        }
        // Every transfer to an already visited exit can cost one row
        // and one requeued terminal. Reserve at every visit, including
        // back edges. A conservative miss always runs the original walk.
        unsigned debit(unsigned rows) const { return rows*2*visits; }
        void extend(unsigned rows) {
            const auto cost=debit(rows);
            if (cost>remaining) complete=false;
            else remaining-=cost;
        }
        // The driver can be a different load from this sibling. Preserve
        // the actual maximum taken edge in its own window, including the
        // single-instruction zero extension at a byte comparison target.
        void constrain(const Image &image,std::uint32_t ip,const SelectorRegisters &before,const SelectorRegisters &after);
        void finish() {
            if (guards.size()>1)
                std::sort(guards.begin(),guards.end(),[](auto a,auto b){return a.ip<b.ip;});
            std::sort(copies.begin(),copies.end());
        }
        std::uint32_t witness(const Read &read) const {
            std::uint32_t out=0;
            const auto bit=1u<<read.index;
            auto pos=std::upper_bound(guards.begin(),guards.end(),read.load,[](auto at,auto v){return at<v.ip;});
            while (pos!=guards.begin()) {
                const auto &guard=*--pos;
                if (read.load-guard.ip>switch_entry_window) break;
                if (guard.narrowed&bit) {out=guard.ip;break;}
            }
            const std::array<std::uint32_t,3> key{read.load,read.index,0};
            const auto found=std::lower_bound(copies.begin(),copies.end(),key);
            if (found!=copies.end() && (*found)[0]==read.load && (*found)[1]==read.index) {
                // The previous instruction loaded the checked low byte.
                // Its source is the edge destination, not the load itself.
                out=std::max(out,(*found)[2]);
            }
            return out;
        }
    };
    Snapshot summary;
    // The last complete private graph, independent of the order in
    // which the reverse index discovers its members. No table from
    // this graph is inserted into the index or used to find a bound.
    std::uint32_t joint_start=0;
    std::map<std::uint32_t,SwitchTable> joint;
    bool verified(std::uint32_t start,std::uint32_t jump,const SwitchTable &t) const {
        if (start!=joint_start || t.prefix || t.roots_only || !t.other_local.empty()) return false;
        const auto found=joint.find(jump);
        if (found==joint.end()) return false;
        const auto &v=found->second;
        // Match every input to the proof, including ordered duplicate
        // slots. Display pages and alias groups are derived from those.
        return t.proof_start==v.proof_start && t.compare==v.compare && t.otherwise==v.otherwise &&
            t.alternate_entry==v.alternate_entry && t.partial_paths==v.partial_paths &&
            t.loop==v.loop && t.table_load==v.table_load && t.remap_load==v.remap_load &&
            t.subscript==v.subscript && t.targets==v.targets;
    }
    bool lookup(std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,unsigned rows,
                Memo::Budget &budget,std::optional<SwitchBound> &result) const;
};

namespace {
using Tables = std::map<std::uint32_t,SwitchTable>;
// Every incoming edge must execute the local proof. For a provisional
// loop the final replay can check the hoisted base and index at the load.
bool skips_guard(const Tables &tables,std::uint32_t target,bool call=false) {
    for (auto it=tables.lower_bound(target);it!=tables.end() && it->first-target<=switch_entry_window;++it) {
        const auto &t=it->second;
        const auto first=!call && t.possible() && t.loop ? t.loop->header : t.proof_start;
        if (target>first) return true;
    }
    return false;
}

// A narrow comparison immediately after a call says nothing about
// the upper bits used at the table read. Check those bits at every
// ordinary return of the helper, once per target and register.
struct NarrowResults {
    WalkSlots<std::uint64_t,unsigned,4> slots;
    void apply(SelectorRegisters &state,const Image &image,std::uint32_t target,std::span<const std::uint8_t> after);
};

enum class Goal { Base, CarriedBase, Probe, Bound, Field, Closure, SpillTrial, Labels, SpillLabels, NarrowReturn };
struct Query {
    Goal goal;
    std::uint32_t load,jump;
    unsigned index,base;
    std::span<const std::uint32_t> targets;
    bool ordered=true;
    int checked=-1;
    SwitchFacts::Workspace *facts=nullptr;
    std::uint32_t final_nop=0;
    bool local_writes=false;
    LocalSpills *local_pairs=nullptr;
    std::vector<std::uint32_t> *missing=nullptr;
    FrameIndices *indices=nullptr;
    unsigned field_limit=0;
    bool capture=false;
    SwitchFacts::Memo::Budget *budget=nullptr;
    std::span<const std::uint32_t> exit_sites{};
    const SwitchInput *input=nullptr;
    std::vector<std::uint8_t> *verified=nullptr;
};

// A taken edge can land on MOVZX esi,ax immediately before JMP [rsi*8+...].
// The edge narrows AX, not RSI. Tie that narrowing to the actual source
// and width of the copy. The walk must still prove the bound on all paths.
bool copied_bound(const Image &image,std::uint32_t dest,std::uint32_t load,unsigned index,
                  const SelectorRegisters &before,const SelectorRegisters &after) {
    const auto &cmp=after.compare;
    if (cmp.reg<0 || load<=dest || load-dest>15) return false;
    if (cmp.width==32) {
        if (after.regs[cmp.reg].low_maximum>=before.regs[cmp.reg].low_maximum) return false;
    } else if (cmp.width>=32 || after.upper(cmp.reg,cmp.width)>=before.upper(cmp.reg,cmp.width)) return false;
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    return intel_decoder().read(image.at(dest,true),ins,v) && ins.length==load-dest &&
        ins.mnemonic==(cmp.width==32 ? ZYDIS_MNEMONIC_MOV : ZYDIS_MNEMONIC_MOVZX) &&
        v[0].size>=32 && number(v[0])==static_cast<int>(index) && v[1].size==cmp.width &&
        number(v[1])==cmp.reg && !high_byte(v[1].reg.value);
}

// The first pass can use a path through a previously decoded table to
// locate another one. All tentative tables are then checked together:
// every reachable case contributes to the state at every dispatch load.
// Never promote a subset when another tentative edge fails its proof.
std::optional<SwitchBound> walk_once(const Image &image,std::uint32_t start,std::uint32_t end,
                                    const Tables *known,const Query &query) {
    const auto [goal,load,jump,index,base,targets,ordered,checked,facts,final_nop,local_writes,local_pairs,
                missing,indices,field_limit,capture,budget,exit_sites,input,verified]=query;
    if (input && !input->work) return {};
    const bool bounded=input && input->gpr<16 && (goal==Goal::Bound || goal==Goal::Closure);
    auto *snapshot=capture && facts && targets.empty() ? &facts->summary : nullptr;
    const bool spill_labels=goal==Goal::SpillLabels;
    const bool copied=checked>=0 && (goal==Goal::Probe || spill_labels);
    const bool labels=goal==Goal::Labels;
    const bool partitioned=copied || labels;
    const bool closing=goal==Goal::Closure;
    const bool returning=goal==Goal::NarrowReturn;
    const bool base_only=goal==Goal::Base || goal==Goal::CarriedBase;
    const bool probing=base_only || goal==Goal::Probe || spill_labels;
    if (end<=start || end-start>192*1024 || index>=16 || base>fixed_switch_base) return {};
    const auto base_rva=[base](const auto &regs) {
        return base==fixed_switch_base ? 0u : regs[base].rva;
    };
    auto owner=image.function_range(start);
    const bool leaf=!owner;
    if (leaf) {
        // Only propose a hoisted base here. The guard is local and the
        // complete graph including every case must prove the base again.
        if (returning) owner=std::pair{start,end};
        else {
            if (goal!=Goal::Base && !closing) return {};
            owner=image.export_window(start);
        }
    }
    if (!owner || owner->first!=start || owner->second!=end) return {};
    using Point=SwitchFacts::Workspace::Point;
    auto *instructions=facts ? &facts->instructions : nullptr;
    if (instructions) instructions->select(start,end);
    std::vector<int> local_positions;
    auto &positions=facts ? facts->positions : local_positions;
    positions.assign(end-start,-1);
    // Keep paths lacking the base separate for probes and for
    // decoding labels. A later LEA can restore a concrete address.
    // All actual switch proofs still merge every incoming path.
    std::vector<int> uninitialized(partitioned ? end-start : 0,-1);
    std::vector<Point> local_points;
    auto &points=facts ? facts->points : local_points;
    points.clear();
    // Even a probe can traverse thousands of predecessors in a large
    // function. Reserve a fraction of the likely graph to avoid moving
    // all accumulated register states on each growth of the worklist.
    points.reserve((end-start)/(probing ? 12 : 4)+1);
    const auto code=image.contiguous_code(start,end-start) ? image.at(start,true) : std::span<const std::uint8_t>{};
    std::vector<std::uint32_t> local_work;
    auto &work=facts ? facts->pending : local_work;
    work.clear();
    work.reserve(points.capacity());
    std::vector<std::uint8_t> local_boundaries;
    auto &boundaries=facts ? facts->boundaries : local_boundaries;
    boundaries.assign(end-start,0);
    // Pack corroborated secondary FDEs after the primary one. The address
    // gap is neither mapped nor charged to the worklist or state vectors.
    FunctionRegions regions{image,*owner,!leaf};
    auto include=[&](std::int64_t dest) {
        if (dest>=start && dest<end) return true;
        // A table arm may run in a nonadjacent LSDA/FDE or a Win64 chained
        // record. FunctionRegions requires a proven link to this owner. Never
        // extend the contiguous byte view across intervening functions.
        if (verified || partitioned || dest<0 || dest>=image.pe.image_size) return false;
        const auto old=regions.pieces.size();
        const auto span=regions.locate(static_cast<std::uint32_t>(dest),true);
        if (!span.second) return false;
        if (regions.pieces.size()!=old) {
            if (span.second<=span.first || span.second-span.first>192*1024-positions.size()) {
                regions.pieces.pop_back();
                return false;
            }
            positions.resize(positions.size()+(span.second-span.first),-1);
            boundaries.resize(positions.size());
        }
        return true;
    };
    auto offset=[&](std::uint32_t ip) -> std::size_t {
        if (ip>=start && ip<end) return ip-start;
        std::size_t base=end-start;
        for (auto [lo,hi]:regions.pieces) {
            if (ip>=lo && ip<hi) return base+(ip-lo);
            base+=hi-lo;
        }
        return positions.size();
    };
    if (!include(load) || !include(jump)) return {};
    bool partial=false,rejoined=false;
    std::uint32_t taken_entry=0;
    auto checked_entry=[&](std::int64_t dest,const SelectorRegisters &before,const SelectorRegisters &taken) {
        if (snapshot && dest>=0 && dest<=UINT32_MAX)
            snapshot->constrain(image,static_cast<std::uint32_t>(dest),before,taken);
        if (dest<0 || dest>load || load-dest>switch_entry_window ||
            (labels && base_rva(taken.regs)==unknown_rva)) return;
        const auto ip=static_cast<std::uint32_t>(dest);
        if (taken.regs[index].maximum<before.regs[index].maximum ||
            ((base==fixed_switch_base || taken.compare.width==8) && copied_bound(image,ip,load,index,before,taken)))
            taken_entry=std::max(taken_entry,ip);
    };
    // Merge forward branches before replaying long shared suffixes.
    // Joint closure has a fixed edge set too. Merge its forward paths
    // before revisiting shared tails. Probes still use discovery order.
    const bool by_address=goal==Goal::Bound || goal==Goal::Field || closing;
    auto later=[&](auto x,auto y) { return points[x].ip>points[y].ip; };
    // A fall-through usually runs immediately. Store the next minimum
    // outside the heap instead of sifting it to the top, then removing
    // it on the next iteration. Equal addresses keep the old ordering.
    unsigned ready=UINT32_MAX;
    auto schedule=[&](unsigned id) {
        if (by_address) {
            if (ready==UINT32_MAX) {
                if (work.empty() || later(work.front(),id)) {
                    ready=id;
                    return;
                }
            } else if (later(ready,id)) std::swap(ready,id);
        }
        work.push_back(id);
        if (by_address) std::push_heap(work.begin(),work.end(),later);
    };
    WidenLimits limits{};
    // Delay widening only for slots which can feed a value back into a
    // loop. A table consisting entirely of local terminal instructions
    // cannot do that. Apply the same rule on replay and on a fresh walk.
    auto feedback=static_cast<unsigned>(targets.size());
    if (feedback>6 && feedback<=32 && goal==Goal::Bound && !image.is_elf() &&
        std::all_of(targets.begin(),targets.end(),[&](std::uint32_t ip) {
            if (ip<start || ip>=end) return false;
            ZydisDecodedInstruction ins;
            return intel_decoder().read(image.at(ip,true),ins,nullptr) && ins.length<=end-ip &&
                (windows_fastfail(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_RET ||
                 ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic));
        })) feedback=0;
    auto enqueue=[&](std::uint32_t ip,const State &state,bool backward=false) {
        const auto at=offset(ip);
        if (at>=positions.size()) { partial=true; return; }
        auto &id=partitioned && base_rva(state.regs)==unknown_rva ? uninitialized[at] : positions[at];
        if (id<0) {
            if (rejoined || points.size()>=65536) { partial=true; return; }
            id=static_cast<int>(points.size());
            points.emplace_back(state,ip,true);
            schedule(id);
        } else {
            auto &p=points[id];
            // Conflicting concrete bases must be resolved together by
            // the path walker. Do not keep the first arrival as a label.
            if (labels && base_rva(p.state.regs)!=base_rva(state.regs)) {
                partial=true;
                return;
            }
            if (!p.state.merge(state,backward ? p.revisits : 0,feedback,limits)) return;
            p.revisits+=backward;
            if (!p.queued) {
                p.queued=true;
                schedule(id);
            }
        }
    };
    State entry;
    const auto frame=closing ? Frame::read(image,start,end,jump) : Frame{};
    if ((local_writes || local_pairs) && (!closing || !frame.primary_frame || !frame.body || frame.bytes<32)) return {};
    bool saw_exit=false;
    unsigned exit_maximum=0;
    NarrowResults narrow;
    if (frame.body) entry.restoring=frame.begin==frame.body ? Frame::active : Frame::prologue;
    if (bounded) entry.regs[input->gpr].low_maximum=input->maximum;
    entry.sp=0;
    entry.exposed=false;
    enqueue(start,entry);
    CallProofs calls;
    if (facts) calls.shared=&facts->helpers;
    if (goal==Goal::Bound) {
        calls.reader=checked;
        // A shared proof covers every eligible subscript. Do not let
        // whichever load was queried first choose which private leaf
        // effects survive. No ABI fallback here.
        calls.all_selectors=facts && checked<0;
    }
    calls.pairs=goal==Goal::Field || closing;
    calls.local=local_pairs;
    calls.trial_pairs=goal==Goal::Field && !targets.empty();
    if (goal==Goal::SpillTrial) calls.trial=static_cast<int>(index);
    if (spill_labels) calls.witness=1u<<checked;
    // A direct helper can preserve the table register even before the
    // first dispatch. Never infer a new base from the return convention.
    if (closing) {
        for (const auto &[ip,t]:*known) if (t.loop) {
            if (t.loop->base<16) calls.loop_bases|=1u<<t.loop->base;
            if (t.loop->index<16) calls.selectors|=1u<<t.loop->index;
        }
    } else if (base_only) {
        if (goal==Goal::CarriedBase && base<16) calls.loop_bases=1u<<base;
    } else if (!returning) {
        calls.selectors=1u<<index;
        if (checked>=0 && checked<16) calls.selectors|=1u<<checked;
    }
    bool refused=false;
    NoReturnCalls exits(image);
    WalkSlots<std::uint32_t,bool,5> arms;
    struct Continuation { std::uint32_t ip; std::int32_t sp; };
    std::vector<Continuation> joins;
    auto require_join=[&](std::uint32_t join,std::int32_t sp=State::unknown) {
        if (!closing || join<start || join>=end) { partial=true; return; }
        if (const auto prior=std::ranges::find(joins,join,&Continuation::ip);prior!=joins.end()) {
            if (verified && prior->sp!=sp) partial=true;
            return;
        }
        if (rejoined || joins.size()>=64) { partial=true; return; }
        joins.push_back({join,sp});
    };
    auto local_fuel=SwitchFacts::Memo::Budget::limit(end-start);
    auto &fuel=budget ? budget->left : local_fuel;
    if (input) fuel=std::min(fuel,input->work);
    struct Charge {
        const SwitchInput *input;
        unsigned initial,&left;
        ~Charge() { if (input) input->take(initial-left); }
    } charge{input,fuel,fuel};
    // A restored tail transfer is not an exit proof for an active frame.
    std::array<std::vector<std::uint32_t>,2> tails;
    auto external=[&](std::int64_t target,bool restored) {
        // Changing which jump is queried can change when a first
        // external arm is checked. Do not reuse that fuel trace.
        if (snapshot && snapshot->unknown.size()<2) snapshot->external_prefix=true;
        if (probing || partial) return;
        if (verified || leaf) { partial=true; return; }
        auto &closed=tails[restored];
        if (std::find(closed.begin(),closed.end(),target)!=closed.end()) return;
        std::optional<std::uint32_t> join;
        if (!cold_path(image,exits,target,restored,join,start,fuel)) { partial=true; return; }
        if (join) require_join(*join);
        else if (closed.size()<32) closed.push_back(static_cast<std::uint32_t>(target));
    };
    for (std::size_t cursor=0;;) {
        if (cursor==work.size() && ready==UINT32_MAX) {
            if (rejoined || joins.empty()) break;
            // Cold returns and breakpoint continuations may only rejoin a
            // previously reachable boundary outside any table proof. Forget
            // all registers and stay on the same set of instruction starts.
            rejoined=true;
            for (const auto &[join,sp]:joins) {
                if (positions[join-start]<0 || (verified && points[positions[join-start]].state.sp!=sp)) return {};
                for (auto it=known->lower_bound(join);it!=known->end() && it->first-join<=switch_entry_window;++it)
                    if (join>it->second.proof_start) return {};
                State restart;
                if (verified) restart.sp=sp;
                enqueue(join,restart);
            }
            if (cursor==work.size() && ready==UINT32_MAX) break;
        }
        if (!fuel) return {};
        --fuel;
        if (closing && partial) return {};
        // A partial incoming graph cannot prove a field reload. A
        // second pass with candidate slots has its own closure rules.
        if (partial && goal==Goal::Field && targets.empty()) return {};
        auto current=ready;
        if (current!=UINT32_MAX) ready=UINT32_MAX;
        else if (by_address) {
            std::pop_heap(work.begin(),work.end(),later);
            current=work.back();
            work.pop_back();
        } else current=work[cursor++];
        auto &point=points[current];
        const auto ip=point.ip;
        const auto at=offset(ip);
        point.queued=false;
        if (!closing && !returning && ip==load) {
            const auto &s=point.state;
            // Merging may lose the base or weaken a bound, never recover it.
            const auto address=base_rva(s.regs);
            if (calls.reader>=0 && (s.compare.reg!=checked || s.compare.width<32 ||
                !(s.aliases(index)&(1u<<checked)))) return {};
            if (copied) {
                if (address==unknown_rva) continue;
                if (s.compare.reg!=checked || s.compare.width!=32 || !(s.aliases(index)&(1u<<checked)))
                    return {};
                if (spill_labels && (s.lower[index]>1 || s.values[index].count)) return {};
            }
            if (labels && address==unknown_rva) continue;
            if (address==unknown_rva || (!base_only && s.regs[index].maximum>=65536)) {
                // The first failed check is final for this load. On a
                // shared walk, keep propagating to other indexed reads.
                if (!snapshot || snapshot->external_prefix ||
                    (snapshot->reads.empty() && snapshot->unknown.empty())) return {};
                refused=true;
            }
            if (base_only) return SwitchBound{address,0,true};
            if (field_limit && s.regs[index].maximum>=field_limit) return {};
            if (goal==Goal::Probe || spill_labels)
                return SwitchBound{address,static_cast<std::uint32_t>(s.regs[index].maximum),true};
        }
        const bool local=ip>=start && ip<end;
        const auto stop=local ? end : regions.locate(ip).second;
        const auto bytes=local && code.size()>=end-start ? code.subspan(ip-start) : image.at(ip,true);
        if (stop<=ip) return {};
        const auto window=bytes.first(std::min<std::size_t>(stop-ip,bytes.size()));
        SwitchFacts::Workspace::Decoded scratch;
        const auto *decoded=instructions && local ? instructions->read(at,window) :
            intel_decoder().read_data_selected(window,scratch.ins,scratch.ops) ? &scratch : nullptr;
        if (!decoded) return {};
        const auto &ins=decoded->ins;
        const auto &ops=decoded->ops;
        const bool fastfail=windows_fastfail(ins,image.pe.subsystem);

        auto *marks=boundaries.data()+at;
        if (*marks==255) return {};
        if (!*marks) {
            if (std::any_of(marks+1,marks+ins.length,[](auto m){return m!=0;})) return {};
            *marks=ins.length;
            std::fill(marks+1,marks+ins.length,255);
            if (indices && ins.address_width==64) {
                for (unsigned i=0;i<ins.operand_count_visible;++i) {
                    const auto &v=ops[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.index<ZYDIS_REGISTER_RAX ||
                        v.mem.index>ZYDIS_REGISTER_R15) continue;
                    indices->accesses.push_back({ip,static_cast<unsigned>(v.mem.index-ZYDIS_REGISTER_RAX)});
                    break;
                }
            }
            if (snapshot) {
                // Record instruction identities only once. Read their
                // merged register facts after the worklist has drained.
                if (local && ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD && ins.address_width==64 &&
                    ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && ops[1].mem.scale==4) {
                    const auto sub=number(ops[1].mem.index),origin=number(ops[1].mem.base);
                    if (sub>=0 && sub<16 && origin>=0 && origin<16)
                        snapshot->reads.push_back({ip,static_cast<unsigned>(sub),static_cast<unsigned>(origin),
                                                   {}});
                } else if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR && !ins.raw.imm[0].is_relative &&
                           (!known || !known->contains(ip)))
                    snapshot->unknown.push_back(ip);
                else if (local && (fastfail || ins.meta.category==ZYDIS_CATEGORY_RET ||
                         ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)))
                    snapshot->exits.push_back(ip);
            }
        }
        const auto after=ip+ins.length;
        const auto cat=ins.meta.category;
        if (returning) {
            auto s=point.state;
            if (cat==ZYDIS_CATEGORY_RET) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_width!=64 || ins.operand_count_visible || s.regs[index].maximum>UINT16_MAX) return {};
                saw_exit=true;
                exit_maximum=std::max(exit_maximum,static_cast<unsigned>(s.regs[index].maximum));
                continue;
            }
            if (cat==ZYDIS_CATEGORY_CALL) {
                // No recursive summaries. The helper must define the
                // result again even if the nested callee might preserve it.
                const auto target=std::int64_t(after)+ins.raw.imm[0].value.s;
                if (leaf || !ins.raw.imm[0].is_relative || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_width!=64 || after>=stop || target<0 || target>=image.pe.image_size ||
                    (target>=start && target<end)) return {};
                enqueue(after,{});
                continue;
            }
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                // Include both arms. Do not rely on a comparison, a
                // caller-provided register value or an external tail.
                const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                if (!ins.raw.imm[0].is_relative || dest<start || dest>=end) return {};
                update(s,image,ip,ins,ops,calls);
                enqueue(static_cast<std::uint32_t>(dest),s,dest<=ip);
                if (cat==ZYDIS_CATEGORY_COND_BR) {
                    if (after>=stop) return {};
                    enqueue(after,s);
                }
                continue;
            }
            if (cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
                ins.mnemonic==ZYDIS_MNEMONIC_HLT) return {};
        }
        if (leaf) {
            if (cat==ZYDIS_CATEGORY_RET) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
            } else {
                if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_INTERRUPT ||
                    ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)) return {};
                for (unsigned i=0;i<ins.operand_count;++i)
                    if ((ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && number(ops[i])==number(ZYDIS_REGISTER_RSP))
                        return {};
            }
        }
        // A first, straight-line successor owns a fresh state. Construct
        // it directly from the predecessor and update it in place. Merges,
        // conditional edges and the indexed read retain the full path below.
        if (goal==Goal::Bound && ip!=load && local && after<stop && !rejoined &&
            (cat==ZYDIS_CATEGORY_DATAXFER || cat==ZYDIS_CATEGORY_BINARY || cat==ZYDIS_CATEGORY_LOGICAL ||
             cat==ZYDIS_CATEGORY_SHIFT || cat==ZYDIS_CATEGORY_CMOV || cat==ZYDIS_CATEGORY_SETCC) &&
            positions[at+ins.length]<0 && points.size()<65536 && points.size()<points.capacity()) {
            const auto id=static_cast<unsigned>(points.size());
            auto &successor=points.emplace_back(point.state,after,true);
            positions[at+ins.length]=static_cast<int>(id);
            update(successor.state,image,ip,ins,ops,calls);
            schedule(id);
            continue;
        }
        auto s=point.state;
        // Snapshot copies of the checked index *before* MOVSXD can
        // replace it. Only the straight-line dispatch may use them.
        if (!closing && ip==load && ordered && !targets.empty())
            s.selector=static_cast<std::uint16_t>(s.aliases(index));
        else if (closing && !verified && (ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD ||
                 (ins.mnemonic==ZYDIS_MNEMONIC_JMP && ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY))) {
            const auto table=known->lower_bound(ip);
            if (table!=known->end() && table->second.loop && table->second.loop->load==ip &&
                table->second.loop->index<16 && table->second.targets.size()<=256)
                s.selector=static_cast<std::uint16_t>(s.aliases(table->second.loop->index));
        }
        if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_CALL ||
            (cat==ZYDIS_CATEGORY_UNCOND_BR && ins.raw.imm[0].is_relative)) s.selector=0;
        const bool restored=frame.restored(s.restoring) && cat==ZYDIS_CATEGORY_UNCOND_BR;
        if (local_pairs && cat==ZYDIS_CATEGORY_RET &&
            (!frame.restored(s.restoring) || ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_width!=64 ||
             ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible)) return {};
        if (frame.body) s.restoring=frame.advance(s.restoring,ip,ins,ops);
        if (local_pairs && !s.restoring && cat!=ZYDIS_CATEGORY_RET) return {};
        // Recheck a possible in-body continuation without any incoming
        // fact. A new boundary or a return into the selector proof fails
        // require_join. The owner was also checked for exception handlers.
        if (verified) {
            if (s.sp==State::unknown || s.sp>0 || s.sp%8) return {};
            if (ins.mnemonic==ZYDIS_MNEMONIC_UD2 || ins.mnemonic==ZYDIS_MNEMONIC_INT3) {
                if (after<stop) require_join(after,s.sp);
                continue;
            }
            if (micro::opaque(ins) || (cat==ZYDIS_CATEGORY_RET && (s.sp || ins.operand_count_visible))) return {};
            // These writes have a dynamic footprint or an address carried
            // in a register operand. A displayed memory width is insufficient.
            if (cat==ZYDIS_CATEGORY_XSAVE || cat==ZYDIS_CATEGORY_XSAVEOPT || cat==ZYDIS_CATEGORY_MOVDIR ||
                cat==ZYDIS_CATEGORY_AMX_TILE || cat==ZYDIS_CATEGORY_SCATTER) return {};
            // A PUSH/RET, a stack pivot or a return-address store can
            // constitute another indirect branch past the entry guard.
            for (unsigned j=0;j<ins.operand_count;++j) {
                const auto &arg=ops[j];
                if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                // Only the implicit normal push is known to be below
                // the current stack. A store through a copied frame
                // pointer, or an implicit string store, may rewrite RET.
                if (j>=ins.operand_count_visible &&
                    (cat==ZYDIS_CATEGORY_CALL || ins.mnemonic==ZYDIS_MNEMONIC_PUSH)) continue;
                if (bit_string_index(ins,ops) || ins.address_width!=64 || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) ||
                    arg.mem.index!=ZYDIS_REGISTER_NONE || !arg.size) return {};
                if (arg.mem.base==ZYDIS_REGISTER_RIP) {
                    const auto at_image=std::int64_t(after)+arg.mem.disp.value;
                    if (at_image<0 || at_image+(arg.size+7)/8>image.pe.image_size) return {};
                    continue;
                }
                const auto at_slot=s.coordinate(arg.mem.base,arg.mem.disp.value);
                if (at_slot==State::unknown || (at_slot<8 && at_slot>-(int(arg.size)+7)/8)) return {};
            }
        }
        // The Windows user-mode fast-fail path has no continuation.
        // Keep the separate resume check for INT3 and reject other INTs.
        if (fastfail || cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET || ins.mnemonic==ZYDIS_MNEMONIC_HLT ||
            undefined_opcode(ins.mnemonic)) continue;
        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            if (!ins.raw.imm[0].is_relative) {
                if (snapshot && (!known || !known->contains(ip))) ++snapshot->visits;
                // For a single call, a fully restored external tail is
                // sufficient to separate local writes from its destination.
                // The target and the table coverage remain unresolved.
                if (local_writes && restored && !known->contains(ip)) {
                    const auto &target=ops[0];
                    if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.operand_count_visible!=1 ||
                        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || target.size!=64 ||
                        (ins.attributes&ZYDIS_ATTRIB_HAS_BND)) return {};
                    if (target.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        if (number(target)<0 || target.reg.value==ZYDIS_REGISTER_RSP) return {};
                    } else if (target.type!=ZYDIS_OPERAND_TYPE_MEMORY || target.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                               ins.address_width!=64 || target.mem.index!=ZYDIS_REGISTER_NONE ||
                               target.mem.base==ZYDIS_REGISTER_RSP || target.mem.base==ZYDIS_REGISTER_NONE ||
                               (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return {};
                    saw_exit=true;
                    continue;
                }
                // Constrain a surviving selector separately on every
                // slot. enqueue unions values at shared destinations.
                std::span<const std::uint32_t> rows;
                if (!closing && ip==jump && ordered) rows=targets;
                else if (closing) {
                    const auto table=known->find(ip);
                    if (table!=known->end() && table->second.loop) rows=table->second.targets;
                }
                const auto group=s.selector;
                s.selector=0;
                if (group && !rows.empty() && rows.size()<=256) {
                    if (rows.size()>fuel) return {};
                    fuel-=static_cast<unsigned>(rows.size());
                    for (unsigned i=0;i<rows.size();++i) {
                        auto arm=s;
                        if (!arm.select(group,i)) continue;
                        if (include(rows[i])) enqueue(rows[i],arm,rows[i]<=ip);
                        else external(rows[i],false);
                    }
                    continue;
                }
                auto arm=[&](std::uint32_t target,unsigned) {
                    if (include(target)) enqueue(target,s,target<=ip);
                    else external(target,false);
                };
                if (!closing && ip==jump) {
                    if (targets.size()>fuel) return {};
                    fuel-=static_cast<unsigned>(targets.size());
                    for (auto dest:targets) arm(dest,1);
                } else if (known) {
                    const auto it=known->find(ip);
                    if (it==known->end()) {
                        // Only record instructions that this walk reached.
                        // Never infer a preceding instruction from raw bytes.
                        if (missing && local && missing->empty()) {
                            missing->push_back(ip);
                            auto prior_end=ip-start;
                            while (prior_end && missing->size()<std::tuple_size_v<SwitchSequence>) {
                                auto pos=prior_end-1;
                                while (pos && boundaries[pos]==255) --pos;
                                if (boundaries[pos]!=prior_end-pos) break;
                                missing->push_back(start+pos);
                                prior_end=pos;
                            }
                            std::reverse(missing->begin(),missing->end());
                        }
                        partial=true;
                        continue;
                    }
                    const auto &table=it->second;
                    if (!closing && table.possible()) partial=true;
                    // For a byte-indexed prefix, also propagate through
                    // every remaining local edge. Those slots need not be
                    // members of this switch to affect a later bound.
                    const auto edges=(table.aliases.empty() ? table.targets.size() : table.aliases.size())+
                                      table.other_local.size();
                    if (edges>fuel) return {};
                    fuel-=static_cast<unsigned>(edges);
                    table.each_transfer(arm);
                    for (auto target:table.other_local) arm(target,1);
                } else partial=true;
                continue;
            }
            const auto &cmp=s.compare;
            if ((ins.mnemonic==ZYDIS_MNEMONIC_JZ || ins.mnemonic==ZYDIS_MNEMONIC_JNZ) &&
                cmp.reg>=0 && cmp.width>=32 && cmp.limit>1 && cmp.limit<=65536 &&
                !limits[cmp.reg] && s.regs[cmp.reg].upper(cmp.width)<cmp.limit)
                limits[cmp.reg]=static_cast<std::uint32_t>(cmp.limit-1);
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (include(dest)) {
                auto taken=s;
                update(taken,image,ip,ins,ops,calls);
                if (refine(taken,ins.mnemonic,true)) {
                    if (!closing) checked_entry(dest,s,taken);
                    else if (skips_guard(*known,static_cast<std::uint32_t>(dest))) return {};
                    enqueue(static_cast<std::uint32_t>(dest),taken,dest<=ip);
                }
            } else {
                auto taken=s;
                if (refine(taken,ins.mnemonic,true)) external(dest,restored);
            }
            if (cat==ZYDIS_CATEGORY_UNCOND_BR || !refine(s,ins.mnemonic,false)) continue;
            // JA default; JMP dispatch is the fall-through spelling of
            // JBE dispatch. Follow exactly one unconditional branch, with
            // no intervening operation that could change the selector.
            if (!closing && base==fixed_switch_base && after<stop && bytes.size()>ins.length &&
                (bytes[ins.length]==0xe9 || bytes[ins.length]==0xeb)) {
                ZydisDecodedInstruction relay;
                ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                if (intel_decoder().read(bytes.subspan(ins.length),relay,v) && relay.length<=stop-after &&
                    relay.mnemonic==ZYDIS_MNEMONIC_JMP && relay.raw.imm[0].is_relative)
                    checked_entry(std::int64_t(after)+relay.length+relay.raw.imm[0].value.s,
                                  points[positions[at]].state,s);
            }
        }
        if (verified && cat==ZYDIS_CATEGORY_CALL) {
            // Keep only the physical depth of a normal return. No
            // selector, frame contents, saved register or flags survive.
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 || after>=stop ||
                !(image.sysv_abi() ? sysv64_abi : win64_abi).call_frame(s.sp)) return {};
            if (ins.raw.imm[0].is_relative) {
                const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                if (!ins.raw.imm[0].value.s || dest<0 || dest>=image.pe.image_size ||
                    consumes_return(image,{ip,static_cast<std::uint32_t>(dest),ins.length,Flow::Call})) return {};
            }
            State restart;
            restart.sp=s.sp;
            enqueue(after,restart);
            continue;
        }
        if (cat==ZYDIS_CATEGORY_CALL) {
            std::optional<std::uint32_t> target;
            if (ins.raw.imm[0].is_relative) {
                const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
                if (dest>=0 && dest<image.pe.image_size) target=static_cast<std::uint32_t>(dest);
                // Recursion enters with a fresh stack, unknown arguments
                // and the original prologue. That state is already the
                // root. An interior call still adds an unknown entry.
                if ((dest>=start && dest<end) || (dest>=0 && dest<image.pe.image_size &&
                    !regions.pieces.empty() && regions.locate(static_cast<std::uint32_t>(dest)).second)) {
                    if (closing && skips_guard(*known,static_cast<std::uint32_t>(dest),true)) return {};
                    const bool recursive=dest==start && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                                         ins.operand_width==64;
                    if (bounded) {
                        // A fresh invocation is covered by the entry state
                        // only when the actual low argument stays inside it.
                        if (!recursive || (closing && !frame.body) ||
                            s.regs[input->gpr].low_maximum>input->maximum) return {};
                    } else if (!recursive || !frame.body) enqueue(static_cast<std::uint32_t>(dest),{});
                }
            }
            // A checked branch can bypass a separate failure arm that
            // ends immediately before the dispatch. Exclude its apparent
            // fall-through from this bound only when the callee has a
            // closed local graph. Preserve the listing and never use a
            // dynamic import alone to discard an in-body continuation.
            const auto enters_dispatch=[&](std::uint32_t read,unsigned reg) {
                if (after==read) return true;
                if (after>read || read>stop || read-after>15) return false;
                ZydisDecodedInstruction copy;
                ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                return intel_decoder().read(bytes.subspan(ins.length),copy,v) && copy.length==read-after &&
                    (copy.mnemonic==ZYDIS_MNEMONIC_MOV || copy.mnemonic==ZYDIS_MNEMONIC_MOVZX) &&
                    number(v[0])==static_cast<int>(reg) && v[0].size>=32 && number(v[1])>=0;
            };
            bool terminal=false;
            if (image.is_elf() && target) {
                bool adjacent=!closing && enters_dispatch(load,index);
                if (!adjacent && known) {
                    const auto it=known->lower_bound(after);
                    if (it!=known->end()) {
                        const auto &loop=it->second.loop;
                        adjacent=it->first==after || (loop && enters_dispatch(loop->load,loop->index));
                    }
                }
                if (adjacent) terminal=exits.ends_cold_arm(ip,*target);
            }
            if (terminal || exits.stops(ip,target) || (closing && !exit_sites.empty() &&
                std::ranges::binary_search(exit_sites,ip))) continue;
            if (closing && target && !image.is_elf() &&
                arms.get(*target,[&]{return exits.ends_switch_arm(*target);})) continue;
        }
        // The interrupt remains a separate diagnostic. A possible resume
        // inside this runtime row must also preserve the dispatch proof.
        if (ins.mnemonic==ZYDIS_MNEMONIC_INT3) {
            if (after<stop) require_join(after);
            continue;
        }
        if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM) return {};
        update(s,image,ip,ins,ops,calls);
        if (cat==ZYDIS_CATEGORY_CALL && after<stop && ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_width==64 && !image.sysv_abi() &&
            !image.go_code(ip)) {
            const auto target=std::int64_t(after)+ins.raw.imm[0].value.s;
            if (target>=0 && target<image.pe.image_size)
                narrow.apply(s,image,static_cast<std::uint32_t>(target),window.subspan(ins.length));
        }
        if (after<stop) enqueue(after,s);
        else if (returning) return {};
        else if (closing && (!final_nop || ip!=final_nop || after!=end ||
                             ins.mnemonic!=ZYDIS_MNEMONIC_NOP)) return {};
    }
    if (returning) {
        if (partial || !saw_exit) return {};
        return SwitchBound{0,exit_maximum};
    }
    if (closing) {
        if (local_writes && !saw_exit) return {};
        if (local_pairs && !calls.local->checked) return {};
        if (partial) return {};
        for (const auto &[ip,table]:*known) {
            if (!verified && !table.possible()) continue;
            const auto pos=offset(ip);
            if (pos>=positions.size() || positions[pos]<0) return {};
            if (table.checked_local_domain()) continue;
            if (!table.loop) return {};
            const auto &loop=*table.loop;
            const auto loc=offset(loop.load);
            if (loop.base>fixed_switch_base || loop.index>=16 || loc>=positions.size() || positions[loc]<0) return {};
            const auto &regs=points[positions[loc]].state.regs;
            if (loop.base!=fixed_switch_base && regs[loop.base].rva!=loop.address) return {};
            if (loop.origin_reg<16) {
                const auto add=offset(loop.sum);
                if (add>=positions.size() || positions[add]<0 ||
                    points[positions[add]].state.regs[loop.origin_reg].rva!=loop.origin) {
                    return {};
                }
            }
            // For entries before the local guard, read_switch has already
            // checked the selector (including guarded memory reloads).
            if (table.masked_extent && regs[loop.index].maximum>=table.masked_extent) {
                return {};
            }
            if ((verified || loop.header==loop.load || loop.copied) && regs[loop.index].maximum>=table.targets.size()) {
                return {};
            }
            if (loop.copied && table.remap_load) {
                // A bounded but unrelated index cannot stand in for the
                // checked selector. Check the dword copy before CDQE.
                const auto at=offset(loop.header);
                ZydisDecodedInstruction cmp;
                ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
                if (at>=positions.size() || positions[at]<0 ||
                    !intel_decoder().read(image.at(table.compare,true),cmp,args) ||
                    cmp.mnemonic!=ZYDIS_MNEMONIC_CMP || args[0].size!=32 || number(args[0])<0 ||
                    !(points[positions[at]].state.aliases(loop.index)&(1u<<number(args[0])))) return {};
            }
        }
        if (verified) *verified=std::move(boundaries);
        return SwitchBound{};
    }
    // Do not use the state at first discovery. A later predecessor
    // or loop back edge can widen the upper bound at the same load.
    if (indices) {
        if (partial || calls.used_trial) return {};
        for (auto &v:indices->accesses) {
            const auto &state=points[positions[offset(v.ip)]].state;
            const auto maximum=state.regs[v.reg].maximum;
            if (maximum<UINT32_MAX) v.maximum=static_cast<unsigned>(maximum);
        }
        return SwitchBound{};
    }
    if (copied) return {};
    const auto id=positions[offset(load)];
    auto result=[&](const State &state,unsigned reg,std::uint32_t table,std::uint32_t witness) {
        const auto limit=static_cast<std::uint32_t>(state.regs[reg].maximum);
        SwitchBound answer{table,limit,partial || calls.used_trial || goal==Goal::SpillTrial,witness};
        const auto &domain=state.values[reg];
        answer.dense=limit>0 && limit<=255 && !state.lower[reg] &&
            (!domain.count || (domain.count>0 ? domain.size()==limit+1 : domain.items[0]>limit));
        answer.guarded_nonzero=witness && limit>=2 && limit<=255 && state.lower[reg]==1 && !domain.count;
        const auto set=state.domain(reg);
        answer.sparse=set.count>0 && set.size()<limit+1;
        return answer;
    };
    if (snapshot && partial && snapshot->unknown.size()>1 && !snapshot->external_prefix &&
        (!known || !known->contains(jump)) && points.size()<65536) {
        // Each unresolved site leaves at least one other transfer
        // unresolved. The merged states apply to all primary reads.
        snapshot->finish();
        snapshot->remaining=fuel;
        for (auto &read:snapshot->reads) {
            const auto &state=points[positions[read.load-start]].state;
            const auto addr=state.regs[read.base].rva;
            if (state.regs[read.index].maximum>=65536 || addr==unknown_rva) continue;
            read.bound=result(state,read.index,addr,snapshot->witness(read));
        }
        snapshot->complete=true;
    }
    if (refused) return {};
    if (id<0 || positions[offset(jump)]<0) return {};
    const auto &regs=points[id].state.regs;
    const auto address=base_rva(regs);
    if (regs[index].maximum>=65536 || address==unknown_rva) return {};
    return result(points[id].state,index,address,taken_entry);
}

void NarrowResults::apply(SelectorRegisters &state,const Image &image,std::uint32_t target,std::span<const std::uint8_t> after) {
    if (after.empty()) return;
    const auto op=after.front();
    if (op!=0x3c && op!=0x80 && op!=0x66 && (op&0xf0)!=0x40) return;
    ZydisDecodedInstruction cmp;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(after,cmp,v) || cmp.mnemonic!=ZYDIS_MNEMONIC_CMP ||
        v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || number(v[0])<0 || high_byte(v[0].reg.value) ||
        (v[0].size!=8 && v[0].size!=16)) return;
    const auto reg=static_cast<unsigned>(number(v[0]));
    const auto limit=static_cast<unsigned>(mask(v[0].size));
    if (state.regs[reg].maximum<=limit || win64_nonvolatile_gpr(ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,reg))) return;
    const auto key=(std::uint64_t(target)<<4)|reg;
    auto &entry=slots.at(key);
    if (!entry.valid || entry.key!=key) {
        entry={key,UINT32_MAX,true};
        const auto fn=image.function_range(target);
        if ((fn && fn->first!=target) || image.go_code(target)) return;
        // A leaf may have no runtime row. Use the same small window as
        // a direct local call. The walk must stay inside it, never write
        // RSP and never call another function in that case.
        const auto size=fn ? fn->second-target :
            image.inferred_length(target,std::min<std::size_t>(256,image.at(target,true).size()));
        if (!size || size>2048 || size>image.pe.image_size-target ||
            !image.contiguous_code(target,size) || !image.readonly_section(target,size,true)) return;
        Query query{Goal::NarrowReturn,target,target,reg,fixed_switch_base,{}};
        if (auto result=walk_once(image,target,target+static_cast<std::uint32_t>(size),nullptr,query))
            entry.value=result->maximum;
    }
    // Preserve only the zero high bits. The caller must check the
    // range itself and recheck every path into the indexed read.
    if (entry.value<=limit && entry.value>=(v[1].imm.value.u&limit))
        state.regs[reg]={limit,unknown_rva,limit};
}


std::optional<SwitchBound> walk(const Image &image,std::uint32_t start,std::uint32_t end,
                                const Tables *known,const Query &query) {
    // A secondary FDE can begin with a trap and have several interior
    // entries. Start at its proved parent so all checks and bypasses
    // participate in the bound, even if the load precedes it on disk.
    if (image.is_elf() && query.goal!=Goal::Closure) {
        if (const auto main=primary_elf_frame(image,start,end)) {
            start=main->first;
            end=main->second;
        }
    }
    // Small dispatches retain their slot order so a surviving
    // selector can be constrained on each edge. Large tables only
    // require the set of distinct destinations.
    if (query.targets.size()<=256) return walk_once(image,start,end,known,query);
    std::vector<std::uint32_t> unique(query.targets.begin(),query.targets.end());
    std::sort(unique.begin(),unique.end());
    unique.erase(std::unique(unique.begin(),unique.end()),unique.end());
    auto merged=query;
    merged.targets=unique;
    merged.ordered=false;
    return walk_once(image,start,end,known,merged);
}

bool closed_tables(const Image &image,const Tables &tables,std::uint32_t first,std::uint32_t last,bool padded,
                   std::vector<std::uint32_t> *missing=nullptr,SwitchFacts::Workspace *scratch=nullptr,
                   std::span<const std::uint32_t> exits={},const SwitchInput *input=nullptr) {
    std::uint32_t jump=0;
    for (const auto &[ip,table]:tables) {
        if (!table.possible() || table.checked_local_domain()) continue;
        if (!table.loop) return false;
        jump=ip;
    }
    if (!jump) return false;
    auto fn=image.function_range(first);
    const bool framed=fn.has_value();
    if (!fn) fn=image.export_window(jump);
    if (!fn || first!=fn->first || (last>=fn->second &&
        !FunctionRegions{image,*fn,framed}.locate(last,true).second)) return false;
    Query query{Goal::Closure,first,jump,0,0,{}};
    query.missing=missing;
    query.exit_sites=exits;
    query.input=input;
    query.facts=scratch;
    if (padded) {
        // The enclosing extent still has a fall-through. An independently
        // checked NOP gap can only take it out of this local graph.
        ZydisDecodedInstruction last_ins;
        if (image.sysv_abi() || !intel_decoder().read(image.at(last,true),last_ins,nullptr) ||
            last_ins.mnemonic!=ZYDIS_MNEMONIC_NOP || last_ins.length!=fn->second-last ||
            !padded_runtime_exit(image,first,fn->second)) return false;
        query.final_nop=last;
    }
    return walk(image,first,fn->second,&tables,query).has_value();
}

bool nested_loop(const Image &image,Tables &tables,std::uint32_t start,std::uint32_t jump,
                 std::vector<std::uint32_t> &missing) {
    // Another dispatch may be reachable only through this loop's cases.
    // Keep every table private until a fresh walk proves the complete graph.
    // Bound the cumulative span re-examined while discovering siblings.
    if (missing.empty() || (image.symbols && !image.is_elf()) || image.go_code(start)) return false;
    const auto fn=image.function_range(jump);
    if (!fn || fn->first!=start || fn->second<=start || fn->second-start>65536) return false;
    auto eligible=[](const SwitchTable &t) {
        return !t.prefix && !t.roots_only && t.other_local.empty() && t.targets.size()<=1024;
    };
    if (!eligible(tables.begin()->second)) return false;
    const auto limit=std::min(16u,(256u*1024)/(fn->second-start));
    // All siblings refer to the same immutable bytes. Reuse decodes
    // and worklist storage, never a bound or a miss from another graph.
    SwitchFacts scratch{SwitchFacts::Scope::Scratch};
    while (!missing.empty() && tables.size()<limit) {
        auto next=read_switch(image,missing,start,fn->second,SwitchView::Closure,&tables,&scratch);
        if (!next || !eligible(*next)) return false;
        if (next->loop) next->partial_paths=true;
        else if (next->possible() || !next->otherwise) return false;
        tables.emplace(missing.back(),std::move(*next));
        // A case from any table could enter another after its guard.
        for (const auto &[ip,t]:tables) for (const auto target:t.targets) {
            if (target<start || target>=fn->second || skips_guard(tables,target)) return false;
        }
        missing.clear();
        if (closed_tables(image,tables,start,jump,false,tables.size()<limit ? &missing : nullptr,scratch.work.get()))
            return true;
    }
    return false;
}
} // namespace

bool verified_switch_body(const Image &image,std::uint32_t start,std::uint32_t end,const Tables &tables,
                          std::vector<std::uint8_t> &verified,unsigned &work) {
    if (tables.empty()) return false;
    const SwitchInput audit{UINT32_MAX,0,work};
    Query query{Goal::Closure,start,tables.rbegin()->first,0,0,{}};
    query.verified=&verified;
    query.input=&audit;
    return walk_once(image,start,end,&tables,query).has_value();
}

unsigned FrameIndices::maximum(const Image &image,std::uint32_t first,std::uint32_t end,
        std::uint32_t ip,unsigned reg,const Tables &known) {
    if (!tried) {
        tried=true;
        if (reg>=16 || ip<first || ip>=end || !image.readonly_section(first,end-first,true)) return UINT32_MAX;
        // One walk for every indexed use in this body, including
        // repeated loop visits. An open jump cannot bound an array.
        Query query{Goal::Bound,ip,ip,reg,fixed_switch_base,{}};
        query.indices=this;
        if (!walk_once(image,first,end,&known,query)) accesses.clear();
        std::ranges::sort(accesses,{},&Access::ip);
    }
    const auto it=std::ranges::lower_bound(accesses,ip,{},&Access::ip);
    return it!=accesses.end() && it->ip==ip && it->reg==reg ? it->maximum : UINT32_MAX;
}

bool closed_switch_loop(const Image &image,std::uint32_t start,std::uint32_t jump,SwitchTable &table,
                        SwitchFacts *facts) {
    const bool indexing=facts && facts->scope==SwitchFacts::Scope::Index;
    if (indexing && facts->work && facts->work->verified(start,jump,table)) return true;
    Tables tables;
    auto &root=tables.emplace(jump,std::move(table)).first->second;
    std::vector<std::uint32_t> missing;
    const bool closed=closed_tables(image,tables,start,jump,false,&missing) ||
                      nested_loop(image,tables,start,jump,missing);
    if (closed && indexing && tables.size()>1) {
        if (!facts->work) facts->work=std::make_unique<SwitchFacts::Workspace>();
        table=root;
        facts->work->joint_start=start;
        facts->work->joint=std::move(tables);
    } else table=std::move(root);
    return closed;
}

bool switch_call_writes(const Image &image,const std::map<std::uint32_t,SwitchTable> &tables,
                        std::string_view partial,std::uint32_t start,std::uint32_t end) {
    const bool pairs=partial=="table bounds proven on known paths only";
    if (image.sysv_abi() || image.is_elf() || (tables.empty() && partial!="unresolved indirect jump") ||
        (!pairs && partial!="unresolved indirect jump" &&
         partial!="unresolved indirect jump, table bounds proven on known paths only")) return false;
    for (const auto &[ip,table]:tables)
        if (table.prefix || table.roots_only || !table.other_local.empty() ||
            (table.possible() && !table.loop)) return false;
    // Without a dispatch table the entry identifies the same primary
    // frame. Every unlisted jump must then be a restored tail.
    Query query{Goal::Closure,start,tables.empty() ? start : tables.begin()->first,0,0,{}};
    if (pairs) {
        LocalSpills spills;
        query.local_pairs=&spills;
        return walk_once(image,start,end,&tables,query).has_value();
    }
    query.local_writes=true;
    return walk(image,start,end,&tables,query).has_value();
}

SwitchFacts::SwitchFacts(Scope s) : scope(s) {}
SwitchFacts::~SwitchFacts()=default;

void SwitchFacts::adding(const SwitchTable &table) {
    // A sibling normally changes the graph. Already visited terminal
    // instructions add no outgoing state to a still-partial walk.
    if (!table.partial_paths || !table.other_local.empty() || !exits_only(table.targets)) {
        clear_walk();
    } else {
        const auto rows=static_cast<unsigned>(table.targets.size());
        work->summary.extend(rows);
    }
    ++version;
}

void SwitchFacts::clear_walk() {
    if (work) work->summary.clear();
}

bool SwitchFacts::exits_only(std::span<const std::uint32_t> targets) const {
    if (!work || !work->summary.complete || targets.size()>256) return false;
    const auto &exits=work->summary.exits;
    return std::all_of(targets.begin(),targets.end(),[&](auto ip) {
        return std::find(exits.begin(),exits.end(),ip)!=exits.end();
    });
}

void SwitchFacts::Workspace::Snapshot::constrain(const Image &image,std::uint32_t ip,
                                                   const SelectorRegisters &before,const SelectorRegisters &after) {
    unsigned narrowed=0;
    for (unsigned i=0;i<after.regs.size();++i)
        if (after.regs[i].maximum<before.regs[i].maximum) narrowed|=1u<<i;
    if (narrowed) guards.push_back({ip,narrowed});
    if (after.compare.width!=8) return;
    ZydisDecodedInstruction mov;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!intel_decoder().read(image.at(ip,true),mov,args) || mov.mnemonic!=ZYDIS_MNEMONIC_MOVZX ||
        mov.length>UINT32_MAX-ip || number(args[0])<0) return;
    const auto dst=static_cast<unsigned>(number(args[0]));
    if (copied_bound(image,ip,ip+mov.length,dst,before,after))
        copies.push_back({ip+mov.length,dst,ip});
}

bool SwitchFacts::Workspace::lookup(std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,
                                    unsigned rows,Memo::Budget &budget,std::optional<SwitchBound> &result) const {
    const auto replay=summary.debit(rows);
    if (!summary.complete || replay>summary.remaining ||
        std::find(summary.unknown.begin(),summary.unknown.end(),jump)==summary.unknown.end()) return false;
    const auto hit=std::ranges::find_if(summary.reads,[&](const Read &r) {
        return r.load==load && r.index==index && r.base==base;
    });
    if (hit==summary.reads.end()) return false;
    budget.left=summary.remaining-replay;
    result=hit->bound;
    return true;
}

std::optional<std::uint32_t> switch_base(const Image &image,std::uint32_t start,std::uint32_t end,
                                        std::uint32_t load,unsigned base,const Tables *known,bool through_helpers,
                                        const SwitchInput *input) {
    Query query{through_helpers ? Goal::CarriedBase : Goal::Base,load,load,0,base,{}};
    query.input=input;
    if (const auto probe=walk(image,start,end,known,query))
        return probe->base;
    return {};
}

bool possible_spill_loop(const Image &image,std::uint32_t start,std::uint32_t end,std::uint32_t jump,
                         const SwitchTable &table,const Tables *known) {
    if (!table.loop || table.targets.empty() || table.targets.size()>256 ||
        image.is_elf() || end<=start || end-start>16384) return false;
    const auto &loop=*table.loop;
    const auto trial=walk_once(image,start,end,known,
        {Goal::SpillTrial,loop.load,jump,loop.index,loop.base,table.targets});
    return trial && trial->base==loop.address && trial->maximum<table.targets.size();
}

std::optional<SwitchBound> label_bound(const Image &image,std::uint32_t start,std::uint32_t end,
        std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,
        std::span<const std::uint32_t> targets,const Tables *known,int spilled) {
    if (end-start>16384 || base>=16 || targets.size()>256) return {};
    if (spilled>=0) {
        if (spilled>=16 || !targets.empty() || image.go_code(jump)) return {};
        return walk_once(image,start,end,known,
            {Goal::SpillLabels,load,jump,index,base,{},true,spilled});
    }
    auto bound=walk_once(image,start,end,known,
        {Goal::Labels,load,jump,index,base,targets});
    if (!bound || bound->partial || !bound->dense || bound->taken_entry!=load ||
        bound->maximum<2 || bound->maximum>=255 || (!targets.empty() && bound->maximum+1!=targets.size())) return {};
    return bound;
}

std::optional<SwitchBound> switch_bound(const Image &image,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,std::span<const std::uint32_t> targets,
    const Tables *known,bool probe,int checked,SwitchFacts *facts,unsigned field_limit) {
    Query query{probe ? Goal::Probe : Goal::Bound,load,jump,index,base,targets};
    if (facts) query.input=facts->input;
    if (field_limit) {
        query.goal=Goal::Field;
        query.field_limit=field_limit;
        // Private stack and memory facts are not interchangeable with
        // ordinary bounds. Reuse only immutable instruction decodes and
        // scratch capacity. The merge state starts empty on every walk.
        if (facts && !image.is_elf()) {
            if (!facts->work) facts->work=std::make_unique<SwitchFacts::Workspace>();
            query.facts=facts->work.get();
        }
        return walk_once(image,start,end,known,query);
    }
    if (checked>=0) {
        if (checked>=16 || base>=16 || end-start>16*1024) return {};
        query.checked=checked;
        if (!probe) return walk_once(image,start,end,known,query);
        if (!targets.empty()) return {};
        // Use only direct predecessors here, independent of other proposed
        // tables. The caller must keep the result provisional.
        return walk_once(image,start,end,nullptr,query);
    }
    // In ELF an adjacent cold call or a secondary FDE may depend on the
    // queried load itself. Share only single-range, register-based walks.
    if (facts && !probe && !image.is_elf() && base<16) {
        if (!facts->work) facts->work=std::make_unique<SwitchFacts::Workspace>();
        query.facts=facts->work.get();
        if (query.input || facts->scope==SwitchFacts::Scope::Scratch)
            return walk(image,start,end,known,query);
        query.capture=true;
        SwitchFacts::Memo::Budget budget(end-start);
        query.budget=&budget;
        if ((!known || !known->contains(jump)) && facts->exits_only(targets)) {
            std::optional<SwitchBound> hit;
            if (query.facts->lookup(load,jump,index,base,static_cast<unsigned>(targets.size()),budget,hit))
                return hit;
        }
        if (targets.empty() && (!known || facts->version)) {
            const SwitchFacts::Memo::Key key{known ? facts->version : 0,start,end,load,jump,index,base};
            facts->prepare_memo();
            std::optional<SwitchBound> result;
            if (facts->memo->lookup(key,budget,result)) return result;
            facts->clear_walk();
            result=walk(image,start,end,known,query);
            facts->memo->store(key,budget,result);
            return result;
        }
        if (targets.empty()) facts->clear_walk();
    }
    return walk(image,start,end,known,query);
}

bool switch_coverage(const Image &image,Tables &tables,std::string &partial,
                     std::uint32_t first,std::uint32_t last,std::span<const std::uint32_t> exits,
                     const SwitchInput *input) {
    if (has_stack_dispatch(tables)) {
        if (!partial.empty()) partial+=", ";
        partial+="unresolved indirect jump: initial XOR slots, frame, base and mask stability unverified";
        return false;
    }
    const bool clean=partial.empty();
    const bool padded=partial=="extent ends at fall-through";
    if ((partial.empty() || partial=="interrupt transfer" || padded) &&
        closed_tables(image,tables,first,last,padded,nullptr,nullptr,exits,input)) {
        // A bounded pointer run can be complete for local predecessors
        // without proving which indices are valid source cases. The
        // joint walk rechecked the base and mask at every table read.
        for (auto &[ip,table]:tables) {
            if (table.prefix && table.loop && table.masked_extent && !table.roots_only &&
                table.pointer_slots && table.pointer_slots<table.masked_extent)
                table.local_complete=true;
        }
        // Other conditional prefixes cannot close the graph.
        const bool subset=std::any_of(tables.begin(),tables.end(),[](const auto &entry) {
            return entry.second.prefix && !entry.second.checked_local_domain();
        });
        for (auto &[ip,table]:tables) {
            if (table.prefix) {
                if (table.loop) table.alternate_entry=0;
                continue;
            }
            if (subset) continue;
            table.alternate_entry=0;
            table.partial_paths=false;
        }
    }
    bool unknown=false,prefix=false;
    for (const auto &[ip,table]:tables) {
        if (table.alternate_entry) {
            if (!partial.empty()) partial+=", ";
            partial+="unresolved indirect jump on alternate entry +0x"+hex_rva(table.alternate_entry)+
                     " (jump +0x"+hex_rva(ip)+", "+std::to_string(table.distinct_targets)+" known targets)";
            return false;
        }
        prefix|=table.prefix;
        unknown|=table.partial_paths && !table.prefix;
    }
    if (prefix) {
        if (!partial.empty()) partial+=", ";
        partial+="known table slots only, selector range unproven";
    }
    if (unknown) {
        if (!partial.empty()) partial+=", ";
        partial+="table bounds proven on known paths only";
    }
    return clean && (prefix || unknown);
}

bool input_switch_local(const SwitchTable &table,std::uint32_t start,std::uint32_t end,bool nested) {
    if ((table.possible() && (nested || !table.loop)) || table.prefix || table.roots_only ||
        !table.other_local.empty() || table.targets.empty() || table.distinct_targets>256) return false;
    bool local=true;
    table.each_transfer([&](std::uint32_t pc,unsigned){local&=pc>=start && pc<end;});
    return local;
}

bool close_input_switches(const Image &image,std::map<std::uint32_t,SwitchTable> &tables,
                          std::uint32_t start,bool nested) {
    const auto pending=[](const auto &it){return it.second.possible();};
    if (std::ranges::none_of(tables,pending)) return true;
    if (nested) return false;
    std::string partial;
    switch_coverage(image,tables,partial,start,tables.rbegin()->first);
    return std::ranges::none_of(tables,pending);
}
} // namespace dfa::native
