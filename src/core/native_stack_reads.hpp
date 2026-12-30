#pragma once
#include "native_call_inputs.hpp"
#include "Zydis.h"
#include <bit>
#include <memory>
#include <string>

namespace dfa::native {
// Exact, unchanged pointers loaded from read-only non-delay IAT slots.
// Shared by the primary ABI walk and the separate entry-use audit. A
// slot identifies its owner in the loaded image, never an arbitrary VA.
struct WinImportRegisters {
    std::array<std::uint32_t,16> slots{};
    unsigned live=0;
    bool operator==(const WinImportRegisters &) const = default;
    void merge(const WinImportRegisters &);
    void step(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &,const ZydisDecodedOperand *);
    std::string name(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &,
                     const ZydisDecodedOperand &) const;
    void call(bool fixed);
};
struct WinReadLinks;
struct WinRegisterUse;
// Independently verifiable pre-write uses, indexed by physical
// position. The bitmaps describe bytes for integers and stack slots,
// 32-bit lanes for the low part of each scalar vector argument.
struct WinEntryReads {
    std::array<std::uint8_t,4> gpr{},xmm{};
    // The first use may copy all four lanes even when only one
    // scalar is ultimately consumed. Numeric precision needs its
    // own evidence, separate from either of the two read masks.
    std::array<std::uint8_t,4> consumed{},numeric{};
    // IEEE exponent checks on exact low-lane bit copies, by width.
    // Never sufficient to assign a scalar type without the caller.
    std::array<std::uint8_t,4> exponent{};
    std::uint8_t closed_classifier=0;
    WinStackWidths bytes{};
    // Lanes consumed after register transports. They may refine an
    // oversized load only in a closed walk with no address escape.
    WinStackWidths needed{};
    // Bytes read before possible aliasing whose values reach a local
    // arithmetic, comparison or address use before a call. Forwarding
    // and saving alone never establish an independent consumer.
    WinStackWidths local_stack{};
    // Exact aligned integer loads before an untrusted write or call.
    // A load alone is never evidence for the last position.
    WinStackWidths initial{};
    // Physical reads include transports. This mask counts the
    // incoming GPR bytes that reach a real consumer as well.
    std::array<std::uint8_t,4> demanded{};
    // Direct GPR dereference at offset zero before a write or call
    // can change the pointee. Only for a checked by-address relay.
    std::array<std::uint8_t,4> pointed_bits{};
    // A direct memory load from the untouched first GPR. Unlike
    // pointed_bits, a field displacement is allowed. No byte width of
    // the pointee can be inferred from this witness.
    bool first_load=false;
    // A full original argument stored through a different argument,
    // directly or after one intact relay into a verified helper.
    std::uint8_t stored_inputs=0;
    // Includes partial, conditional and implicit writes. A nominal
    // nonvolatile designation cannot cancel a physical write.
    std::uint16_t written_gpr=0;
    // A saved home value reloaded into the same position in a
    // freshly populated outgoing bank. Still a transport, not a
    // consumer. Keep it separate from arithmetic / address reads.
    std::array<std::uint8_t,4> restored{},routed{};
    bool escaped=false;
    bool local_escape=false,nonhome_escape=false;
    // A selected relay reached a single full-width integer operand
    // in an entry block. A union of partial reads is not a witness.
    bool relay_operand=false;
    // An arithmetic use gives a scalar interpretation. A bit copy
    // alone has no numeric type.
    std::uint16_t floating=0;
    // Typed low lanes loaded from these physical stack slots and
    // consumed after one or more moves, for direct relays only.
    std::uint32_t scalar_slots=0;
    std::uint16_t scalar_conflict=0;
    std::uint8_t typed=0;
    bool complete=false,normal=false,scalar_result=false,conflict=false;
    // The sole open boundary is an ordinary fixed import followed
    // by alignment. This is never an exit or an absence proof.
    bool padded_import=false;
    // A closed leaf dereferences the intact first register. Use
    // only with a matching concrete address in the caller.
    bool pointer_leaf=false;
    // Every normal exit has its own full accumulator value. Even
    // this does not exclude a pass-through XMM0 without a matching
    // accumulator use at the precise caller, with no vector use.
    bool integer_exits=false,touches_xmm0=false;
    bool vector_operand=false;
    // Before each potential relay the receiver was replaced by a
    // whole pointer load rooted at RIP. A single direct result call
    // with the same evidence in RAX can also reach every normal exit.
    bool image_receiver=false;
    // Interior stack words dereferenced together on a verified table
    // path. For matching physical stores only, never for a prototype.
    std::uint16_t table_addresses=0;
    std::uint32_t return_call=0;
    bool local_receiver() const {
        return image_receiver && !scalar_result && !(through&1) && integer_exits && !return_lanes;
    }
    // A low status byte can corroborate TEST AL only. The remaining
    // bytes never become evidence for an EAX or RAX consumer.
    std::uint8_t status_bytes=0;
    // A return instruction immediately after an independent, full
    // return-register definition, with no runtime function record.
    bool unframed_return=false;
    // Every normal exit returns the value (including null) from a
    // verified allocator. No lifetime or ownership claim is implied.
    bool allocator_result=false;
    bool terminated=false;
    // Incoming RCX/RDX written before use and returned in RAX on
    // every normal path. An incidental pointer return is not enough.
    std::uint8_t returned_storage=0;
    // Additional vetoes for *displaying* a possible return buffer.
    // Do not change the conservative physical-only ABI classification.
    std::uint8_t buffer_exclusions=0;
    bool independent_return=false;
    // A normal path tests the original receiver, then returns with
    // the entry accumulator untouched and no outgoing memory write.
    // Only a matched stack submission may use this storage veto.
    bool tested_receiver_exit=false;
    // Original values still in argument locations on entry to a
    // nested call. They may be forwarded even without a local read.
    std::uint8_t through=0,prior_contents=0,modified=0;
    bool self_call=false,indexed=false;
    // Complete physical register inspection only. Never authorizes
    // a width, count, or absence of stack inputs for this function.
    bool registers_only=false;
    bool table_body=false;
    std::uint8_t saved_home=0;
    // Present only when all self edges independently re-establish
    // this same contiguous bank. A scalar reduction also needs a
    // corresponding result consumer at the outer call.
    std::array<std::uint8_t,4> self_inputs{};
    std::uint8_t self_scalar=0;
    // No read, write or address dependency on a reachable instruction.
    // GPRs are in the low nibble, XMM0..3 in the high nibble. Only a
    // complete leaf or a checked scalar recurrence can publish this.
    std::uint8_t untouched=0;
    std::uint8_t untraced=0,downstream=0;
    std::uint16_t return_lanes=0;
    std::uint8_t return_kinds=0;
    // An unchanged XMM1..3 reaching XMM0 on one arm and an actual
    // same-precision scalar computation on another. The caller must
    // still produce a fresh scalar of that precision.
    unsigned returned_scalar(unsigned ordinal) const;
    std::shared_ptr<const WinReadLinks> links;

    // A physical width is a contiguous power-of-two low-byte prefix.
    // A mask with holes can describe reads within an already established
    // nominal argument, but cannot prove a complete physical setter.
    static unsigned physical_width(unsigned bytes) {
        if (!bytes || (bytes&(bytes+1u))) return 0;
        const auto length=std::bit_width(bytes);
        return std::has_single_bit(unsigned(length)) ? 8u*length : 0;
    }
    WinRegisterUse register_inputs(const Image &,std::uint32_t target,const CallInputs &) const;
    bool corroborate(WinStackUse &) const;
    bool observed_positions(const WinStackUse &,unsigned must_use,bool exact_integer=false,
                            unsigned checked_scalar=0) const;
};

inline constexpr unsigned win64_read_limit=2048;
inline constexpr unsigned win64_helper_limit=192;
inline constexpr unsigned win64_relay_limit=512;

// A bounded refinement of one call only. All selected literal
// registers must be complete, including their upper dwords.
struct WinPathInputs {
    std::array<std::uint64_t,4> values{};
    unsigned mask=0;
    bool operator==(const WinPathInputs &) const = default;
};
WinEntryReads win64_path_reads(const Image &,std::uint32_t target,unsigned &work,const WinPathInputs &);
// Complete a private graph and walk all verified arms using the same
// entry-transfer rules. A literal bound belongs only to this caller.
WinEntryReads win64_table_reads(const Image &,std::uint32_t target,unsigned &work,
                                const WinPathInputs &bounds={});
struct FunctionCode;
std::uint8_t win64_residual_inputs(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &,
                                   const ZydisDecodedOperand *,std::uint8_t pending);
WinEntryReads win64_stack_reads(const Image &,std::uint32_t target,unsigned &work,
                               const FunctionCode *owner=nullptr,std::uint8_t relay=0);
// Verify byte extents, not just argument slots, across direct calls and tails.
enum class WinExtent : std::uint8_t { Open, Bounded, Assumed };
// Concrete frame pointers at one caller, in bytes above its current
// stack pointer. The admissible interval excludes all disputed saves.
struct WinFrameInputs {
    unsigned first,limit;
    std::array<unsigned,4+WinStackWidths{}.size()> offsets{};
    // Only complete low words delivered on every incoming path.
    // Excluded from context-independent entry facts.
    std::array<std::uint32_t,WinStackWidths{}.size()> words{};
    unsigned word_mask=0;
    std::uint64_t frame_addresses=0;
    bool object_bytes(int at,unsigned bytes) const;
};
WinExtent win64_stack_extent(const Image &,std::uint32_t target,unsigned slots,unsigned &work,
                             const WinFrameInputs &);
struct FunctionCFG;
unsigned win64_format_read(const Image &,std::uint32_t target,unsigned slot,const FunctionCFG &,
                           std::uint32_t entry,std::uint32_t site,unsigned &work);
WinEntryReads win64_unframed_return(const Image &,std::uint32_t target,unsigned &work);
// Resolve only direct forwarding edges needed by a register-only
// question. The original cache never contains transitive evidence.
void win64_forwarded_reads(const Image &,WinEntryReads &,unsigned &work,bool check_void=false);
bool win64_scalar_relay(const Image &,const WinEntryReads &,WinStackUse &,unsigned &work);
// Only prove consumption of missing integer bytes. No inference
// of count or stack width from the register transport itself.
void win64_check_suffix(const Image &,std::uint32_t target,CallInputs &);
// Physical requires the matching one-bit relay request above. It
// records positive reads only, never a closed downstream signature.
// Observed projects only actual byte consumers across direct edges.
// It cannot close a return, rule out another argument or certify a relay.
enum class WinConsumer { Closed, FirstLoad, Physical, Observed };
void win64_integer_consumers(const Image &,WinEntryReads &,unsigned required,unsigned &work,
                             WinConsumer mode=WinConsumer::Closed);
bool win64_addressed_reads(const Image &,WinEntryReads &,const WinStackWidths &,unsigned &work,
                           unsigned relay=0);
struct WinResultUse {
    bool observed=false,integer=false;
};
WinResultUse win64_result_use(const Image &,const FunctionCode &,std::uint32_t call,unsigned &work);
bool win64_empty_at_owner(const Image &,std::uint32_t owner,const WinEntryReads &,bool integer,unsigned &work);
bool win64_empty_chain(const Image &,std::uint32_t owner,const WinEntryReads &,bool integer,unsigned &work,
                       const FunctionCode *code=nullptr,std::uint32_t next=0);
// owner is the outer caller. The low nibble identifies GPRs, the
// high nibble XMM ordinals in the callee's entry bank. This excludes
// consumers only, and never proves a caller assignment or a count.
bool win64_no_receiver(const Image &,std::uint32_t owner,const WinEntryReads &,bool repeated,unsigned &work);
bool win64_unused_bank(const Image &,std::uint32_t owner,const WinEntryReads &,
                       std::uint8_t mask,unsigned &work,bool scalar_caller=false);
WinEntryReads cached_stack_reads(const Image &,std::uint32_t target,unsigned &work);
} // namespace dfa::native
