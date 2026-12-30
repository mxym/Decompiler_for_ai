#pragma once
#include <array>
#include <cstdint>
#include <optional>
#include <string_view>

namespace dfa::native {
struct Image;
using WinStackWidths=std::array<std::uint8_t,16>;

// An anonymous direct target with no unwind row. This is only a
// search window. A consumer must still close every local control edge.
unsigned win64_leaf_window(const Image &,std::uint32_t target,unsigned &work);

// The caller's allocation needs separate evidence. The page-touching
// variant can write beyond the return address and two register saves.
bool verified_probe_body(const Image &image,std::uint32_t target,bool *saves_only=nullptr);
// One final PUSH RAX can reserve eight bytes without making RAX
// an ABI input. The actual saves and unwind row must agree.
bool verified_push_allocation(const Image &,std::uint32_t begin,std::uint32_t end,std::uint32_t next,int sp);
// A returned unsigned page walk also bounds the following SUB RSP,RAX.
bool verified_stack_descent(const Image &image,std::uint32_t target);
// Verify both the caller's fixed allocation and the helper's register
// effects. This does not establish a general memory or flags contract.
bool preserved_probe_call(const Image &image,std::uint32_t ip,std::uint32_t target,unsigned length);

// A possible layout is not a signature. Keep the original partial
// observations alongside it until the physical caller has been checked.
// An open layout needs corroboration by callers or a verified local
// frame and an independent setup at this particular instruction.
struct WinCallTrial {
    std::array<std::uint8_t,4> bits{};
    WinStackWidths stack{};
    std::uint8_t vectors=0,required=0,typed_setup=0;
    bool peers=false,recursive=false;
    // A verified local setup is mandatory. Other callers cannot
    // certify this observation or change an ABI result convention.
    bool site_only=false;
    // Explicitly re-routed incoming values (including an addressed
    // copy of a register). Each must also arrive at this call.
    std::uint8_t relayed=0;
    // A named, fully observed lifetime operation may be reached
    // through an ABI-preserving wrapper without any register moves.
    std::uint8_t forwardable=0;
    // Interior stack positions supplied by a caller rather than read
    // at the target. A second caller must agree on each write width.
    std::uint16_t holes=0;
    // An independent, full preparation was already verified in the
    // current owner. A matching projection must come from another.
    bool projected=false;
    // All four integer inputs and the concrete stack widths have
    // direct machine consumers. A second owner must agree without
    // lending a setter to this owner or to a missing stack slot.
    enum class Bank : std::uint8_t { Unknown, Consumed, FirstLoad } bank=Bank::Unknown;
    bool consumed_bank() const {return bank!=Bank::Unknown;}
    // The owner proved this particular site's next stack write to be
    // a register save. It cannot witness its own extent, and the same
    // spelling at any other site remains competing evidence.
    std::uint32_t saved_site=0;
    // For a stack proof needing two other bodies. Inspect all sites
    // in this owner for contradictory extents, but count none as peers.
    std::uint32_t excluded_owner=0;
    bool open() const {return peers || site_only;}
    bool operator==(const WinCallTrial &) const = default;
    explicit operator bool() const {return bits[0]!=0;}
};

// A read of the caller's stack is useful even if the function's
// prototype cannot be closed. Zeroes are gaps, not implicit qwords.
// This never authorizes folding a call or picking a return convention.
// Only the physical call-site check may consume it.
struct WinStackUse {
    std::array<std::uint8_t,4> bits{};
    WinStackWidths stack{};
    std::uint16_t floating=0;
    std::uint8_t count=0,vectors=0,untyped=0,relayed=0;
    // The callee may have additional uses, or a def-use conflict needs
    // independent resolution before its reads can be used at all.
    bool open=false,recheck=false,check_return=false;
    // A compatible symbol can constrain a gap but cannot supply its
    // value. Such positions need actual assignments at this call.
    bool declared=false;
    std::uint8_t setters=0;
    std::uint16_t gaps=0,dword_records=0;
    // A stopped entry walk can request a second projection. This
    // marker itself contains no evidence of an outgoing stack slot.
    bool discover=false;
    // A pointer written by the callee may be its return storage.
    // Its physical input survives, its source-level ordinal does not.
    bool physical=false;
    explicit operator bool() const {return count!=0 || discover;}
};

// Scalar input locations at a particular target. Unencoded widths are
// physical observations. A corroborated declaration can require more
// bits at the call. A zero width denotes a gap in the observations.
struct CallInputs {
    std::array<unsigned,6> bits{};
    // Contiguous incoming Win64 scalars after the register bank. These
    // are widths, not values. Check the matching stores at every caller.
    WinStackWidths stack{};
    // A named narrow integer may actually be passed in a dword. Keep
    // the physical width for validation until the value is known.
    WinStackWidths promoted_stack{};
    // Win64 uses a single ordinal for the GPR and XMM banks. A set
    // bit selects the low scalar in XMM<i> instead of the GPR at i.
    std::uint8_t vectors=0;
    // A declaration or a numeric consumer establishes the scalar type
    // of an already checked Win64 stack argument.
    std::uint16_t stack_floating=0;
    unsigned count=0;
    // The selected width needs a reaching definition when the callee's
    // machine read and the declared width differ or a slot was unread.
    unsigned required=0;
    // System V dword prefix or full Win64 integer reads with an
    // ambiguous result pointer or open relay. Physical evidence only.
    unsigned entry_reads=0;
    // An unfinished frontier can carry further integer inputs.
    unsigned unresolved=0;
    bool resolved=false;
    // A validated linkage name describes the full supported ABI layout.
    bool encoded=false;
    // The physical prefix matches an encoding. Check the actual call
    // for evidence of additional GPR, vector, or outgoing stack inputs.
    bool corroborate=false;
    // The encoding also permits a different number of logical inputs.
    bool alternatives=false;
    // The caller must verify all outgoing stack and vector locations.
    bool bounded_body=false;
    // A complete Win64 body did not use the incoming stack argument area.
    // A caller still needs independent evidence for a private spill.
    bool closed_stack=false;
    // A suffix of untouched Win64 registers only reaches an opaque call.
    // The prefix still needs independent evidence at this particular site.
    bool caller_trial=false;
    // A terminal path with no live entry arguments still requires
    // the caller to rule out any explicit preparation.
    bool empty_trial=false;
    // An open transfer can receive original XMM lanes even after
    // the whole GPR bank is overwritten. Require an independent
    // entry audit before using this zero-input trial.
    bool audit_empty_vectors=false;
    // An anonymous ordinary leaf with no externally visible effect
    // can simply be an eliminated method. A partial update of the
    // incoming RAX does not remove this ambiguity.
    bool ambiguous_empty=false;
    // At an otherwise empty entry, the low return byte does not
    // retain an incoming register on any ordinary exit. Only useful
    // if the caller actually consumes the result.
    bool fresh_result=false;
    WinCallTrial trial{};
    // Only untouched arguments might escape to another routine. A
    // reset here and matching independent callers are still required.
    bool empty_peers=false;
    // A qualified void list can still have an implicit object.
    // Repeated callers alone cannot certify a hidden receiver.
    bool receiver_trial=false;
    WinStackUse stack_use{};
    // An ordinary four-position Win64 layout cannot describe a live
    // read of XMM4 or XMM5. Do not retry with a shorter physical prefix.
    bool unsupported_vectors=false;
    // A callee may write these bytes before their only apparent entry read.
    bool stack_conflict=false;
    // A computed exit may hide unvisited code that consumes more inputs.
    bool open_dispatch=false;
    // Ordinals moved to a child whose own transfer was cut short.
    // Consistent caller setups alone cannot certify these copies.
    std::uint8_t deferred_moves=0;
    // Bits 0 and 1 record XMM4 and XMM5 stores into the matching,
    // already consumed argument slots. These are visible side effects.
    std::uint8_t reused_slot_vectors=0;
};

struct EncodedInputs {
    std::array<unsigned,4+WinStackWidths{}.size()> bits{};
    unsigned count=0;
    unsigned floating=0;
    bool extended_win64() const { return count>4 || floating; }
    bool optional_object=false;
    // A qualified, unambiguous Itanium member has an implicit
    // receiver even when its machine body ignores that position.
    bool qualified_member=false;
    // An ordinary Itanium name omits the return type.
    bool unknown_return=false;
};

struct InputEncoding {
    std::optional<EncodedInputs> layout;
    // A proven incompatible ABI or an ambiguous symbol binding.
    bool incompatible=false;
};
// Return the complete-object spelling of a verified lifetime alias pair.
std::string_view complete_lifetime_alias(std::string_view first,std::string_view second,bool macho);
InputEncoding msvc_scalar_inputs(std::string_view raw);
InputEncoding call_input_encoding(const Image &image,std::uint32_t target);
// Call-site checks need both banks and must reject shared names.
InputEncoding win64_site_encoding(const Image &,std::uint32_t target);
bool win64_same_member_inputs(const Image &,std::uint32_t caller,std::uint32_t target,
                              const CallInputs &,unsigned &work);
// Same named type in the same unambiguous physical ordinal. This
// identifies a transport only and supplies neither width nor arity.
unsigned win64_matching_records(const Image &,std::uint32_t caller,std::uint32_t target);
CallInputs call_inputs(const Image &image,std::uint32_t target);
// Only pass a verified, ordinary Win64 import linkage.
CallInputs scalar_import_inputs(std::string_view linkage);
// A normal-return contract after verifying the loader slot and
// provider. By default require a register-only contract. The entry
// audit can also prove capacity below this function's return address.
// A pointer or handle in RAX may designate an input object. Distinguish
// that from an integer status and a fresh allocation, even for tail calls.
enum class WinImportResult : std::uint8_t { Unknown, Pointer, Scalar, Allocation };
CallInputs fixed_win64_import_inputs(std::string_view linkage,WinImportResult *kind=nullptr,
                                     unsigned outgoing_slots=0);
// A local leaf can guard a fixed imported call while leaving its
// complete argument bank unchanged. This supplies only the layout.
CallInputs guarded_win64_inputs(const Image &,std::uint32_t target,WinImportResult &kind);
// Only for ordinary transfers to an authenticated provider. Neither
// argument bank supplies a live return value across this boundary.
bool fixed_win64_rax_result(std::string_view linkage);

// Contiguous integer setups at verified direct calls. A fresh group
// starts immediately after a returning call. Other groups are supporting
// evidence only, never a replacement for the target's own reads.
struct CallPeers {
    unsigned counts=0,fresh=0,wide=0;
    // Physical positions repeated in different verified caller bodies.
    unsigned repeated=0,stack_seen=0,stack_repeated=0;
    // Two distinct owners establish the same scalar classes. A bit
    // copy of matching width can then supply a value at another site.
    bool scalar_repeated=false,scalar_longer=false;
    // At least one integer peer's stack group lacks a matching save/reload.
    bool unpaired_stack=false;
    // A conditional preparation at one site cannot certify any
    // other. Keep that ambiguity even after a confirmed reset.
    bool split_empty=false;
    // A closed caller matching the requested register or stack group.
    // It may appear in both windows and can count only once.
    std::uint32_t matching_owner=0;
    // A distinct weaker witness. A passed pointer never defines
    // a count, a width or a fresh setup on its own.
    std::uint32_t pointer_owner=0;
    bool supports_stack(unsigned n) const {
        return n && n<=WinStackWidths{}.size() && (stack_repeated&(1u<<(n-1))) && !(stack_seen>>n);
    }
    bool supports(unsigned n) const {
        return (counts>>n)==1 && !(fresh&~(1u<<n));
    }
};
CallPeers win64_call_peers(const Image &image,std::uint32_t target,const WinCallTrial *trial=nullptr);
CallPeers win64_trial_peers(const Image &image,std::uint32_t target,const WinCallTrial &trial,std::uint32_t entry);
} // namespace dfa::native
