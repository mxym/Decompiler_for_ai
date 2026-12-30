#pragma once
#include "native_stack_reads.hpp"

namespace dfa::native {
// Definite full-width setups across a verified, non-writing leaf.
// This is only evidence for an already known physical consumer. It
// cannot supply literals, extent, a type for a hole or a new setter.
struct WinPreservedInputs {
    std::uint8_t gpr=0,f32=0,f64=0;
    // An older GPR was still live at the preserving call. Only a
    // complete, typed and independently declared SSE bank can use
    // such a lane later. It cannot fill an open physical prefix.
    std::uint8_t competing=0;
    bool operator==(const WinPreservedInputs &) const = default;
    void merge(const WinPreservedInputs &other) {
        gpr&=other.gpr;
        f32&=other.f32;
        f64&=other.f64;
        competing=static_cast<std::uint8_t>((competing|other.competing)&(f32|f64));
    }
    bool covers(unsigned bit,unsigned width,bool vector,unsigned assigned,unsigned duplicates,
                bool exact_bank=false) const {
        if (!width || (assigned&(17u*bit)) || (duplicates&bit)) return false;
        if (!vector) return gpr&bit;
        if (!exact_bank && (competing&bit)) return false;
        return (width==32 && (f32&bit)) || (width==64 && (f64&bit));
    }
};

// Evidence for one direct Win64 call, with the integer and scalar
// alternatives at the same ordinal. This record does not own a
// pointer into the listing that produced it.
struct WinRegisterSetup {
    using Byte=std::uint8_t;
    using Quad=std::array<Byte,4>;
    Quad bits{},fresh{},written{},lanes{},typed{},scalars{},pending_lanes{};
    std::array<std::uint64_t,4> integer{},floating{};
    Byte gpr=0,xmm=0,original=0,adjusted=0,inherited=0,duplicates=0,accessed=0;
    Byte literals=0,assigned=0,residual=255,tested=0;
    std::uint32_t load=0;    // Unique possible live GPR load, including after joins.
    // Candidate preparations since the last conditional split. A
    // setup in only one arm is a possible extra, never a must-write.
    Byte recent=0,common=0;
    // Definite preparations surviving the split on *all* arms.
    // A use on even one arm, a partial setter or a call kills it.
    Byte continuous=0;
    // A pending argument may be a local address on one branch and
    // have no setter on another. This is never a positive submission.
    Byte dereferenced=0;
    Byte carried_address=0,partial_live=0;
    bool unset_arm=false,partial_stack=false;
    Byte next_scalar=0;
    // Other physical lanes consumed together with XMM0 in the
    // numeric operation at the unique continuation of this site.
    Byte combined=0;
    bool whole_group(unsigned group) const {
        if (duplicates || (gpr|(unsigned(xmm)<<4))!=group) return false;
        return (common==group && recent==group) ||
               (assigned==group && continuous==group);
    }
    // A corroborating empty submission has to start after a returning
    // call on every arm. Even a preserved preparation can compete.
    bool reset_group() const {
        return reset && !assigned && !gpr && !xmm && !duplicates && !stack &&
            !prior.gpr && !prior.f32 && !prior.f64;
    }
    bool empty_group() const {return reset_group() && !unknown && !frame_unknown;}
    WinPreservedInputs prior;
    bool unknown=false,frame_unknown=false,reset=false,saved_input=false,saved_memory=false,stack=false;
    bool non_home_save=false,consumes_result=false,home_only=false;
    // Every unresolved write was a scalar pointer access. No fact
    // about a possibly aliased stack slot survives this condition.
    bool indirect_only=false,clear_call=false;
};

// Three separate questions: which positions have consumers, which
// values could reach a further call, and which values must be set
// by this particular caller. A result never changes the prototype.
struct WinRegisterUse {
    using Byte=std::uint8_t;
    std::array<Byte,4> bits{};
    Byte count=0,vectors=0,required=0,demanded=0,relayed=0;
    bool valid=false,closed=false,declared=false,precise=false,peers=false;
    bool corroborated=false,receiver=false,partial=false,independent_value=false;
    bool terminal=false,require_group=false,allow_original=false,produced=false;
    bool verified_bank=false;
    bool physical=false,empty_function=false,typed_declaration=false;
    Byte optional_last=0,explicit_setters=0,records=0,scalar_copies=0,classified=0;
    Byte return_copy=0,self_scalar=0;

    bool match(const WinRegisterSetup &,bool &check_peers,unsigned redirected=0) const;
    bool scalar_continuation(const WinRegisterSetup &,const WinEntryReads &) const;
};
} // namespace dfa::native
