#pragma once
#include "native_xref_flow.hpp"

namespace dfa::native::xref {
struct PointerChoice {
    std::uint32_t test=UINT32_MAX;
    unsigned condition=0;
    bool operator==(const PointerChoice &) const = default;
};
// Pointer expressions in a callee are relative to the caller's state at
// entry. Offset i is applied before load i, with a final offset after it.
struct ReturnedPointer {
    // Index, Relative and Arm are carried only inside a call-site query.
    // They never represent an address suitable for an unconditional xref.
    enum class Base { Unknown, Literal, Input, Stack, Argument, Index, Relative, Arm };
    Base base=Base::Unknown;
    unsigned reg=0,depth=0;
    std::uint64_t literal=0;
    std::array<std::int64_t,5> offset{};
    bool selected=false;
    std::uint8_t input_bits=64,wrap_bits=64;
    // An index read from an entry object uses literal for the field
    // displacement, leaving offset[0] for subsequent integer arithmetic.
    bool member=false;
    PointerChoice choice;
    bool operator==(const ReturnedPointer &) const = default;
};
struct PointerReturns {
    // Shared limits for a helper proof and its optional second dispatch.
    static constexpr unsigned instructions=128,body_bytes=512,preview_targets=4;
    std::array<ReturnedPointer,8> values;
    unsigned count=0;
    // In callback mode every recorded value reaches the same inner site.
    std::uint32_t site=UINT32_MAX;
    std::uint32_t relative=0;
    bool optional=false;
    // All recorded first dispatches use one entry register for the
    // receiver and the adjacent entry register for the method table.
    bool receiver_pair=false;
    PointerChoice passthrough;
};

// An output slot can have a fixed image address, or be a field of
// the object in a register as observed after the helper returns.
struct StoreQuery {
    std::uint32_t slot=0;
    int receiver=-1;
    std::int64_t displacement=0;
    int alias=-1; // proven incoming copy of the receiver
    const std::array<std::int64_t,16> *stack=nullptr;
    // A local initializer candidate can be contradicted before a
    // helper reaches a summarizable return.
    bool *observed_write=nullptr;
    // In evidence-only mode, these offsets express incoming copies of
    // one field address. INT64_MIN denotes an unrelated register.
    const std::array<std::int64_t,16> *observed_field=nullptr;
};
struct StoreDefinition {
    std::uint32_t ip,flags;
    ReturnedPointer value;
};
using ScalarInput=std::function<std::optional<std::uint64_t>(const ReturnedPointer &,unsigned)>;
bool callback_inputs(const Image &image,FilePointers &slots,std::uint32_t entry,std::uint32_t site,PointerReturns &result);
bool pointer_returns(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedInstruction &call,
                     TransferTargets &out,PointerReturns &result,const ScalarInput &input,bool callback=false,
                     const StoreQuery *store=nullptr);
bool observed_member_write(const Image &,FilePointers &,std::uint32_t call,
                           const std::array<std::int64_t,16> &aliases,unsigned &work);
// Resume only across the already resolved first callback. Its targets must
// all have a verified, read-only normal-return footprint.
bool callback_after(const Image &,FilePointers &,std::uint32_t ip,const ZydisDecodedInstruction &,
                    std::uint32_t first_dispatch,std::span<const std::uint32_t> targets,
                    TransferTargets &,PointerReturns &,const ScalarInput &);
}
