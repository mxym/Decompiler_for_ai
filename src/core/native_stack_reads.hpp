#pragma once
#include "native_call_inputs.hpp"
#include <memory>

namespace dfa::native {
struct WinReadLinks;
// Independently verifiable pre-write uses, indexed by physical
// position. The bitmaps describe bytes for integers and stack slots,
// 32-bit lanes for the low part of each scalar vector argument.
struct WinEntryReads {
    std::array<std::uint8_t,4> gpr{},xmm{};
    // The first use may copy all four lanes even when only one
    // scalar is ultimately consumed. Numeric precision needs its
    // own evidence, separate from either of the two read masks.
    std::array<std::uint8_t,4> consumed{},numeric{};
    WinStackWidths bytes{};
    // Lanes consumed after register transports. They may refine an
    // oversized load only in a closed walk with no address escape.
    WinStackWidths needed{};
    // Physical reads include transports. This mask counts the
    // incoming GPR bytes that reach a real consumer as well.
    std::array<std::uint8_t,4> demanded{};
    bool escaped=false;
    // An arithmetic use gives a scalar interpretation. A bit copy
    // alone has no numeric type.
    std::uint16_t floating=0;
    std::uint8_t typed=0;
    bool complete=false,normal=false,scalar_result=false,conflict=false;
    // Incoming RCX/RDX written before use and returned in RAX on
    // every normal path. An incidental pointer return is not enough.
    std::uint8_t returned_storage=0;
    bool independent_return=false;
    // Original values still in argument locations on entry to a
    // nested call. They may be forwarded even without a local read.
    std::uint8_t through=0,prior_contents=0,modified=0;
    bool self_call=false,indexed=false;
    std::uint8_t untraced=0,downstream=0;
    std::uint16_t return_lanes=0;
    std::shared_ptr<const WinReadLinks> links;
};

inline constexpr unsigned win64_read_limit=2048;
inline constexpr unsigned win64_helper_limit=192;

// A bounded refinement of one call only. All selected literal
// registers must be complete, including their upper dwords.
struct WinPathInputs {
    std::array<std::uint64_t,4> values{};
    unsigned mask=0;
    bool operator==(const WinPathInputs &) const = default;
};
WinEntryReads win64_path_reads(const Image &,std::uint32_t target,unsigned &work,const WinPathInputs &);
struct FunctionCode;
WinEntryReads win64_stack_reads(const Image &,std::uint32_t target,unsigned &work,
                               const FunctionCode *owner=nullptr);
// Resolve only direct forwarding edges needed by a register-only
// question. The original cache never contains transitive evidence.
void win64_forwarded_reads(const Image &,WinEntryReads &,unsigned &work);
WinEntryReads cached_stack_reads(const Image &,std::uint32_t target,unsigned &work);
} // namespace dfa::native
