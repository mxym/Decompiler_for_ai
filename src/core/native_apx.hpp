#pragma once

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace dfa::native {
// A checked, fall-through APX or AVX10.2 instruction. No reduced-register surrogate
// or implicit memory effect may escape into the legacy operand walkers.
struct ApxInstruction {
    std::uint8_t length=0;
    bool address=false;
    std::optional<std::uint64_t> reference;
    std::uint32_t flags_written=0,flags_defined=0;
    std::uint32_t possible_flags=UINT32_MAX;
    bool enhanced_compare=false;
};

struct ApxMove {
    // Only exact integer MOVs. A base describes a single full-width GPR
    // plus displacement. Indexed and address-size overridden forms omit it.
    unsigned bits=0,source=32,base=32;
    std::int64_t displacement=0;
    std::optional<std::uint64_t> immediate;
};

// Physical destinations, including both POP2 results and the implicit RSP
// update. A missing copy source does not imply a literal or a pure operation.
struct ApxWrites {
    std::uint32_t gprs=0,vectors=0;
    unsigned bits=0;
    int stack_adjust=0;
    bool memory=false,conditional=false,zero_upper=false;
    ApxMove move;
    bool writes(unsigned id) const { return id<32 && (gprs&(1u<<id)); }
};

// Stable across calls, including a predecessor query at a later join.
std::string_view apx_gpr_name(unsigned id,unsigned bits);

// Only used after the ordinary decoder failed. A zero length is a stop,
// including for unsupported APX forms and truncated immediates.
ApxInstruction decode_apx(std::span<const std::uint8_t> bytes,std::uint64_t va=0,
                          std::string *text=nullptr,ApxWrites *writes=nullptr);
} // namespace dfa::native
