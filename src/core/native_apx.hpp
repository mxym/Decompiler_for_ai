#pragma once

#include <cstdint>
#include <optional>
#include <span>
#include <string>

namespace dfa::native {
// A checked, fall-through APX instruction. No reduced-register surrogate
// or implicit memory effect may escape into the legacy operand walkers.
struct ApxInstruction {
    std::uint8_t length=0;
    bool address=false;
    std::optional<std::uint64_t> reference;
    std::uint32_t flags_written=0,flags_defined=0;
};

// Only used after the ordinary decoder failed. A zero length is a stop,
// including for unsupported APX forms and truncated immediates.
ApxInstruction decode_apx(std::span<const std::uint8_t> bytes,std::uint64_t va=0,std::string *text=nullptr);
} // namespace dfa::native
