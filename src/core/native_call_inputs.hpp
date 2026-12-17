#pragma once
#include <array>
#include <cstdint>
#include <optional>
#include <string_view>

namespace dfa::native {
struct Image;

// Integer input locations at a particular target. Unencoded widths are
// physical observations. A corroborated declaration can require more
// bits at the call. A zero width denotes a gap in the observations.
struct CallInputs {
    std::array<unsigned,6> bits{};
    unsigned count=0;
    // The selected width needs a reaching definition when the callee's
    // machine read and the declared width differ or a slot was unread.
    unsigned required=0;
    // An unfinished frontier can carry further integer inputs.
    unsigned unresolved=0;
    // Physical low lanes from a locally budget-stopped primary entry walk.
    std::uint8_t cutoff_read32=0,cutoff_read64=0;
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
};

struct EncodedInputs {
    std::array<unsigned,6> bits{};
    unsigned count=0;
    bool optional_object=false;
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
InputEncoding msvc_integer_inputs(std::string_view raw);
InputEncoding call_input_encoding(const Image &image,std::uint32_t target);
// Independent physical witness. Never changes the integer layout or its
// closure and never supplies a caller-side definition.
struct FirstXmmRead {
    std::uint16_t offset=0;
    std::uint8_t id=0,bits=0;
};
CallInputs call_inputs(const Image &image,std::uint32_t target);
CallInputs call_inputs(const Image &image,std::uint32_t target,FirstXmmRead &first);
CallInputs observed_call_inputs(const Image &image,std::uint32_t target,FirstXmmRead *first);
} // namespace dfa::native
