#pragma once
#include "native_function.hpp"
#include <array>

namespace dfa::native {

// Enclosure of the effective byte offsets at a single memory operand.
// Empty when unknown, too large or already covered by a fixed index.
struct FieldOffsets {
    std::array<std::int32_t,4> offsets{};
    unsigned count=0;
};

FieldOffsets resolve_field_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                                 std::int64_t base_offset);

} // namespace dfa::native
