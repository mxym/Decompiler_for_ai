#pragma once
#include "native_function.hpp"
#include <array>
#include <optional>

namespace dfa::native {

// Enclosure of the effective byte offsets at a single memory operand.
// Empty when unknown, too large or already covered by a fixed index.
struct FieldOffsets {
    std::array<std::int32_t,4> offsets{};
    unsigned count=0;
};

FieldOffsets resolve_field_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                                 std::int64_t base_offset);

// With a unit-scale index, the encoded base can hold a scalar byte
// offset. A rejected orientation is distinct from a valid but wide set.
std::optional<FieldOffsets> scalar_base_offsets(const Image &image,const FunctionCode &code,
        decltype(FunctionCode::ops)::const_iterator it,const ZydisDecodedOperand &memory,
        std::int64_t displacement,bool known_pointer);

} // namespace dfa::native
