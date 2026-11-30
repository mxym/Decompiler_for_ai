#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path = {}, bool reaches_entry = false);
}
