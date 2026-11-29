#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
NativeAnswer decompile(const Image &image, const std::filesystem::path &path, std::uint32_t start,
                       std::uint32_t limit, std::uint32_t skip);
}
