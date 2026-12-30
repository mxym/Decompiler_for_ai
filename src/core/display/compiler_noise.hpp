#pragma once

#include <cstdint>
#include <unordered_set>

namespace dfa::native {
struct FunctionCode;
struct Image;

namespace display {
// A bounded complete audit of one frame. Larger listings keep their frame rows.
inline constexpr unsigned max_frame_instructions=4096;
std::unordered_set<std::uint32_t> compiler_noise(const Image &image,const FunctionCode &code);
}
}
