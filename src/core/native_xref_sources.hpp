#pragma once
#include <cstddef>
#include <cstdint>
#include <span>

namespace dfa::native { struct Image; }
namespace dfa::native::xref {
inline constexpr std::uint32_t source_set_flag = 1u << 25;
// The traversal must have obtained every record from common_step on the
// primary code mapping. Records are in target/source/kind order.
std::size_t pack_source_set(std::span<const std::uint64_t> records, std::span<std::uint8_t> out, std::uint32_t &format);
unsigned unpack_source_set(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t format,
                           std::span<const std::uint8_t> bytes, std::span<std::uint64_t> records);
}
