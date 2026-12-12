#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
// The caller supplies an independently indexed PC and the physical bounds
// of a mapped EH frame table. The FDE must independently describe that PC.
void add_indexed_frame(const Image &image,NativeSymbols &table,std::span<const std::uint8_t> records,
                       std::uint32_t frame,std::uint32_t offset,std::uint32_t start);
void read_macho_frames(const Image &image,NativeSymbols &table);
} // namespace dfa::native
