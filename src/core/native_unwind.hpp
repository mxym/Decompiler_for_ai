#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
// Half-open executable range explicitly described by this FDE and CIE.
std::optional<std::pair<std::uint32_t,std::uint32_t>> frame_range(
    const Image &image,std::span<const std::uint8_t> records,std::uint32_t frame,std::uint32_t offset);
// Return {frame RVA, FDE offset} only for an exact indexed ELF entry.
// The caller checks its own function extent against frame_range.
std::optional<std::pair<std::uint32_t,std::uint32_t>> indexed_elf_fde(
    const Image &image,std::uint32_t entry);
// The caller supplies an independently indexed PC and the physical bounds
// of a mapped EH frame table. The FDE must independently describe that PC.
void add_indexed_frame(const Image &image,NativeSymbols &table,std::span<const std::uint8_t> records,
                       std::uint32_t frame,std::uint32_t offset,std::uint32_t start);
void read_macho_frames(const Image &image,NativeSymbols &table);
} // namespace dfa::native
