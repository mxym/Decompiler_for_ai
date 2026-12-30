#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
// Half-open executable range explicitly described by this FDE and CIE.
std::optional<std::pair<std::uint32_t,std::uint32_t>> frame_range(
    const Image &image,std::span<const std::uint8_t> records,std::uint32_t frame,std::uint32_t offset,
    ElfEhFrame *language=nullptr);
// Plain x86-64 zR by default. The split-frame verifier opts into zPLR,
// checks both personalities and validates inherited CFI separately.
struct PlainElfFrame {
    std::span<const std::uint8_t> program;
    bool standard_cfa;
};
std::optional<PlainElfFrame> plain_elf_frame(
    const Image &image,std::uint32_t entry,std::uint32_t end,bool allow_language=false);
struct ElfCfiProgram {
    std::span<const std::uint8_t> initial,program;
    bool language=false;
    // The frame reader has already verified the encoded PC width and bounds.
    unsigned address_width=0;
    std::uint32_t record_size=0; // DWARF32 length, excluding the length field
    // The existing plain-frame proof admits at most one page of FDE.
    static constexpr unsigned plain_record_bytes=4096;
};
std::optional<ElfCfiProgram> elf_cfi_program(const Image &image,std::uint32_t entry,std::uint32_t end);
std::optional<std::pair<std::uint32_t,std::uint32_t>> primary_elf_frame(
    const Image &image,std::uint32_t entry,std::uint32_t end);
// The caller supplies an independently indexed PC and the physical bounds
// of a mapped EH frame table. The FDE must independently describe that PC.
void add_indexed_frame(const Image &image,NativeSymbols &table,std::span<const std::uint8_t> records,
                       std::uint32_t frame,std::uint32_t offset,std::uint32_t start);
void read_macho_frames(const Image &image,NativeSymbols &table);
} // namespace dfa::native
