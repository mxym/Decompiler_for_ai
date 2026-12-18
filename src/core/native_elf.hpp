#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
inline bool elf_magic(std::span<const std::uint8_t> data) {
    return data.size()>=4 && data[0]==0x7f && data[1]=='E' && data[2]=='L' && data[3]=='F';
}
struct NoReturnImports;
void elf_exit_slots(const Image &image,NoReturnImports &out);
std::optional<std::pair<std::uint32_t,std::uint32_t>> merged_elf_range(
    const Image &image,std::uint32_t rva,std::optional<std::pair<std::uint32_t,std::uint32_t>> known);
std::optional<std::uint32_t> next_elf_frame(const Image &image,std::uint32_t rva);
std::optional<std::uint32_t> elf_symbol_version(const Image &image,std::string_view qualified);
std::unique_ptr<NativeSymbols> load_elf(std::span<const std::uint8_t> data,PeInfo &layout);
} // namespace dfa::native
