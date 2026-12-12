#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
inline bool elf_magic(std::span<const std::uint8_t> data) {
    return data.size()>=4 && data[0]==0x7f && data[1]=='E' && data[2]=='L' && data[3]=='F';
}
struct NoReturnImports;
void elf_exit_slots(const Image &image,NoReturnImports &out);
std::unique_ptr<NativeSymbols> load_elf(std::span<const std::uint8_t> data,PeInfo &layout);
} // namespace dfa::native
