#pragma once
#include "native_symbols.hpp"

namespace dfa::native {
inline bool macho_magic(std::span<const std::uint8_t> data) {
    return data.size()>=4 && data[0]==0xcf && data[1]==0xfa && data[2]==0xed && data[3]==0xfe;
}
std::unique_ptr<NativeSymbols> load_macho(std::span<const std::uint8_t> data,PeInfo &layout);
} // namespace dfa::native
