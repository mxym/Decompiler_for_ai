#pragma once
#include "native_image.hpp"
#include <bit>
#include <cstring>

namespace dfa::native::elf_detail {
using Bytes=std::span<const std::uint8_t>;
using U16=std::uint16_t;
using U32=std::uint32_t;
using U64=std::uint64_t;

inline Bytes slice(Bytes file,U64 offset,U64 length) {
    if (offset>file.size() || length>file.size()-offset) return {};
    return file.subspan(static_cast<std::size_t>(offset),static_cast<std::size_t>(length));
}

// Fields below are read only from complete ELF64 records.
template<class T> T field(Bytes record,std::size_t offset) {
    T value;
    std::memcpy(&value,record.data()+offset,sizeof(value));
    return value;
}

inline std::string_view string_at(Bytes table,U32 offset) {
    if (offset>=table.size()) return {};
    const auto *begin=reinterpret_cast<const char *>(table.data()+offset);
    const auto *end=static_cast<const char *>(std::memchr(begin,0,std::min<std::size_t>(4096,table.size()-offset)));
    return end ? std::string_view(begin,end) : std::string_view{};
}

// ELF64 RELR encodes an address followed by zero or more 63-word bitmaps.
// Keep the cursor relative and wide so a bitmap may straddle the end of
// the image, but no selected word may cross it. Skip wholly unrelated
// bitmaps without expanding their individual entries.
template<class Visit>
bool packed_slots(const Image &image,Bytes rows,U32 first,U32 last,Visit visit) {
    U64 next=0;
    for (;!rows.empty();rows=rows.subspan(8)) {
        const auto word=field<U64>(rows,0);
        if (!(word&1)) {
            const auto slot=image.from_va(word);
            if (!slot || image.pe.image_size-*slot<8 || !visit(word,8)) return false;
            next=U64(*slot)+8;
            continue;
        }
        if (!next) return false;
        auto bits=word>>1;
        if (bits && next+8*std::bit_width(bits)>image.pe.image_size) return false;
        if (next<=U64(last)+7 && next+63*8>first) {
            for (;bits;bits&=bits-1)
                if (!visit(image.pe.image_base+next+8*std::countr_zero(bits),8)) return false;
        }
        next+=63*8;
    }
    return true;
}
} // namespace dfa::native::elf_detail
