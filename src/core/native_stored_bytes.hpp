#pragma once
#include <cstdint>
#include <string>

namespace dfa::native {
// Preserve the exact bytes of a little-endian store. No implicit
// terminator, character encoding, or claim that a string follows it.
inline std::string byte_literal(std::uint64_t v,unsigned width) {
    if (width!=32 && width!=64) return {};
    unsigned letters=0;
    const auto count=width/8;
    char out[19]={'b','"'};
    unsigned n=2;
    for (unsigned i=0;i<count;++i) {
        const auto c=static_cast<unsigned char>(v>>(8*i));
        if (c<32 || c>126) return {};
        if ((c>='A' && c<='Z') || (c>='a' && c<='z')) ++letters;
        if (c=='"' || c=='\\') out[n++]='\\';
        out[n++]=static_cast<char>(c);
    }
    if (letters<2 || n+1>=2+2*count) return {};
    out[n++]='"';
    return {out,n};
}

} // namespace dfa::native
