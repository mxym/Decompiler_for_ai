#pragma once
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <span>

namespace dfa::search_detail {
// Hash consecutive printable characters. OR also folds a few
// punctuation pairs. Collisions only cost an extra exact comparison.
struct LiteralBits {
    std::array<std::uint64_t,1024> bits{};
    static std::uint32_t hash(std::uint32_t letters) {
        const auto x=letters|UINT32_C(0x20202020);
        const auto y=(x^(x>>15))*UINT32_C(0x9e3779b1);
        const auto z=(y^(y>>13))*UINT32_C(0x85ebca6b);
        return (z&0xffff0000u)|static_cast<std::uint16_t>(y^(y>>16));
    }
    template<unsigned N=4> static std::uint32_t narrow(const std::uint8_t *p) {
        static_assert(N==3 || N==4);
        if constexpr (N==3) return hash(p[0]|(unsigned(p[1])<<8)|(unsigned(p[2])<<16));
        std::uint32_t head;
        if constexpr (std::endian::native==std::endian::little) std::memcpy(&head,p,sizeof(head));
        else head=p[0]|(unsigned(p[1])<<8)|(unsigned(p[2])<<16)|(unsigned(p[3])<<24);
        return hash(head);
    }
    template<unsigned N=4> static std::uint32_t wide(const std::uint8_t *p) {
        auto head=p[0]|(unsigned(p[2])<<8)|(unsigned(p[4])<<16);
        if constexpr (N==4) head|=unsigned(p[6])<<24;
        return hash(head);
    }
    void mark(std::uint32_t h) {
        bits[(h>>6)&1023]|=UINT64_C(1)<<(h&63);
        bits[h>>22]|=UINT64_C(1)<<((h>>16)&63);
    }
    static bool printable(unsigned c) { return c>=32 && c<=126; }
    static std::uint16_t compact_key(std::uint32_t letters) {
        const auto key=(letters&UINT32_C(0x00ffffff))|UINT32_C(0x00202020);
        return static_cast<std::uint16_t>((key*UINT32_C(0x9e3779b1))>>16);
    }
    template<unsigned Stride=1> static std::uint16_t compact_key(const std::uint8_t *p) {
        return compact_key(p[0]|(unsigned(p[Stride])<<8)|(unsigned(p[2*Stride])<<16));
    }
    void pairs(std::span<const std::uint8_t> data) {
        for (std::size_t i=1;i<data.size();++i) {
            const auto key=data[i-1] | (unsigned(data[i])<<8);
            bits[key>>6]|=UINT64_C(1)<<(key&63);
        }
    }
    template<unsigned N=4> void scalar(std::span<const std::uint8_t> data) {
        constexpr auto letters=(1u<<N)-1,units=((1u<<(2*N))-1)/3;
        unsigned chars=0,zeroes=0;
        for (std::size_t i=0;i<data.size();++i) {
            chars=(chars<<1)|unsigned(printable(data[i]));
            zeroes=(zeroes<<1)|unsigned(!data[i]);
            if ((chars&letters)==letters) mark(narrow<N>(data.data()+i-(N-1)));
            // Only internal zeroes belong to both UTF-16 spellings. A
            // real BE string can end at its last printable byte or EOF.
            if ((chars&units)==units && (zeroes&(units>>1))==(units>>1))
                mark(wide<N>(data.data()+i-(2*N-2)));
        }
    }
};
// Returns the first start still needing the scalar tail.
std::size_t avx2_literal_bits(const std::uint8_t *data,std::size_t size,LiteralBits &out,bool triples=false);
void avx2_compact_bits(std::span<const std::uint8_t> data,LiteralBits &out);
} // namespace dfa::search_detail
