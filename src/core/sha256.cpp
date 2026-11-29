#include "dfa/sha256.hpp"
#include <array>
#include <cstdint>
#include <fstream>
#include <algorithm>
#include <cstring>
#if (defined(_M_X64) || defined(__x86_64__)) && !defined(_M_ARM64EC)
#define DFA_X64_SHA 1
#include <immintrin.h>
#ifdef _MSC_VER
#include <intrin.h>
#else
#include <cpuid.h>
#endif
#endif
#include <span>
#include <vector>
namespace dfa {
namespace {
constexpr std::array<std::uint32_t,64> K={
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
inline std::uint32_t rr(std::uint32_t x,int n){return (x>>n)|(x<<(32-n));}
#ifdef DFA_X64_SHA
bool supports_sha() {
#ifdef _MSC_VER
    int regs[4];
    __cpuid(regs, 0);
    if (regs[0] < 7)
        return false;
    __cpuid(regs, 1);
    const auto features = static_cast<unsigned>(regs[2]);
    __cpuidex(regs, 7, 0);
    const auto extended = static_cast<unsigned>(regs[1]);
#else
    unsigned a, b, c, features, d;
    if (!__get_cpuid(1, &a, &b, &features, &d) || !__get_cpuid_count(7, 0, &a, &b, &c, &d))
        return false;
    const auto extended = b;
#endif
    constexpr unsigned shuffle_and_blend = (1u << 9) | (1u << 19);
    return (features & shuffle_and_blend) == shuffle_and_blend && (extended & (1u << 29));
}

#ifndef _MSC_VER
__attribute__((target("sha,ssse3,sse4.1")))
#endif
void sha_blocks(std::array<std::uint32_t, 8> &state, const std::uint8_t *p, std::size_t blocks) {
    const auto reverse_words = _mm_setr_epi8(3,2,1,0,7,6,5,4,11,10,9,8,15,14,13,12);
    auto abcd = _mm_loadu_si128(reinterpret_cast<const __m128i *>(state.data()));
    auto efgh = _mm_loadu_si128(reinterpret_cast<const __m128i *>(state.data() + 4));
    auto tmp = _mm_shuffle_epi32(abcd, 0xb1);
    efgh = _mm_shuffle_epi32(efgh, 0x1b);
    auto abef = _mm_alignr_epi8(tmp, efgh, 8);
    auto cdgh = _mm_blend_epi16(efgh, tmp, 0xf0);
    while (blocks--) {
        const auto saved_a = abef, saved_c = cdgh;
        __m128i words[4];
        for (unsigned i = 0; i < 16; ++i) {
            const auto j = i & 3;
            if (i < 4) {
                words[j] = _mm_shuffle_epi8(_mm_loadu_si128(reinterpret_cast<const __m128i *>(p + 16 * j)), reverse_words);
            } else {
                auto w = _mm_sha256msg1_epu32(words[j], words[(j + 1) & 3]);
                w = _mm_add_epi32(w, _mm_alignr_epi8(words[(j + 3) & 3], words[(j + 2) & 3], 4));
                words[j] = _mm_sha256msg2_epu32(w, words[(j + 3) & 3]);
            }
            auto wk = _mm_add_epi32(words[j], _mm_loadu_si128(reinterpret_cast<const __m128i *>(K.data() + 4 * i)));
            cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk);
            abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(wk, 0x0e));
        }
        abef = _mm_add_epi32(abef, saved_a);
        cdgh = _mm_add_epi32(cdgh, saved_c);
        p += 64;
    }
    tmp = _mm_shuffle_epi32(abef, 0x1b);
    cdgh = _mm_shuffle_epi32(cdgh, 0xb1);
    _mm_storeu_si128(reinterpret_cast<__m128i *>(state.data()), _mm_blend_epi16(tmp, cdgh, 0xf0));
    _mm_storeu_si128(reinterpret_cast<__m128i *>(state.data() + 4), _mm_alignr_epi8(cdgh, tmp, 8));
}
#endif
}

void Sha256Hasher::block(const std::uint8_t* p) {
  std::uint32_t w[64]; for(int i=0;i<16;i++) w[i]=(std::uint32_t(p[i*4])<<24)|(std::uint32_t(p[i*4+1])<<16)|(std::uint32_t(p[i*4+2])<<8)|p[i*4+3];
  for(int i=16;i<64;i++){auto s0=rr(w[i-15],7)^rr(w[i-15],18)^(w[i-15]>>3);auto s1=rr(w[i-2],17)^rr(w[i-2],19)^(w[i-2]>>10);w[i]=w[i-16]+s0+w[i-7]+s1;}
  auto a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
  for(int i=0;i<64;i++){auto S1=rr(e,6)^rr(e,11)^rr(e,25);auto ch=(e&f)^((~e)&g);auto t1=hh+S1+ch+K[i]+w[i];auto S0=rr(a,2)^rr(a,13)^rr(a,22);auto maj=(a&b)^(a&c)^(b&c);auto t2=S0+maj;hh=g;g=f;f=e;e=d+t1;d=c;c=b;b=a;a=t1+t2;}
  h[0]+=a;h[1]+=b;h[2]+=c;h[3]+=d;h[4]+=e;h[5]+=f;h[6]+=g;h[7]+=hh;
 }

void Sha256Hasher::blocks(const std::uint8_t *p, std::size_t count) {
#ifdef DFA_X64_SHA
     static const bool accelerated = supports_sha();
     if (accelerated) {
         sha_blocks(h, p, count);
         return;
     }
#endif
     while (count--) {
         block(p);
         p += 64;
     }
 }

void Sha256Hasher::update(std::span<const std::uint8_t> data) {
     if (data.empty()) return;
     const auto* p = data.data();
     auto n = data.size();
     bytes += n;
     if (used) {
         const auto take = std::min(n, 64 - used);
         std::memcpy(buf.data() + used, p, take);
         used += take;
         if (used < 64)
             return;
         blocks(buf.data(), 1);
         used = 0;
         p += take;
         n -= take;
     }
     if (n >= 64) {
         blocks(p, n / 64);
         p += n - n % 64;
         n %= 64;
     }
     if (n)
         std::memcpy(buf.data(), p, n);
     used = n;
 }

std::string Sha256Hasher::finalize() {
     const auto bits = bytes * 8;
     buf[used++] = 0x80;
     if (used > 56) {
         std::fill(buf.begin() + used, buf.end(), std::uint8_t{0});
         blocks(buf.data(), 1);
         used = 0;
     }
     std::fill(buf.begin() + used, buf.begin() + 56, std::uint8_t{0});
     for (unsigned i = 0; i < 8; ++i)
         buf[63 - i] = static_cast<std::uint8_t>(bits >> (8 * i));
     blocks(buf.data(), 1);
     const char digits[] = "0123456789abcdef";
     std::string out(64, '0');
     for (unsigned i = 0; i < 64; ++i)
         out[i] = digits[(h[i / 8] >> (28 - 4 * (i % 8))) & 15];
     return out;
 }
std::string Sha256Hasher::finish() const {
    auto snapshot = *this;
    return snapshot.finalize();
}

std::string sha256_bytes(std::span<const std::uint8_t> data) {
    Sha256Hasher hash;
    hash.update(data);
    return hash.finish();
}

std::string sha256_parts(const std::vector<std::span<const std::uint8_t>>& parts) {
    Sha256Hasher hash;
    for (auto part : parts) hash.update(part);
    return hash.finish();
}

std::string sha256_file(const std::filesystem::path& path) {
    std::ifstream input(path, std::ios::binary);
    if (!input) return {};
    Sha256Hasher hash;
    std::array<std::uint8_t, 1 << 16> buffer;
    while (input) {
        input.read(reinterpret_cast<char*>(buffer.data()), buffer.size());
        hash.update({buffer.data(), static_cast<std::size_t>(input.gcount())});
    }
    return input.eof() && !input.bad() ? hash.finish() : std::string{};
}
}
