#pragma once
#include "search_avx2.hpp"
#include <algorithm>
#include <bit>
#include <span>
#include <vector>

namespace dfa::search_detail {
#if defined(DFA_SEARCH_TARGET_AVX2)
using PrefixShape=std::array<std::uint16_t,8>;
inline PrefixShape prefix_shape(std::span<const std::uint8_t> bytes,bool fold=false) {
    PrefixShape s;
    s.fill(UINT16_MAX); // A short word leaves trailing positions unrestricted.
    for (std::size_t i=0;i<std::min<std::size_t>(4,bytes.size());++i) {
        const auto c=bytes[i];
        s[2*i]=1u<<(c>>4);
        s[2*i+1]=1u<<(c&15);
        if (fold && c>='a' && c<='z') s[2*i]|=1u<<((c-32)>>4);
    }
    return s;
}

// Classify four consecutive bytes of a batch into eight overlapping groups.
// For each pattern, choose the group whose accepted set of nibble tuples
// grows least. This limits accidental candidates without affecting coverage.
inline PrefixFilter build_filter(std::span<PrefixShape> shapes) {
    std::ranges::sort(shapes);
    std::array<PrefixShape,8> groups{};
    std::array<std::uint64_t,8> sizes{};
    for (const auto &s:shapes) {
        std::size_t best=0;
        std::uint64_t growth=UINT64_MAX;
        for (std::size_t i=0;i<groups.size();++i) {
            std::uint64_t n=1;
            for (std::size_t j=0;j<s.size();++j) n*=std::popcount(unsigned(groups[i][j]|s[j]));
            if (n-sizes[i]<growth) {
                growth=n-sizes[i];
                best=i;
            }
        }
        for (std::size_t j=0;j<s.size();++j) groups[best][j]|=s[j];
        sizes[best]+=growth;
    }
    PrefixFilter f;
    const std::array tables{&f.first.a_high,&f.first.a_low,&f.first.b_high,&f.first.b_low,
                            &f.second.a_high,&f.second.a_low,&f.second.b_high,&f.second.b_low};
    for (unsigned i=0;i<groups.size();++i) for (unsigned j=0;j<tables.size();++j)
        for (unsigned k=0;k<16;++k) if (groups[i][j]&(1u<<k)) (*tables[j])[k]|=1u<<i;
    return f;
}
#endif
} // namespace dfa::search_detail
