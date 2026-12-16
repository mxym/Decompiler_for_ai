#pragma once
#include "native_integer.hpp"

namespace dfa::native::guard_range {
// The caller proves that both comparisons consume the same bits and
// that dropping the second evaluation cannot discard an observation.
struct Test {
    ZydisMnemonic branch;
    std::uint64_t limit;
    bool inverted=false;
};

inline std::optional<Test> merge(unsigned width,Test a,Test b,bool conjunction) {
    if (width!=8 && width!=16 && width!=32 && width!=64) return {};
    const auto mask=fixed_width::low(width),sign=std::uint64_t{1}<<(width-1);
    const auto accepts=[sign](Test t,std::uint64_t x) -> std::optional<bool> {
        const auto k=t.limit;
        switch (t.branch) {
        case ZYDIS_MNEMONIC_JZ: return x==k;
        case ZYDIS_MNEMONIC_JNZ: return x!=k;
        case ZYDIS_MNEMONIC_JB: return x<k;
        case ZYDIS_MNEMONIC_JNB: return x>=k;
        case ZYDIS_MNEMONIC_JBE: return x<=k;
        case ZYDIS_MNEMONIC_JNBE: return x>k;
        case ZYDIS_MNEMONIC_JL: return (x^sign)<(k^sign);
        case ZYDIS_MNEMONIC_JNL: return (x^sign)>=(k^sign);
        case ZYDIS_MNEMONIC_JLE: return (x^sign)<=(k^sign);
        case ZYDIS_MNEMONIC_JNLE: return (x^sign)>(k^sign);
        case ZYDIS_MNEMONIC_JS: if (!k) return x>=sign; break;
        case ZYDIS_MNEMONIC_JNS: if (!k) return x<sign; break;
        default: break;
        }
        return {};
    };
    const auto matches=[&](std::uint64_t x) -> std::optional<bool> {
        const auto p=accepts(a,x),q=accepts(b,x);
        if (!p || !q) return {};
        const bool left=*p!=a.inverted,right=*q!=b.inverted;
        return conjunction ? left && right : left || right;
    };

    // In circular bit-pattern order the only possible changes are at a
    // threshold, its successor, or the starts of unsigned and signed order.
    // A single comparison needs exactly one false->true and one true->false
    // boundary. Keep constant guards intact so their inputs still get read.
    a.limit&=mask;
    b.limit&=mask;
    std::optional<std::uint64_t> start,end;
    for (auto x:{std::uint64_t{0},sign,a.limit,(a.limit+1)&mask,b.limit,(b.limit+1)&mask}) {
        const auto before=matches((x-1)&mask),after=matches(x);
        if (!before || !after) return {};
        if (*before==*after) continue;
        auto &boundary=*after ? start : end;
        if (boundary && *boundary!=x) return {};
        boundary=x;
    }
    if (!start || !end) return {};
    if (((*start+1)&mask)==*end) return Test{ZYDIS_MNEMONIC_JZ,*start};
    if (((*end+1)&mask)==*start) return Test{ZYDIS_MNEMONIC_JNZ,*end};
    if (!*start) return Test{ZYDIS_MNEMONIC_JB,*end};
    if (!*end) return Test{ZYDIS_MNEMONIC_JNB,*start};
    if (*start==sign) return Test{ZYDIS_MNEMONIC_JL,*end};
    if (*end==sign) return Test{ZYDIS_MNEMONIC_JNL,*start};
    return {};
}
} // namespace dfa::native::guard_range
