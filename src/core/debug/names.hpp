#pragma once
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>
#include <optional>

namespace dfa::native {
struct Image;
namespace debug {
// Immutable display index per image, independent of ABI proofs.
// Stop at the first exhausted resource and mark the listing partial.
struct NameBudget {
    static constexpr unsigned entries=131072; // retained rows before sorting
    static constexpr unsigned text=8u<<20;    // bytes across all spellings
    static constexpr unsigned spelling=1024;  // same as CodeView public labels
    static constexpr unsigned records=1u<<21; // includes unrelated records
    static constexpr unsigned streams=16384;  // sparse module directories
};
struct Name {
    std::uint32_t at;
    bool function;
    std::string text;
};
struct Names {
    std::vector<Name> rows;
    bool partial=false;
    unsigned bytes=0;
    bool add(const Image &,std::uint32_t at,bool function,std::string_view text);
    void finish();
    std::string_view exact(std::uint32_t at,bool function) const;
    std::optional<std::uint32_t> resolve(std::string_view name) const;
};
const Names &names(const Image &);
std::string label(const Image &,std::uint32_t target,bool function,std::size_t limit=NameBudget::spelling);
}
}
