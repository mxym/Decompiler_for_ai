#pragma once
#include "native_image.hpp"
#include <array>
#include <map>

namespace dfa::native {
struct SwitchTable {
    std::uint32_t compare, otherwise;
    std::string selector;
    std::vector<std::uint32_t> targets;
};
using SwitchSequence = std::array<std::uint32_t,7>;
inline bool enters_after_switch_guard(const std::map<std::uint32_t,SwitchTable> &tables, std::uint32_t target) {
    const auto it=tables.lower_bound(target);
    return it!=tables.end() && target>it->second.compare;
}
std::optional<SwitchTable> read_switch(const Image &image, const SwitchSequence &sequence,
                                       std::uint32_t start, std::uint32_t end);
}
