#pragma once
#include <array>
#include <cstdint>

namespace dfa::native::xref::conditions {
// Each bit represents one of the 32 assignments to CF, PF, ZF, SF, OF.
constexpr std::array<std::uint32_t,5> flag_sets{0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000};
constexpr auto cf=flag_sets[0], pf=flag_sets[1], zf=flag_sets[2], sf=flag_sets[3], of=flag_sets[4];
constexpr std::array<std::uint32_t,8> true_sets{of,cf,zf,cf|zf,sf,pf,sf^of,zf|(sf^of)};
constexpr std::uint32_t condition_set(unsigned cc) {
    const auto yes=true_sets[(cc&15)/2];
    return cc&1 ? ~yes : yes;
}
}
