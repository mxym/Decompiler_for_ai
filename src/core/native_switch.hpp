#pragma once
#include "native_image.hpp"
#include <array>
#include <map>

namespace dfa::native {
struct SwitchTable {
    std::uint32_t compare;
    std::optional<std::uint32_t> otherwise;
    std::uint32_t proof_start;
    std::string selector;
    std::vector<std::uint32_t> targets;
    bool alternate_entry = false;
};
using SwitchSequence = std::array<std::uint32_t,32>;
constexpr std::uint32_t switch_entry_window = 1024;
inline void note_switch_entry(std::map<std::uint32_t,SwitchTable> &tables, std::uint32_t target) {
    for (auto it=tables.lower_bound(target); it!=tables.end() && it->first-target<=switch_entry_window; ++it)
        if (target>it->second.proof_start) it->second.alternate_entry=true;
}
std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> sequence,
                                       std::uint32_t start, std::uint32_t end);

template<class Previous>
std::optional<SwitchTable> switch_at(const Image &image, std::uint32_t jump, std::uint32_t start,
                                     std::uint32_t end, Previous previous) {
    SwitchSequence seq;
    auto i=seq.size()-1;
    seq[i]=jump;
    while (i) {
        const auto length=previous(seq[i]);
        if (!length || length>15 || length>seq[i]-start) break;
        const auto prior=seq[i]-length;
        seq[--i]=prior;
    }
    return read_switch(image,std::span(seq).subspan(i),start,end);
}
}
