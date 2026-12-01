#pragma once
#include "native_image.hpp"
#include <array>
#include <map>

namespace dfa::native {
enum class SwitchView { Cases, Destinations };
struct SwitchTable {
    std::uint32_t compare;
    std::optional<std::uint32_t> otherwise;
    std::uint32_t proof_start;
    std::string selector;
    std::vector<std::uint32_t> targets;
    bool alternate_entry = false;
    bool partial_paths = false;
    unsigned distinct_targets = 0;
    // First subscript of each subsequent eight-group output row.
    std::vector<std::uint32_t> case_pages;
    struct Destination { std::uint32_t ip, count, last_case; };
    // Preserve discovery order and incoming edge counts when many cases alias.
    std::vector<Destination> aliases;
    template<class Visit> void each_transfer(Visit visit) const {
        if (aliases.empty()) {
            for (auto ip:targets) visit(ip,1u);
        } else {
            for (const auto &dest:aliases) visit(dest.ip,dest.count);
        }
    }
    bool possible() const { return alternate_entry || partial_paths; }
};
inline void switch_coverage(const std::map<std::uint32_t,SwitchTable> &tables,std::string &partial) {
    bool unknown=false;
    for (const auto &[ip,table]:tables) {
        if (table.alternate_entry) {
            if (!partial.empty()) partial+=", ";
            partial+="unresolved indirect jump on alternate entry";
            return;
        }
        unknown|=table.partial_paths;
    }
    if (unknown) {
        if (!partial.empty()) partial+=", ";
        partial+="table bounds proven on known paths only";
    }
}

struct SwitchBound { std::uint32_t base, maximum; bool partial; };
std::optional<SwitchBound> switch_bound(const Image &image,std::uint32_t start,std::uint32_t end,
    std::uint32_t load,std::uint32_t jump,unsigned index,unsigned base,std::span<const std::uint32_t> targets);
using SwitchSequence = std::array<std::uint32_t,32>;
constexpr std::uint32_t switch_entry_window = 1024;
inline void note_switch_entry(std::map<std::uint32_t,SwitchTable> &tables, std::uint32_t target) {
    for (auto it=tables.lower_bound(target); it!=tables.end() && it->first-target<=switch_entry_window; ++it)
        if (target>it->second.proof_start) it->second.alternate_entry=true;
}
std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> sequence,
                                       std::uint32_t start, std::uint32_t end, SwitchView view);

template<class Previous>
std::optional<SwitchTable> switch_at(const Image &image, std::uint32_t jump, std::uint32_t start,
                                     std::uint32_t end, Previous previous, SwitchView view=SwitchView::Cases) {
    SwitchSequence seq;
    auto i=seq.size()-1;
    seq[i]=jump;
    while (i) {
        const auto length=previous(seq[i]);
        if (!length || length>15 || length>seq[i]-start) break;
        const auto prior=seq[i]-length;
        seq[--i]=prior;
    }
    return read_switch(image,std::span(seq).subspan(i),start,end,view);
}
}
