#pragma once
#include "native_function.hpp"

namespace dfa::native {
// Only physical instructions prove a cycle. The compact row layout is used
// separately to decide whether a shortcut buys anything over one "next".
// Suppress it when an old table may own the navigation or coverage is partial.
inline std::array<std::uint32_t,2> cycle_rvas(const FunctionCode &code,FunctionBody &body) {
    if (!code.back_edge || !code.bound || code.inferred || code.fragment || code.windowed ||
        code.overlap || !code.partial.empty() || code.resume_rva ||
        !code.switches.empty() || !code.jumps.empty()) return {};
    const auto grouped=!body.compact_rows.empty();
    const auto size=grouped ? body.compact_rows.size() : body.rows.size();
    constexpr auto visible=2*default_native_limit;
    if (size<=visible) return {};
    auto anchor=[&](std::size_t i) {
        return grouped ? body.compact_at(body.compact_rows[i]).rva : body.rows[i].rva;
    };
    // The first two pages may contain reordered rows from either arm.
    auto seen=[&](std::uint32_t head,std::uint32_t latch) {
        for (unsigned i=0;i<visible;++i) {
            const auto ip=anchor(i);
            if (head<=ip && ip<=latch) return true;
        }
        return false;
    };
    std::map<std::uint32_t,std::uint32_t> cycles;
    std::uint64_t after=UINT64_MAX;
    std::uint32_t run=0;
    for (const auto &[ip,op]:code.ops) {
        const auto cat=op.ins.meta.category;
        if (cat==ZYDIS_CATEGORY_INTERRUPT) return {};
        if (ip!=after) run=ip;
        after=std::uint64_t(ip)+op.ins.length;
        if (after>*code.bound) return {};
        // link_targets only supplies destination for an exact decoded
        // address. A folded comparison or a moved latch is not an edge.
        if ((cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) &&
            op.direct && op.destination && op.ins.raw.imm[0].is_relative &&
            *op.direct>=run && *op.direct<ip && !seen(*op.direct,ip))
            cycles[*op.direct]=ip; // last qualifying latch for this head
        if (op.no_return || cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_UNCOND_BR ||
            terminal_instruction(op.ins,0)) after=UINT64_MAX;
    }
    if (cycles.empty()) return {};
    // A hidden head is not an anchor. Prefer the widest witnessed span;
    // break ties in actual display order, not by a source-level guess.
    std::uint32_t head=0,latch=0;
    for (auto i=visible;i<size;++i) {
        const auto found=cycles.find(anchor(i));
        if (found!=cycles.end() && found->second-found->first>latch-head) {
            head=found->first;
            latch=found->second;
        }
    }
    return {head,latch};
}

inline std::optional<NativeLine> rich_cycle(const FunctionCode &code,FunctionBody &body) {
    // Only called after all first-Explain layout changes. The row text
    // is deliberately not cached: annotations belong to each answer.
    if (!body.preview_cycle) body.preview_cycle=cycle_rvas(code,body);
    const auto [head,latch]=*body.preview_cycle;
    if (!latch) return {}; // A backward edge has latch > head, even for head 0.
    return NativeLine{head,"CFG cycle: back from +0x"+hex_rva(latch)};
}
} // namespace dfa::native
