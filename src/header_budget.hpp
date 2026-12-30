#pragma once

#include <cstddef>

namespace dfa::cli {
struct HeaderBudget {
    static constexpr std::size_t entropy_bytes=1u<<20; // Global histogram samples.
    // Contiguous windows detect local entropy independently of the global
    // histogram. Sample across all eligible windows if scanning more than 4 MiB.
    static constexpr std::size_t entropy_window_bytes=4096, entropy_stride_bytes=2048;
    static constexpr std::size_t entropy_min_bytes=1024, entropy_windows=1024, visible_windows=8;
    static constexpr double high_entropy=7.5; // Bits per byte. A triage threshold only.
    static constexpr std::size_t marker_bytes=128u<<10; // ZIP EOCD and a maximum comment.
    static constexpr std::size_t visible_roots=64;
    static constexpr unsigned max_section_headers=65536;
    // Limit EAT inspection to 256 KiB of slots. Report a partial count on
    // exhaustion, and bound the textual previews independently of the counts.
    static constexpr std::size_t export_slots=65536, visible_links=12;
};
} // namespace dfa::cli
