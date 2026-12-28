#pragma once
#include "native_flow.hpp"
#include <array>
#include <memory>

namespace dfa::native {
// A physical table index is not necessarily a state. Require a read of
// an object member and corroborating writes to the same member.
struct ResumeSite {
    FunctionRegions::Span function;
    std::uint32_t jump,load;
    unsigned index;
    std::uint32_t anchor=0;
};
bool corroborate_resume_labels(const Image &,ResumeSite site,std::span<const std::uint32_t> targets,
                               std::span<const std::uint32_t> fallthrough);

// Conditional on a table index, never a source of verified edges.
struct ResumeSummary {
    std::uint32_t entry=0,jump=0;
    bool overview=false;
    std::string scope,selector;
    std::vector<NativeLine> rows,front;
    // Keep call identities only when a later page can cut a link.
    struct Paging;
    std::shared_ptr<const Paging> paging;
    std::string front_scope;
    NativeAnswer page(const Image &,unsigned limit,unsigned skip,bool preview=false) const;
};
bool possible_resume(const Image &,FlowRange);
// Per image, for short child descriptions only. Never reuse a child's
// reduced walk as its own full state page or for reachability.
struct ResumeChild {
    std::uint32_t entry=UINT32_MAX;
    std::array<std::uint32_t,10> calls{};
    unsigned count=0;
    bool more=false;
};
std::optional<ResumeSummary> summarize_resume(const Image &,FlowSession &,FlowRange,std::vector<ResumeChild> &);
} // namespace dfa::native
