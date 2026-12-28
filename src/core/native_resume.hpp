#pragma once
#include "native_flow.hpp"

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
    std::string front_scope;
    NativeAnswer page(unsigned limit,unsigned skip,bool preview=false) const;
};
bool possible_resume(const Image &,FlowRange);
std::optional<ResumeSummary> summarize_resume(const Image &,FlowSession &,FlowRange);
} // namespace dfa::native
