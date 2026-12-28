#pragma once
#include "native_image.hpp"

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
} // namespace dfa::native
