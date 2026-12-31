#pragma once

#include "dfa/native_query.hpp"

namespace dfa::native {
struct Image;

namespace discovery {
// Each row describes one type declaration rooted at the requested body.
std::vector<NativeLine> container_summary(const Image &,std::uint32_t root,bool full);
}
}
