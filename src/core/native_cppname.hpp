#pragma once

#include <string>
#include <string_view>

namespace dfa::native {
// A display label only. An empty result means the original spelling is needed.
std::string short_symbol(std::string_view raw);
}
