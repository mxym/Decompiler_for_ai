#pragma once

#include <string>
#include <string_view>

namespace dfa::native::display {
std::string rust_symbol(std::string_view raw);
}
