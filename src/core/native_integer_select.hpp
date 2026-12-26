#pragma once

#include "native_function.hpp"

namespace dfa::native {
// A predicate that can be evaluated directly on the current registers.
std::optional<std::string> register_condition(const FunctionOp &cmp,ZydisMnemonic branch,bool inverse=false);
void compact_integer_selects(const Image &image,const FunctionCode &code,FunctionBody &body);
}
