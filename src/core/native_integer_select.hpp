#pragma once

#include "native_function.hpp"

namespace dfa::native {
void compact_integer_selects(const Image &image,const FunctionCode &code,FunctionBody &body);
}
