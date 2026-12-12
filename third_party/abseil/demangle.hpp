#pragma once
#include <cstddef>

namespace dfa::itanium {
bool Demangle(const char *mangled,char *out,std::size_t out_size);
}
