#pragma once
#include "native_decode.hpp"

namespace dfa::native {
struct FunctionCode;

// True only if no continuation of this conditional branch can consume
// the incoming value of the enclosing general-purpose register.
bool dead_after_branch(const Image &image,const FunctionCode &code,
                       std::uint32_t branch_rva,ZydisRegister reg);
} // namespace dfa::native
