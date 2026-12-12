#pragma once
#include "native_decode.hpp"

namespace dfa::native {
struct FunctionCode;
struct FunctionBody;

// True only if no continuation of this conditional branch can consume
// the incoming value of the enclosing general-purpose register.
bool dead_after_branch(const Image &image,const FunctionCode &code,
                       std::uint32_t branch_rva,ZydisRegister reg);

// Run once after branch folding and before indexing compact body rows.
void structure_alternatives(const Image &image,FunctionCode &code,FunctionBody &body);
} // namespace dfa::native
