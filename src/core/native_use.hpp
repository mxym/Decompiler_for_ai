#pragma once
#include "native_decode.hpp"

namespace dfa::native {
struct FunctionCode;

// Closed reachable instructions of a leaf inside a validated PE export window.
bool exported_loop(const Image &image,std::uint32_t entry,const FunctionCode &code);
// True only if no continuation of this conditional branch can consume
// the incoming value of the enclosing general-purpose register.
bool dead_after_branch(const Image &image,const FunctionCode &code,
                       std::uint32_t branch_rva,ZydisRegister reg);
// No continuation starting at ip can consume this incoming register value.
bool dead_from(const Image &image,const FunctionCode &code,std::uint32_t ip,ZydisRegister reg,
               bool scalar_result=false);
bool eax_nonzero_reaches_copy_or_return(const Image &image,const FunctionCode &code,std::uint32_t branch);
// Extra instruction allowance when a temporary crosses a multi-way loop.
bool dead_after_arm(const Image &image,const FunctionCode &code,std::uint32_t ip,ZydisRegister reg);
// A discarded state temporary may survive to the next local dispatch.
// Check all of its proven case edges, never an inferred subset of them.
bool dead_after_dispatch(const Image &image,const FunctionCode &code,std::uint32_t ip,ZydisRegister reg);
// Follow a case as far as the first replacement on every path.
// An interrupt on an unrelated path cannot observe that value.
bool unused_in_case(const Image &image,const FunctionCode &code,std::uint32_t ip,ZydisRegister reg);
} // namespace dfa::native
