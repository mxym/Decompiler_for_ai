#pragma once

#include "native_function.hpp"

namespace dfa::native {
// A predicate that can be evaluated directly on the current registers.
std::optional<std::string> register_condition(const FunctionOp &cmp,ZydisMnemonic branch,bool inverse=false);
// One physical register or a plain, typed memory operand. Reject addresses
// using a register already written by a grouped instruction.
std::string scalar_source(const FunctionOp &op,const ZydisDecodedOperand &arg,unsigned written=0,bool implied=false);
std::optional<BodyRow> compact_flag_branch(const Image &image,const FunctionCode &code,FunctionBody &body,
                                           const BodyRow &writer,const BodyRow &branch,const BodyRow *step,
                                           bool single_loop);
void compact_integer_selects(const Image &image,const FunctionCode &code,FunctionBody &body);
}
