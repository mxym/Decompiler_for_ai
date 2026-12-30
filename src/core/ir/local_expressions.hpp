#pragma once

namespace dfa::native {
struct Image;
struct FunctionCode;
struct FunctionBody;

namespace ir {
// Maximum number of consecutive pure register instructions inspected after
// a use. One small basic block, matching the existing copy lookahead.
// At a boundary or exhaustion, retain both physical assignments.
inline constexpr unsigned replacement_window=16;
void ordered_expressions(const Image &,const FunctionCode &,FunctionBody &);
}
}
