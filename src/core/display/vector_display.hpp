#pragma once

#include <functional>
#include <string>

namespace dfa::native {
struct FunctionOp;
struct Image;

namespace display {
bool liftable_vector(const Image &image,const FunctionOp &op);

// Return a single-instruction expression if its visible operands determine
// the result, including the bits cleared by a VEX register write.
std::string vector_statement(const Image &image,const FunctionOp &op,bool compact,
                             const std::function<std::string(unsigned)> &value);
}
}
