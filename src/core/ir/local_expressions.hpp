#pragma once
#include <cstdint>
#include <string>

namespace dfa::native {
struct Image;
struct FunctionCode;
struct FunctionBody;

namespace ir {
// Maximum number of consecutive pure register instructions inspected after
// a use. One small basic block, matching the existing copy lookahead.
// At a boundary or exhaustion, retain both physical assignments.
inline constexpr unsigned replacement_window=16;
// A path proof visits a small multiple of the adjacent-copy horizon.
// A join is checked on every edge. On exhaustion retain the original rows.
struct CopyBudget {
    // Two ways in each of 16 caller-local sets. Positive and negative
    // entries both replay the decoded leaf's full work on every hit.
    static constexpr unsigned leaf_cache_bits=4;
    static constexpr unsigned path_steps=4*replacement_window; // instructions per candidate
    static constexpr unsigned per_instruction=12; // graph visits including SSA reads
    static constexpr unsigned max_steps=65536; // one normal 4K body plus join overhead
};
// One exact Boolean truth column per input bit pattern. Three
// independent inputs give eight columns. Keep at most one copy window
// per start and at most one ordinary body of full-window attempts.
struct LinearLimits {
    static constexpr unsigned inputs=3, columns=1u<<inputs;
    static constexpr unsigned operations=replacement_window;
    static constexpr unsigned work=4096*operations;
};
bool replaced_before_read(const Image &,const FunctionCode &,std::uint32_t,unsigned);
void linear_result(const Image &,const FunctionCode &,std::uint32_t,unsigned,std::string &);
void linear_expressions(const Image &,const FunctionCode &,FunctionBody &);
void path_expressions(const Image &,const FunctionCode &,FunctionBody &);
void ordered_expressions(const Image &,const FunctionCode &,FunctionBody &);
}
}
