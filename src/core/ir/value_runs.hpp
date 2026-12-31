#pragma once
#include "local_expressions.hpp"
#include <functional>
#include "../native_function.hpp"

namespace dfa::native::ir {
using StatementText=std::string(*)(const Image &,std::uint32_t,const FunctionOp &,bool,bool,bool);
// Bound two-row expression construction by a normal body and the existing
// alias-kill horizon. Exhaustion keeps the physical assignment visible.
struct RunBudget {
    static constexpr unsigned instructions=4096;
    // Additional solver steps for edge-specific identities, at most
    // one whole body with the copy proof horizon at each guard.
    static constexpr unsigned guarded_steps=instructions;
};
using RowText=std::function<std::string(BodyRow)>;
void guarded_values(const Image &,const FunctionCode &,FunctionBody &,std::vector<bool> &);
void ordered_regions(const Image &,const FunctionCode &,FunctionBody &,const RowText &);
void eliminate_values(const Image &,const FunctionCode &,FunctionBody &,StatementText);
void value_runs(const Image &,const FunctionCode &,FunctionBody &,StatementText);
}
