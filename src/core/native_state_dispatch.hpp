#pragma once

#include "native_function.hpp"

namespace dfa::native::schedule_detail {
// A display step can stand for several contiguous decoded operations.
// The instruction listing and the physical switch tables stay immutable.
enum class StepKind { Skip, Action, Stop, Jump, Test, Choice };
struct Step {
    StepKind kind=StepKind::Action;
    // Index into predicates for Test, or choices for Choice.
    unsigned yes=~0u,no=~0u,block=~0u,incoming=0,compound=~0u;
    bool leader=false,shared=false,case_entry=false,redirected=false,aligned=false;
};

struct StateGraph {
    std::vector<Step> steps;
    std::vector<std::array<std::string,2>> predicates;
    // A surviving business step and a source step on its proved
    // dispatch path. Apply these links only if this layout wins.
    std::vector<std::pair<unsigned,unsigned>> sources;
};
StateGraph state_dispatch(const Image &image,const FunctionCode &code,FunctionBody &body,
                          std::span<const std::size_t> ids,std::span<const Step> steps,unsigned root);
}
