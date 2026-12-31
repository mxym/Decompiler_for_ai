#pragma once
#include "../native_flow.hpp"

namespace dfa::native {
// Bound automatic previews to small local dispatches. The indexed query
// remains available for longer arms and tables outside these limits.
struct ArmPreviewBudget {
    static constexpr unsigned slots=16;       // physical slots inspected
    static constexpr unsigned bytes=4096;     // at most one normal operand walk per arm
    // Five ordinary preview rows plus a separate live flag producer.
    static constexpr unsigned rows=6;         // display rows per unique arm
    static constexpr unsigned characters=384; // exclude large nested expansions
};
void append_candidate_arms(const Image &,FlowSession &,FlowRange,NativeAnswer &,unsigned limit,
                           unsigned skip,bool mapped);
}
