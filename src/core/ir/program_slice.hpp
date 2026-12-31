#pragma once
#include "../native_flow.hpp"

namespace dfa::native {
struct ExceptionCache;
struct FunctionOp;
std::string slice_assignment(const Image &,std::uint32_t,const FunctionOp &);
namespace ir {
// A single request uses at most one 4K-instruction body. Allow 64
// visits per instruction for independent bits, phi arms and control
// dependencies. Bound queued facts separately from scan work. On
// exhaustion return the proven prefix with a coverage gap.
struct SliceLimits {
    static constexpr unsigned instructions=4096;
    static constexpr unsigned work=64*instructions;
    static constexpr unsigned facts=8*instructions;
    static constexpr unsigned guards=8*instructions;
    // Do not multiply a long shared guard list by every row in a
    // dominated block. Qualify any abbreviated row, even after paging.
    static constexpr unsigned guards_per_row=8;
};
NativeAnswer program_slice(const Image &,FlowSession &,const NativeRequest &,ExceptionCache &);
}
}
