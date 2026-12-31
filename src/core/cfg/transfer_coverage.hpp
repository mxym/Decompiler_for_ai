#pragma once
#include "native_flow.hpp"

namespace dfa::native {
enum class TailEdge { Local, Direct, Unverified };
// As for local bodies, bound the extra stack proof by 4096 instructions.
// Allow four visits per instruction and up to 16 CFG edge/merge steps
// per instruction for table dispatches. Exhaustion leaves ownership open.
struct TailBudget {
    static constexpr unsigned instructions=4096;
    static constexpr unsigned visits=4*instructions;
    static constexpr unsigned joins=16*instructions;
};
class TailEdges {
    const Image &image;
    FlowRange range;
    const FlowListing &listing;
    std::optional<std::vector<std::uint32_t>> restored;
    void frames();
    TailEdge destination(const FlowInstruction &) const;
public:
    TailEdges(const Image &input,FlowRange extent,const FlowListing &code)
        :image(input),range(extent),listing(code) {}
    TailEdge classify(const FlowInstruction &);
};
bool consumes_return(const Image &,const FlowInstruction &);
// Report recognized gaps in the existing walk, never synthesize an edge.
void append_return_gap(std::string &,const Image &,const FunctionCode &);
void append_return_gap(std::string &,const Image &,std::span<const FlowInstruction>);
}
