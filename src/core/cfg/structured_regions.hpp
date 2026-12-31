#pragma once

#include "../native_state_dispatch.hpp"
#include "../ir/value_runs.hpp"

namespace dfa::native::schedule_detail {

// Each decoded instruction may be visited by row binding and several
// projected incoming edges. If the linear budget is exhausted, keep the
// ordered view already selected by the caller.
struct OrderedLayoutBudget {
    static constexpr unsigned edges_per_instruction=12;
    // Keep explicit edges where an additional level would put a case
    // behind several enclosing conditions in the full view.
    static constexpr unsigned normal_depth=3;
};

// A scheduled row keeps its original spelling and instruction identities.
// The successor relation projects the canonical FunctionCFG onto these
// indivisible rows. An absorbed branch still has a physical source PC.
struct OrderedTopology {
    struct Dispatch {
        unsigned tail;
        std::vector<unsigned> targets;
        unsigned fallback=UINT32_MAX;
        unsigned first=UINT32_MAX;
        std::vector<std::uint32_t> external;
    };
    std::vector<Step> steps;
    std::vector<std::uint32_t> continuation_pc;
    std::vector<std::pair<unsigned,std::uint32_t>> implicit_transfers;
    std::vector<Dispatch> dispatches;
    std::vector<std::pair<unsigned,std::uint32_t>> embedded_transfers;
};

enum class LayoutItem : std::uint8_t {
    Copy, Test, Label, Goto, Status, Break, Continue, Close, Else, Forever, Do,
    Switch, Case, CaseBreak, ExternalCase, ExternalJump, Omit
};
struct LayoutLine {
    unsigned pos,target;
    unsigned dispatch=UINT32_MAX;
    LayoutItem item;
    RegionForm form;
    std::uint8_t level;
    bool chained=false;

    LayoutLine(LayoutItem kind,unsigned index,unsigned depth,RegionForm mode=RegionForm::None,
               unsigned to=UINT32_MAX)
        : pos(index),target(to),item(kind),form(mode),level(static_cast<std::uint8_t>(depth)) {}
};

std::optional<OrderedTopology> ordered_topology(const Image &,const FunctionCode &,
                                                std::span<const BodyRow>);
bool preserves_ordered_paths(std::span<const Step>,unsigned root,std::span<const LayoutLine>,std::size_t blocks,
                             std::span<const std::pair<unsigned,unsigned>> anchored={},
                             std::span<const std::pair<unsigned,unsigned>> display_pages={});
bool order_structured_regions(const Image &,const FunctionCode &,FunctionBody &,const ir::RowText &);

} // namespace dfa::native::schedule_detail
