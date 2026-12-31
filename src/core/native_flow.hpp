#pragma once
#include "dfa/native_query.hpp"
#include "native_image.hpp"
#include <memory>
#include <span>

namespace dfa::native {
enum class Flow : std::uint8_t { Next, Stop, Jump, Conditional, Call, IndirectJump };
struct FlowInstruction {
    std::uint32_t ip, target = UINT32_MAX;
    std::uint8_t length = 0;
    Flow flow = Flow::Next;
    bool interrupt = false, no_return = false;
    bool stops() const { return no_return || flow==Flow::Stop || flow==Flow::Jump || flow==Flow::IndirectJump; }
};
struct FlowRange {
    std::uint32_t start;
    std::optional<std::uint32_t> end;
    bool operator==(const FlowRange &) const = default;
    // A byte is the minimum x86 instruction size. Even a relatively short
    // runtime function can contain more than 4096 reachable instructions.
    bool large_assembly() const { return end && *end-start > 4096; }
};
enum class InstructionPosition { Unknown, Unreached, Start, Interior, Fallthrough };
// Nearby starts already decoded in this graph. A gap between them
// carries no promise of fall-through or a unique interpretation.
struct InstructionNeighbors {
    std::uint32_t previous=UINT32_MAX,next=UINT32_MAX;
    void observe(std::uint32_t at,std::uint32_t ip) {
        if (ip<at && at-ip<=32) previous=ip;
        if (ip>at && ip-at<=32) next=ip;
    }
    std::string note() const;
};
// The address identifying the selected code can differ from the text
// of the query, e.g. a switch selector or a dispatch through a wrapper.
struct HandlerSite {
    std::uint32_t handler=0;
    std::optional<std::uint32_t> at;
    bool checked=false,shared=false,via_jump=false,local_only=false;
};

struct BatchFunction {
    std::string address;
    std::optional<FlowRange> range;
    HandlerSite context;
};
struct BodyFormat {
    bool overview=false,terse=false;
    std::uint32_t call_site=UINT32_MAX;
    std::optional<std::uint32_t> direct_ref_target = std::nullopt;
    // A list hint may fall back to the entry. An explicit call: query
    // must find the actual instruction and its unique row.
    bool require_call=false;
    bool source_map=false;
    // Ordinary result handles may select any *mapped* instruction.
    // They have no effect on the proof required by the call: selector.
    bool focus_source=false;
    bool split_blocks=false;
    bool maps_input() const { return source_map || focus_source; }
};
inline constexpr std::string_view no_call_row="no verified direct call row at this address";
inline NativeAnswer no_call_page() {
    NativeAnswer answer;
    answer.error=no_call_row;
    return answer;
}
struct FlowListing;
struct ResumeSummary;
struct ExceptionPaths;
struct FunctionCode;
struct DispatchMappings {
    // Most rows live in the image catalog. Once its cache is full,
    // a selection owns just the rows needed for that query.
    using Rows=std::vector<std::pair<std::uint32_t,std::uint32_t>>;
    std::span<const Rows::value_type> rows;
    bool descriptors=false,abi=false,spill=false,writers=false,local_elf=false;
    struct Storage {
        Rows targets;
        // Sorted (vptr, store RVA) pairs for observed field bindings.
        Rows stores;
        // The selected vptr took the matching branch before the indirect
        // transfer. Its destination is a fragment of the current function.
        std::vector<std::uint32_t> matches;
        std::uint32_t guard;
        std::string initial_condition;
    };
    std::shared_ptr<const Storage> storage{};
    void own(Rows &&data,Rows &&stores={},std::vector<std::uint32_t> matches={},std::uint32_t guard=0,
             std::string initial_condition={}) {
        storage=std::make_shared<const Storage>(Storage{std::move(data),std::move(stores),std::move(matches),guard,
                                                       std::move(initial_condition)});
        rows=storage->targets;
    }
};
// These values belong to one call site. Neither a callee reached from
// elsewhere nor the global reverse-reference index can reuse its guards.
struct CallCases {
    struct Row { std::uint64_t value; std::uint32_t index,target; };
    std::vector<Row> rows;
    std::optional<std::uint64_t> requested;
    std::string selector;
    std::uint32_t jump=0;
    bool partial=false;
    // Forwarded callbacks are selected by destination RVA, not by a
    // switch input. The wrapper may return before reaching the transfer.
    bool callback=false,optional=false;
    bool callbacks_only=false;
};
struct DispatchPreview {
    std::uint32_t count=0;
    int remapped=-1,replacement=-1;
    std::uint32_t index_load=0;
    int selector=-1;
    // Necessary bits for automatic discovery, independent of the
    // explicitly requested physical expression at any raw index.
    std::uint32_t test_mask=0,test_value=0,test_bias=0;
    bool candidate(std::uint32_t i) const {
        return (remapped<0 || i!=unsigned(remapped)) && ((i+test_bias)&test_mask)==test_value;
    }
    std::uint64_t bias=0;
    const char *input=nullptr; // static Zydis register name
    DispatchMappings mappings;
};
class FlowSession {
public:
    explicit FlowSession(const Image &image);
    ~FlowSession();
    NativeAnswer assembly(FlowRange range, unsigned limit, unsigned skip,const FunctionCode *recent=nullptr);
    // The view remains valid until the next flow query in this session.
    const FlowListing *body_listing(FlowRange range,bool prepare);
    // Unlike the optional body shortcut, metrics also need short leaves.
    const FlowListing &catalog_listing(FlowRange range);
    InstructionPosition position(FlowRange range,std::uint32_t address,std::uint32_t *interior_start=nullptr,
                                 InstructionNeighbors *nearby=nullptr);
    NativeAnswer calls(FlowRange range,unsigned limit,unsigned skip,const FunctionCode *recent=nullptr,
                       bool direct_only=false,const ExceptionPaths *paths=nullptr,bool terse=false);
    NativeAnswer body(FlowRange range, NativeMode mode, unsigned limit, unsigned skip, BodyFormat format,
                      const ExceptionPaths *paths=nullptr);
    struct CaseTarget {
        std::uint32_t ip;
        bool alternate_entry,conditional=false,separate=false;
        std::uint32_t conditional_base=0;
        bool guarded_index=false,abi_index=false;
        int abi_from=-1,replacement=-1;
        bool abi_table=false;
        bool closed_switch=false,stack_candidate=false;
    };
    DispatchMappings dispatch_mappings(FlowRange range,std::uint32_t at);
    CallCases call_cases(FlowRange range,std::uint32_t at,std::optional<std::uint64_t> input);
    // Valid until the next entry_states call.
    const ResumeSummary *entry_states(FlowRange range);
    std::optional<NativeAnswer> table_cases(FlowRange range,std::uint32_t at,unsigned limit,unsigned skip);
    std::optional<CaseTarget> case_target(FlowRange range,std::uint32_t at,std::uint32_t index,std::string &error);
    bool switch_default(FlowRange range,std::uint32_t target);
    NativeAnswer assembly_batch(const std::vector<BatchFunction> &functions, unsigned limit, unsigned skip);
    NativeAnswer guards(FlowRange range, std::uint32_t target, unsigned limit, unsigned skip,
                        const FunctionCode *recent=nullptr,bool compact=false,const ExceptionPaths *paths=nullptr);
    NativeAnswer local(FlowRange range, std::uint32_t target, NativeMode mode, std::string_view reg, unsigned limit,
                       bool function_entry,const FunctionCode *recent=nullptr,bool terse=false,
                       const ExceptionPaths *paths=nullptr);
    struct SecondaryAnchor {
        std::uint32_t start,sole;
        bool via_jump,local_only=false;
    };
    std::optional<SecondaryAnchor> secondary_anchor(FlowRange range,std::span<const std::uint32_t> entries,
        std::uint32_t target,std::span<const std::uint32_t> direct_entries,const ExceptionPaths *paths);
    // The supplied handlers or external branch targets are independent
    // entries in one runtime range. They inherit no normal-entry state.
    std::optional<NativeAnswer> secondary_local(FlowRange range,std::span<const std::uint32_t> entries,
                       std::uint32_t target,std::optional<NativeMode> mode,std::string_view reg,unsigned limit,unsigned skip,
                       std::uint32_t &sole_entry,std::span<const std::uint32_t> direct_entries,bool compact=false,
                       std::vector<std::uint32_t> *slot_roots=nullptr,const ExceptionPaths *paths=nullptr);
    std::optional<NativeAnswer> conditional_local(FlowRange range,std::uint32_t target,std::optional<NativeMode> mode,
                       std::string_view reg,unsigned limit,unsigned skip,bool compact);

private:
    FlowListing &case_listing(FlowRange range,std::uint32_t at,std::string *via=nullptr);
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
