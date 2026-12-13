#pragma once
#include "dfa/native_query.hpp"
#include "native_image.hpp"
#include <memory>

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
struct BatchFunction {
    std::string address;
    std::optional<FlowRange> range;
    std::uint32_t handler = 0;
};
struct BodyFormat {
    bool overview=false,terse=false;
};
struct FlowListing;
class FlowSession {
public:
    FlowSession(const Image &image, GpuMode mode);
    ~FlowSession();
    NativeAnswer assembly(FlowRange range, unsigned limit, unsigned skip);
    // The view remains valid until the next flow query in this session.
    const FlowListing *body_listing(FlowRange range,bool prepare);
    InstructionPosition position(FlowRange range,std::uint32_t address,std::uint32_t *interior_start=nullptr);
    NativeAnswer calls(FlowRange range,unsigned limit,unsigned skip);
    NativeAnswer body(FlowRange range, NativeMode mode, unsigned limit, unsigned skip, BodyFormat format);
    struct CaseTarget { std::uint32_t ip; bool alternate_entry; };
    std::optional<CaseTarget> case_target(FlowRange range,std::uint32_t at,std::uint32_t index);
    bool switch_default(FlowRange range,std::uint32_t target);
    NativeAnswer assembly_batch(const std::vector<BatchFunction> &functions, unsigned limit, unsigned skip);
    NativeAnswer guards(FlowRange range, std::uint32_t target, unsigned limit, unsigned skip);
    NativeAnswer local(FlowRange range, std::uint32_t target, NativeMode mode, std::string_view reg, unsigned limit,
                       bool function_entry);

private:
    struct State;
    std::unique_ptr<State> state;
};
} // namespace dfa::native
