#pragma once
#include "native_function.hpp"

namespace dfa::native {
// A local automatic declaration with confirmed target identity, input
// registers and a full-width return. The layout remains callee-owned.
std::unique_ptr<Project> call_result_layout(const Image &image,std::uint32_t target);
unsigned call_result_width(const Image &image,std::uint32_t target,bool floating);
// A scalar projection may only use the integer inputs its machine proof
// actually follows. Check declarations and the physical caller context.
bool accepts_call_projection(const Image &image,const FunctionCode &code,std::uint32_t entry,
                             std::uint32_t call,std::uint32_t target,const std::array<unsigned,6> &widths);
// A grouped call retains the first contributing instruction as its anchor.
void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,std::uint32_t entry,
                     const CallWindow *view=nullptr);
void observe_unwind_calls(const Image &,FunctionCode &,FunctionBody &,std::span<const std::uint32_t> roots);
// A multi-access setup needs its own anchor for an assembly lookup.
bool ordered_call_setup(const BodyRow &row);
// Return the first copy only if its producer is independent of all the
// remaining physical assignments in this untyped call snapshot.
const FunctionOp *call_input_copy(const FunctionCode &code,const FunctionOp &producer,const BodyRow &call,
                                  bool selected=false);
using RenderStatement=std::string(*)(const Image &,std::uint32_t,const FunctionOp &,bool,bool);
using RenderUpdate=std::string(*)(const Image &,const FunctionCode &,const BodyRow &,bool);
// Re-display only physically reaching moves that were on the preceding
// page of a focused direct-call explanation. No new analysis pass.
std::string focused_call_copies(const Image &,const FunctionCode &,std::uint32_t,
                               std::span<const BodyRow *const>);
std::string focused_vector_write(const Image &image,std::uint32_t ip,const FunctionOp &op);
struct FocusedCall {
    FunctionBody *caller=nullptr;
    const FunctionBody::CallOrigins *origins=nullptr;
    bool saved=false,grouped_store=false;
    std::array<std::uint32_t,4> frame{},assigned{};
    unsigned addresses=0,saved_frames=0;
    // A verified write at a partial call site. Preserve the submitted
    // register width independently of the bytes consumed by the target.
    std::array<std::uint64_t,4> constants{};
    unsigned present=0,dwords=0;
    std::array<ZydisRegister,4> sources{};
    unsigned copied=0;
    unsigned computed=0,historical=0;
    std::array<std::uint32_t,4> image_rva{};
    unsigned image_addresses=0;
    // Register positions followed by stack slots, all with a known width.
    struct Scalar { unsigned positions; std::string value; bool saved; };
    std::vector<Scalar> scalars;
    std::string_view scalar(unsigned position) {
        for (const auto &s:scalars) if (s.positions&(1u<<position)) {
            saved|=s.saved;
            return s.value;
        }
        return {};
    }
    const BodyRow *argument_source=nullptr;
    unsigned projected_copies=0;
    std::uint32_t site=0;
    std::string inline_call;
    std::vector<std::uint32_t> constant_sources;
};
std::string focused_call_literals(const Image &,const FunctionCode &,FunctionBody &,std::uint32_t,std::uint32_t,
                                  FocusedCall &,bool listing=false,
                                  std::uint32_t landing=0,RenderStatement statement=nullptr);
const FunctionBody::CallOrigins *focused_origins(const Image &,const FunctionCode &,FunctionBody &,std::uint32_t);
struct CallArgumentValues {
    std::array<std::string,6> values;
    unsigned remove_rows=0,copies=0;
};
CallArgumentValues nearby_call_values(const Image &image,const FunctionCode &code,const BodyRow &call,
                                      std::span<const BodyRow *const> preceding,RenderStatement statement,
                                      unsigned window_unused,bool local_setters);
std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement,RenderUpdate update,bool expression=false,
                             std::span<const std::string> inputs={},bool show_inferred_inputs=true,
                             FocusedCall *focus=nullptr,std::string *before_call=nullptr);
} // namespace dfa::native
