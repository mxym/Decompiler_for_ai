#pragma once
#include "native_function.hpp"

namespace dfa::native {
// A local automatic declaration with confirmed target identity, input
// registers and a full-width return. The layout remains callee-owned.
std::unique_ptr<Project> call_result_layout(const Image &image,std::uint32_t target);
unsigned call_result_width(const Image &image,std::uint32_t target,bool floating);
// A grouped call retains the first contributing instruction as its anchor.
void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,std::uint32_t entry);
// A multi-access setup needs its own anchor for an assembly lookup.
bool ordered_call_setup(const BodyRow &row);
// Return the first copy only if its producer is independent of all the
// remaining physical assignments in this untyped call snapshot.
const FunctionOp *call_input_copy(const FunctionCode &code,const FunctionOp &producer,const BodyRow &call);
using RenderStatement=std::string(*)(const Image &,std::uint32_t,const FunctionOp &,bool,bool);
using RenderUpdate=std::string(*)(const Image &,const FunctionCode &,const BodyRow &,bool);
std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement,RenderUpdate update,bool expression=false);
} // namespace dfa::native
