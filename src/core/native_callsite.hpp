#pragma once
#include "native_function.hpp"

namespace dfa::native {
// A grouped call retains the first contributing instruction as its anchor.
void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,std::uint32_t entry);
using RenderStatement=std::string(*)(const Image &,std::uint32_t,const FunctionOp &,bool,bool);
std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement);
} // namespace dfa::native
