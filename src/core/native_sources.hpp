#pragma once
#include "native_function.hpp"

namespace dfa::native {
struct FocusedCall;
// Build source sets for the visible text only. A page may contain multiple
// independently rendered windows or an outline before the first block.
void map_body_row(NativeAnswer &,const FunctionCode &,FunctionBody &,const BodyRow &,
                  bool compact,std::string_view text,const FocusedCall *focus=nullptr,
                  std::uint32_t predicate=UINT32_MAX);
void map_assembly_row(NativeAnswer &,std::uint32_t ip);
void map_scalar_row(NativeAnswer &,const FunctionCode &,const NativeLine &,std::span<const std::uint32_t>);
void map_expression_row(NativeAnswer &,const FunctionCode &,std::string_view text,bool expression,
                        std::span<const NativeSourceMap> sources);
} // namespace dfa::native
