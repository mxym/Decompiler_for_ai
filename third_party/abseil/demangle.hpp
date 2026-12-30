#pragma once
#include <cstddef>

namespace dfa::itanium {
// Parse a complete RTTI, vtable, or function-local data encoding.
bool DemangleObject(const char *mangled,char *out,std::size_t out_size);
bool Demangle(const char *mangled,char *out,std::size_t out_size);
// On success, positions[0..count] delimit the outer function types.
std::size_t FunctionTypes(const char *mangled,const char **positions,std::size_t capacity);
// Return the end of one template-argument list, or nullptr.
const char *TemplateArguments(const char *mangled);
// Delimit the arguments of one template list or pack, including expressions.
// The last position ends the arguments before any requires-clause.
bool TemplateArgumentTypes(const char *mangled,const char **positions,std::size_t capacity,std::size_t &count);
// Return the end of one component of an outer name, or nullptr.
const char *NameComponent(const char *mangled);
}
