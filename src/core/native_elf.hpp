#pragma once
#include "native_symbols.hpp"
#include <functional>

namespace dfa::native {
inline bool elf_magic(std::span<const std::uint8_t> data) {
    return data.size()>=4 && data[0]==0x7f && data[1]=='E' && data[2]=='L' && data[3]=='F';
}
struct NoReturnImports;
std::optional<ElfEhFrame> elf_eh_frame(const Image &,std::uint32_t entry,std::uint32_t end);
struct ElfRelativePointer { std::uint32_t slot,target; bool relro; };
// Offsets in these views are RVAs. Only the protected subset is usable
// as closed dispatch evidence. Mutable slots describe the initial image.
std::span<const ElfRelativePointer> elf_relative_pointers(const Image &);
std::optional<ElfRelativePointer> elf_relative_pointer(const Image &,std::uint32_t slot);
// Includes unrelocated ET_EXEC addresses. Never interpret a raw ET_DYN
// addend as the post-loader value when a dynamic loader is present.
std::optional<ElfRelativePointer> elf_loaded_pointer(const Image &,std::uint32_t slot);
bool elf_relro(const Image &,std::uint32_t slot,std::uint32_t bytes);
struct LifecycleRoots;
const LifecycleRoots &elf_lifecycle_roots(const Image &);
bool elf_loader_complete(const Image &);
std::span<const std::uint32_t> elf_landing_roots(const Image &);
bool elf_landings_complete(const Image &);
bool elf_unrelocated(const Image &,std::uint32_t slot,std::uint32_t bytes);
enum class ElfBinding { Any, FunctionImport };
std::string_view elf_relocation_name(const Image &,std::uint32_t slot,ElfBinding=ElfBinding::Any);
// Optional RTTI views. An interposable ELF symbol has no fixed destination.
// Keep definition-relative hypotheses out of elf_loaded_pointer and xrefs.
struct ElfClassBinding {
    enum Kind : std::uint8_t { TypeName, TypeInfo, Method, Plain, Single, Multiple, GlobalMethod };
    std::uint32_t slot,target;
    Kind kind;
};
std::span<const ElfClassBinding> elf_class_bindings(const Image &);
const ElfClassBinding *elf_class_binding(const Image &,std::uint32_t slot);
void elf_exit_slots(const Image &image,NoReturnImports &out);
std::optional<std::pair<std::uint32_t,std::uint32_t>> merged_elf_range(
    const Image &image,std::uint32_t rva,std::optional<std::pair<std::uint32_t,std::uint32_t>> known);
bool enumerate_elf_frames(const Image &,std::uint32_t first,const std::function<bool(std::uint32_t)> &emit);
std::optional<std::uint32_t> next_elf_frame(const Image &image,std::uint32_t rva);
std::optional<std::uint32_t> elf_symbol_version(const Image &image,std::string_view qualified);
// File-only bytes for an isolated allocated data section outside PT_LOAD.
std::span<const std::uint8_t> elf_unmapped_data(const Image &image,std::uint32_t rva);
std::unique_ptr<NativeSymbols> load_elf(std::span<const std::uint8_t> data,PeInfo &layout);
} // namespace dfa::native
