#pragma once
#include "native_flow.hpp"
#include "native_xref_flow.hpp"

namespace dfa::native { struct SwitchTable; }
namespace dfa::native::xref {
inline constexpr std::uint32_t relative_preview=256;
// Recover [[[argument + member]] + slot] on every incoming path.
struct FieldSource {
    std::uint32_t argument,member,slot;
    bool spill=false;
};
std::optional<FieldSource> field_source(const Image &,FunctionRegions::Span,std::uint32_t site,
                                        const TransferPaths &,bool &abi);
bool adjusted_receiver(const Image &,const TransferPaths &,std::uint32_t entry,std::uint32_t site,
                       const ZydisDecodedOperand &,DispatchInput &,bool &abi);
struct ItaniumTypeInfo { std::string_view encoded; std::string name; };
ItaniumTypeInfo itanium_type_info(const Image &,FilePointers &,std::uint32_t descriptor);
bool pe_unrelocated_metadata(const Image &,std::uint32_t first,unsigned size);
std::string vptr_name(const Image &image,std::uint32_t address);
bool valid_arm(const Image &image,FunctionRegions::Span function,std::span<const FlowInstruction> ops,std::uint32_t ip);
std::optional<std::uint32_t> conditional_target(const Image &image,FilePointers &slots,FunctionRegions::Span function,
    std::uint32_t base,std::span<const FlowInstruction> ops,std::uint32_t index);
// A display-only alias for a physical slot. Never supplies graph edges.
void case_input(const Image &,FlowRange,const FlowListing &,const SwitchTable &,DispatchPreview &);
std::string callback_writes(const Image &image,FilePointers &slots,const DispatchInput &info,DispatchPreview *preview);
std::string dispatch_evidence(const Image &image,FilePointers &slots,FunctionRegions::Span function,
                              const DispatchInput &info,std::span<const FlowInstruction> ops,
                              DispatchPreview *conditional,const TransferPaths &paths);
}
