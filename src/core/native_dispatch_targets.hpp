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
bool dispatch_entry(const Image &,std::uint32_t target);
std::string vptr_name(const Image &image,std::uint32_t address);
bool valid_arm(const Image &image,FunctionRegions::Span function,std::span<const FlowInstruction> ops,std::uint32_t ip);
std::optional<std::uint32_t> conditional_target(const Image &image,FilePointers &slots,FunctionRegions::Span function,
    std::uint32_t base,std::span<const FlowInstruction> ops,std::uint32_t index);
// A display-only alias for a physical slot. Never supplies graph edges.
void case_input(const Image &,FlowRange,const FlowListing &,const SwitchTable &,DispatchPreview &);
std::string callback_writes(const Image &image,FilePointers &slots,const DispatchInput &info,DispatchPreview *preview);
struct CallbackWriteTarget {
    std::uint32_t write,target;
    std::string condition;
    bool needs_call_witness=false;
};
struct CallbackWriteBudget {
    // Explicit target queries may inspect up to this many physical
    // writer references, charged again if a body is visited twice.
    static constexpr unsigned sites=16,body_bytes=256*1024;
    // Worst-case work for one observed object publication and the
    // intervening callees whose physical writes can contradict it.
    static constexpr unsigned publication_instructions=2048,publication_calls=24,member_instructions=512;
    // A nearby overwrite can supersede an observation before any read.
    static constexpr unsigned followup_instructions=32;
};
int callback_writer_register(const Image &,std::uint32_t slot,std::uint32_t write);
bool superseded_callback_write(const Image &,const FlowListing &,std::uint32_t slot,std::uint32_t write);
std::optional<CallbackWriteTarget> observed_callback_write(const Image &,FilePointers &,const TransferPaths &writer,
                                                          const InitialPointerPath &,std::uint32_t write,int reg);
std::optional<CallbackWriteTarget> callback_write_target(const Image &,std::uint32_t write,
                                                        std::uint32_t target,std::string condition);
std::vector<CallbackWriteTarget> published_callback_writes(const Image &,FilePointers &,const FlowListing &,
    std::uint32_t entry,const InitialPointerPath &,std::uint32_t write,int reg,bool &partial);
std::vector<CallbackWriteTarget> returned_callback_writes(const Image &,FilePointers &,const FlowListing &,
                                                          const DispatchInput &,bool &partial);
std::vector<CallbackWriteTarget> observed_callback_writes(const Image &,FlowSession &,FlowRange,std::uint32_t site,
                                                         const std::function<NativeAnswer(std::uint32_t)> &lookup,
                                                         bool *partial=nullptr);
std::string dispatch_evidence(const Image &image,FilePointers &slots,FunctionRegions::Span function,
                              const DispatchInput &info,std::span<const FlowInstruction> ops,
                              DispatchPreview *conditional,const TransferPaths &paths);
}
