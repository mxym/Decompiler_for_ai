#pragma once

#include "../native_function.hpp"

namespace dfa::native::xref {
class FilePointers;
struct TransferPaths;
struct FixedTransferSlot;
}

namespace dfa::native::metadata {
struct Budget {
    // MSVC class spelling bytes, the same limit as the class name decoder.
    static constexpr unsigned descriptor_name_bytes=256;
    // Maximum base records already allowed by the shared dispatch catalog.
    static constexpr unsigned hierarchy_bases=4096;
    // Maximum catchable type records for a validated, read-only RVA array.
    static constexpr unsigned catchable_types=4096;
    // Same bounded PE base relocation directory as the dispatch catalog.
    static constexpr unsigned pe_relocation_bytes=4u<<20;
    // Distinct (table, load, target) triples per displayed transfer. The
    // ordinary TransferPaths budget still pays for every predecessor.
    static constexpr unsigned slot_witnesses=8;
    // Metadata candidates in one body. Stop taking new sites
    // once exhausted, keeping ordinary control-flow output unchanged.
    static constexpr unsigned body_sites=128;
    // Same instruction bound as a callback page's whole-function index.
    // Larger bodies still have detailed call pages and singular queries.
    static constexpr unsigned runtime_instructions=16384;
    // Static Win64 RTTI helper instructions inspected per candidate. The
    // bounded ABI idiom gives up on an unrecognized arm or exhausted work.
    static constexpr unsigned static_rtti_instructions=128;
    // Each hierarchy search must fit in an independently decoded leaf.
    // The virtual-inheritance variant observed in the corpus uses 171.
    static constexpr unsigned static_rtti_search_instructions=192;
    // Per hierarchy leaf, up to four decodes per row examine a base
    // descriptor comparison. A truncated comparison proves nothing.
    static constexpr unsigned static_rtti_search_evidence=4*static_rtti_search_instructions;
    // Instruction rows after a visible address-producing LEA in which to
    // schedule a callback proof for a body. The proof still checks the CFG.
    static constexpr unsigned trait_seed_window=16;
};

struct MsvcType {
    std::string_view encoded;
    std::string name;
};
MsvcType msvc_type(const Image &,std::uint32_t descriptor);

struct MsvcLocator {
    std::uint32_t type=0,hierarchy=0,offset=0,construction_offset=0;
    std::string name;
};
MsvcLocator msvc_locator(const Image &,std::uint32_t locator);

struct RuntimeCall {
    enum Kind : std::uint8_t { None, MsvcCast, MsvcTypeId, MsvcThrow, GnuCast, GnuThrow };
    Kind kind=None;
    bool local_throw=false;
    bool static_rtti=false;
    explicit operator bool() const {return kind!=None;}
};
RuntimeCall runtime_call(const Image &,std::uint32_t site,bool terminal=false);
std::string runtime_evidence(const Image &,const xref::TransferPaths &,std::uint32_t site,RuntimeCall);
std::string fixed_slot_evidence(const Image &,xref::FilePointers &,std::span<const xref::FixedTransferSlot>,
                                bool receiver_pair=false);
bool rust_vtable_seed(const Image &,xref::FilePointers &,const FlowInstruction &);

// Adds display notes using the ordinary function's verified CFG and roots.
void language_transfer_notes(const Image &,std::uint32_t entry,std::span<const FlowInstruction>,
                             const std::map<std::uint32_t,SwitchTable> &,const JumpEdges &,
                             std::span<const std::uint32_t> local_entries,TransferNotes &);
} // namespace dfa::native::metadata
