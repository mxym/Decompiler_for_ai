#pragma once
#include "native_image.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
// Each writer records only the flags it established for the queried branch.
// Distinct incoming paths can supply different writers for the same flag.
struct BranchFlags {
    struct Writer { NativeLine line; ZyanU32 mask; ZydisMnemonic mnemonic; };
    ZydisMnemonic consumer;
    ZyanU32 required;
    std::vector<Writer> writers;
    bool unresolved=false;
    explicit BranchFlags(const ZydisDecodedInstruction &ins)
        : consumer(ins.mnemonic),required(ins.cpu_flags ? ins.cpu_flags->tested : 0) {}
    ZyanU32 scan(const Image &image,std::uint32_t ip,ZyanU32 pending);
    NativeLine describe(const Image &image,const Writer &writer) const;
};
struct OriginScan {
    std::string_view pending;
    std::vector<XmmPart> xmm_pending;
    unsigned xmm_lanes=0;
    bool pending_base = false;
    bool first_write_only = false;
    bool expand_select = true;
    bool expand_operands = true;
    bool needs_stack_path = false;
    bool needs_operand_paths = false;
    bool assumes_callee_save = false;
    bool uncertain = false;
};
inline void note_callee_save(NativeAnswer &out) {
    constexpr std::string_view note="; assumes Win64 callee-save";
    if (out.scope.find(note)==out.scope.npos) out.scope+=note;
}

struct LoopEffect {
    bool proved = false;
    std::optional<NativeLine> update;
};

LoopEffect loop_register_effect(const Image &image, std::span<const std::uint32_t> path, std::string_view reg);
NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path = {}, bool reaches_entry = false,
                         OriginScan *origin = nullptr);
}
