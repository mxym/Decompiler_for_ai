#pragma once

#include "native_function.hpp"

namespace dfa::native {
// A field query can need the control-flow graph past its operand cache.
// Never expand an arbitrarily large body merely to complete the graph.
inline constexpr unsigned field_listing_limit=12288;
FlowListing field_listing(const Image &image,FlowRange range);

inline bool matches_listing(const Image &image,const FlowInstruction &item,const FunctionOp &op) {
    return item.length==op.ins.length && item.no_return==op.no_return &&
           item.target==op.direct.value_or(UINT32_MAX) && item.flow==op.as_flow(item.ip,image.pe.subsystem).flow;
}

// Both full replay and a transient field instruction must agree with
// the listing on the next byte, branch kind and direct destination.
inline bool decode_listed(const Image &image,const FlowInstruction &item,std::span<const std::uint8_t> bytes,
                          FunctionOp &op,const IntelDecoder &decoder) {
    if (bytes.size()<item.length || !decoder.read(bytes.first(item.length),op.ins,op.ops)) return false;
    const auto cat=op.ins.meta.category;
    if (op.ins.raw.imm[0].is_relative &&
        (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_CALL)) {
        const auto target=std::int64_t(item.ip)+item.length+op.ins.raw.imm[0].value.s;
        if (target>=0 && target<image.pe.image_size) op.direct=static_cast<std::uint32_t>(target);
    }
    op.no_return=item.no_return;
    return matches_listing(image,item,op);
}
} // namespace dfa::native
