#pragma once
#include "native_function.hpp"
#include <algorithm>
#include <cstddef>
#include <span>

namespace dfa::native {
// 'edges' is the original direct-edge prefix of a supplemental outline.
// A switch or a full preview keeps its old text, as do later cycle rows.
inline void annotate_return_edge(const Image &image,const FlowListing &code,
                                 std::span<NativeLine> edges,auto at) {
    if (edges.empty() || code.overlapping || !code.partial.empty() || code.resume ||
        !code.switches.empty() || !code.jumps.empty()) return;
    const auto *end=code.ops.data()+code.ops.size();
    // First reject gaps/terminal transfers with the existing listing. Then
    // replay only short prospective paths. This is not a branch prediction.
    const auto &decoder=intel_decoder();
    auto prove=[&](auto first,auto last) {
        for (auto it=first;it<=last;++it) {
            ZydisDecodedInstruction ins;
            if (!decoder.read(image.at(it->ip,true),ins,nullptr) || ins.length!=it->length) return false;
            if (it==last) return ins.mnemonic==ZYDIS_MNEMONIC_RET &&
                                  ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
            if (it->flow==Flow::Conditional) {
                if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR || !ins.raw.imm[0].is_relative ||
                    ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN || it->target==UINT32_MAX ||
                    std::int64_t(it->ip)+ins.length+ins.raw.imm[0].value.s!=it->target ||
                    !at(it->target)) return false;
            } else {
                switch (ins.meta.category) {
                case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_LOGICAL:
                case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_BITBYTE:
                case ZYDIS_CATEGORY_CMOV: case ZYDIS_CATEGORY_SHIFT:
                case ZYDIS_CATEGORY_POP: case ZYDIS_CATEGORY_PUSH:
                case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_WIDENOP: break;
                default: if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA) return false;
                }
            }
        }
        return false;
    };
    unsigned best=2*default_native_limit;
    NativeLine *winner=nullptr;
    std::uint32_t ret=0;
    for (auto &row:edges) {
        const auto *first=at(row.rva);
        // Don't advertise a bare RET or an edge in the entry prefix.
        if (!first || first-code.ops.data()<default_native_limit) continue;
        for (auto it=first;it!=end && it-first<best;++it) {
            if (it->interrupt || it->no_return ||
                (it!=first && std::uint64_t(it[-1].ip)+it[-1].length!=it->ip)) break;
            if (it->flow==Flow::Stop) {
                if (it!=first && prove(first,it)) {
                    best=static_cast<unsigned>(it-first);
                    winner=&row;
                    ret=it->ip;
                }
                break;
            }
            if (it->flow!=Flow::Next && it->flow!=Flow::Conditional) break;
        }
    }
    if (winner) winner->text+="; CFG fall-through to ret +0x"+hex_rva(ret);
}

// Keep only witnesses in the existing listing, not a reverse CFG or another
// exploration. An observed CFG cycle is not a claim about feasible inputs.
inline std::vector<NativeLine> local_outline(const Image &image,const FlowListing &code,auto lookup,
                                             std::vector<NativeLine> rows={}) {
    if (code.overlapping || code.ops.empty()) return rows;
    const bool supplement=!rows.empty();
    using Op=FlowInstruction;
    const auto *begin=code.ops.data(), *end=begin+code.ops.size();
    auto at=[&](std::uint32_t ip) -> const Op * {
        auto it=std::lower_bound(begin,end,ip,[](const Op &op,auto pos){return op.ip<pos;});
        return it!=end && it->ip==ip ? it : nullptr;
    };
    auto fall=[](const Op *op) {
        return !op->stops() && op->flow!=Flow::Call && !op->interrupt &&
               op->ip+op->length==op[1].ip;
    };
    const Op *cycle=nullptr, *join=nullptr, *other=nullptr, *first_ret=nullptr, *last_ret=nullptr;
    const Op *run=begin, *pending=nullptr;
    // Wait for the end of the entire straight-through trace. An existing
    // destination may lie *after* the latch yet open the same region.
    // Give the entry and each prior anchor a default page of separation
    // (in decoded instructions, not a guess at the folded output length).
    auto covered=[&](const Op *after) {
        constexpr std::ptrdiff_t margin=default_native_limit-1;
        if (run-begin<=margin) return true;
        const auto lo=(run-margin)->ip, hi=(after-1+std::min(end-after,margin))->ip;
        return std::any_of(rows.begin(),rows.end(),[&](const auto &r){return lo<=r.rva && r.rva<=hi;});
    };
    auto finish=[&](const Op *after) {
        if (pending && (!supplement || !covered(after))) cycle=pending;
        run=after;
        pending=nullptr;
    };
    for (auto op=begin;op!=end;++op) {
        // Interrupt recovery may include a putative continuation.
        if (op->interrupt) return rows;
        if (op!=begin && !fall(op-1)) finish(op);
        if (!supplement && op->flow==Flow::Stop) {
            ZydisDecodedInstruction ins;
            if (intel_decoder().read(image.at(op->ip,true),ins,nullptr) && ins.length==op->length &&
                ins.mnemonic==ZYDIS_MNEMONIC_RET) {
                if (!first_ret) first_ret=op;
                last_ret=op;
            }
        }
        if ((op->flow!=Flow::Conditional && op->flow!=Flow::Jump) || op->target==UINT32_MAX) continue;
        if (op->target<=op->ip) {
            // Every step heading back to this source is a decoded
            // fall-through edge. An earlier RET or gap breaks the proof.
            const auto *best=pending ? pending : cycle;
            if (op->target>=run->ip && (!best || op->ip-op->target>best->ip-best->target) && at(op->target))
                pending=op;
        } else if (!supplement && op->target!=op->ip+op->length &&
                   (!join || op->target-op->ip>join->target-join->ip)) {
            // A direct edge and a different incoming fall-through. Do not
            // count call labels or assume that both paths will execute.
            const auto *dest=at(op->target);
            if (dest && dest!=begin && fall(dest-1)) {
                join=op;
                other=dest-1;
            }
        }
    }
    finish(end);
    auto add=[&](std::uint32_t ip,std::string text) {
        for (auto &row:rows) if (row.rva==ip) {
            row.text+="; "+text;
            return;
        }
        if (supplement || rows.size()<4) rows.push_back({ip,std::move(text)});
    };
    // Existing switch indexes and destination row numbers are immutable.
    // Only a separate cycle may consume one remaining outline slot.
    // A proven return path can qualify one of the old edge descriptions.
    if (supplement) {
        const auto edges=rows.size();
        if (cycle) add(cycle->target,"CFG cycle: back from +0x"+hex_rva(cycle->ip));
        if (rows.size()<8) annotate_return_edge(image,code,std::span<NativeLine>(rows).first(edges),at);
        return rows;
    }
    // Open the guard, not a bare indirect jump stripped of its setup.
    // Require the guard to resolve to this exact table for @N[index].
    for (const auto &[jump,table]:code.switches) {
        if (table.possible() || table.targets.size()<2 || table.targets.size()>3 || !at(jump) ||
            !at(table.proof_start) || lookup(code.switches,table.proof_start)!=&table ||
            std::all_of(table.targets.begin(),table.targets.end(),[&](auto ip){return ip==table.targets.front();}) ||
            !std::all_of(table.targets.begin(),table.targets.end(),at)) continue;
        add(table.proof_start,"switch "+table.selector+"[0.."+std::to_string(table.targets.size()-1)+"] at +0x"+hex_rva(jump));
        break;
    }
    if (cycle) add(cycle->target,"CFG cycle: back from +0x"+hex_rva(cycle->ip));
    if (join) add(join->target,"join from +0x"+hex_rva(join->ip)+" and +0x"+hex_rva(other->ip)+" (fall-through)");
    if (!first_ret || (rows.empty() && first_ret==last_ret)) return rows;
    // Open the last few instructions of a straight exit block, not the
    // start of a possibly enormous predecessor. Never back up past a label.
    for (const auto *ret:{first_ret,last_ret}) {
        auto start=ret;
        while (start!=begin && ret-start<4 && start[-1].flow==Flow::Next && fall(start-1) &&
               !std::binary_search(code.labels.begin(),code.labels.end(),start->ip)) --start;
        add(start->ip,"return path: ret +0x"+hex_rva(ret->ip));
        if (first_ret==last_ret) break;
    }
    return rows;
}
} // namespace dfa::native
