#include "native_call_predecessors.hpp"
#include "native_dispatch_targets.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
// This is a projection of call-site evidence. It owns no global xref
// edges. In particular, targets from two calls through the same register
// must never be joined into a single set for that register.
std::optional<NativeAnswer> target_page(const Image &image,FlowSession &flow,FlowRange range,std::uint32_t at,
                                        unsigned limit,unsigned skip,bool source_map) {
    const bool entry=at==range.start;
    const auto *body=flow.body_listing(range,true);
    if (!body) return {};
    // Incremental linkers commonly export a single unconditional jump.
    // Follow it only for an explicit entry expansion to another
    // function. Ordinary explanations still show the physical jump.
    if (entry && body->ops.size()==1) {
        const auto op=body->ops.front();
        if (op.ip==at && op.flow==Flow::Jump && op.target!=UINT32_MAX && op.target!=at) {
            const auto span=image.function_home(op.target);
            // Leaf methods may have a verified type but no unwind record.
            // Treat an unbounded direct destination like querying that
            // same address explicitly. Never enter another body's middle.
            if ((span && span->first==op.target) || (!span && !image.at(op.target,true).empty())) {
                range={op.target,span ? std::optional{span->second} : std::nullopt};
                body=flow.body_listing(range,true);
                if (!body) return {};
            }
        }
    }
    NativeAnswer result;
    bool found=false;
    auto emit=[&](std::uint32_t site,std::uint32_t target,auto label) {
        found=true;
        if (skip) { --skip; return; }
        if (result.lines.size()>=limit) { result.limited=true; return; }
        std::string text;
        if (entry) text="+0x"+hex_rva(site)+" ";
        text+=label();
        result.lines.push_back({target,std::move(text)});
        if (source_map) {
            result.lines.back().has_sources=true;
            result.sources.push_back({{site},{1}});
        }
    };

    CallPredecessors saved;
    std::array<std::uint32_t,64> sites;
    unsigned count=0;
    auto flush=[&](bool more) {
        if (!count || result.limited) return;
        std::vector<CallCases> bindings(count);
        callback_page(image,range.start,*body,std::span(sites).first(count),saved,more,nullptr,bindings);
        for (unsigned i=0;i<count && !result.limited;++i) {
            const auto &binding=bindings[i];
            if (!binding.callback) continue;
            for (const auto &row:binding.rows)
                emit(sites[i],row.target,[&] {
                    return "callback via +0x"+hex_rva(binding.jump)+(binding.optional ? " if reached" : "");
                });
        }
        count=0;
    };
    for (const auto &op:body->ops) {
        if (result.limited) break;
        if (!entry && op.ip!=at) continue;
        if (op.flow==Flow::Call && op.target!=UINT32_MAX) {
            if (!entry) break; // the exact direct call has already been queried
            sites[count++]=op.ip;
            if (count==sites.size()) flush(true);
            continue;
        }
        if (op.flow!=Flow::Call && op.flow!=Flow::IndirectJump) continue;
        const auto table=body->conditional_tables.find(op.ip);
        if (entry && table!=body->conditional_tables.end() && !table->second.preview.mappings.rows.empty()) {
            flush(true);
            const auto &map=table->second.preview.mappings;
            for (const auto &[key,target]:map.rows) {
                if (result.limited) break;
                emit(op.ip,target,[&] {
                    if (map.storage && !map.storage->initial_condition.empty()) return map.storage->initial_condition;
                    std::string row=map.writers ? "if write +0x" : map.descriptors ? "if descriptor +0x" : "if vptr=+0x";
                    row+=hex_rva(key);
                    if (map.writers) row+=" retained";
                    else if (map.descriptors) row+=" unchanged";
                    else {
                        if (const auto name=xref::vptr_name(image,key);!name.empty()) row+=" "+name;
                        if (map.storage && std::binary_search(map.storage->matches.begin(),map.storage->matches.end(),key))
                            row+=" inline at +0x"+hex_rva(map.storage->guard);
                    }
                    if (map.local_elf) row+=" if locally bound";
                    if (map.abi) row+=" (ABI)";
                    if (map.spill) row+=" if saved slot unchanged";
                    return row;
                });
            }
            continue;
        }
        const auto p=body->transfers.find(op.ip);
        if (p==body->transfers.end() || !p->second.choices) continue;
        flush(true);
        const auto &choices=*p->second.choices;
        for (auto dst:choices.targets) {
            if (result.limited) break;
            emit(op.ip,dst,[&] {
                if (choices.first_if.empty() || choices.targets.size()!=2) return std::string("alternative");
                if (dst==choices.targets.front()) return "if "+choices.first_if;
                return "unless "+choices.first_if;
            });
        }
    }
    flush(false);
    if (!found) return {};
    result.scope=entry ? "conditional targets in +0x"+hex_rva(range.start) : "conditional targets at +0x"+hex_rva(at);
    if (range.start!=at && entry) result.scope+=" via +0x"+hex_rva(at);
    if (!body->partial.empty()) result.scope+="; partial: "+body->partial;
    return result;
}
} // namespace dfa::native
