#include "candidate_arms.hpp"
#include "../native_function.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
struct Candidate {
    std::uint32_t ip,index;
    std::string indices;
};
using Budget=ArmPreviewBudget;
}
// Reuse the conditional selector and ordinary fragment renderer. No arm
// enters the primary instruction map, history, ABI analysis or xref index.
void append_candidate_arms(const Image &image,FlowSession &flow,FlowRange range,NativeAnswer &out,
                           unsigned limit,unsigned skip,bool mapped) {
    if (!range.end || *range.end<=range.start || *range.end-range.start>Budget::bytes ||
        !out.arm_site || out.resume_rva || out.limited || out.selected_page_skip || !out.error.empty()) return;
    const auto table=flow.table_cases(range,out.arm_site,Budget::slots,0);
    if (!table || table->limited || table->lines.empty()) return;
    std::vector<Candidate> unique;
    for (const auto &slot:table->lines) {
        std::string error;
        const auto target=flow.case_target(range,out.arm_site,slot.state_value,error);
        if (!target || !target->conditional || target->separate || target->conditional_base ||
            target->replacement>=0 || target->abi_table || target->abi_index || target->abi_from>=0 ||
            target->ip!=slot.rva || target->ip<=out.arm_site || target->ip>=*range.end) continue;
        const auto position=flow.position(range,slot.rva);
        if (position==InstructionPosition::Start || position==InstructionPosition::Interior ||
            position==InstructionPosition::Fallthrough) continue;
        auto same=std::ranges::find(unique,slot.rva,&Candidate::ip);
        if (same==unique.end()) unique.push_back({slot.rva,slot.state_value,std::to_string(slot.state_value)});
        else same->indices+=","+std::to_string(slot.state_value);
    }
    if (unique.empty()) return;
    out.scope+="; candidate arms only, selector range unproven; use indexed slots for full fragments";
    const auto first=skip>out.arm_base ? skip-out.arm_base : 0u;
    const auto used=out.arm_base>skip ? out.arm_base-skip : 0u;
    const auto room=limit>used+out.outline_rows ? limit-used-out.outline_rows : 0u;
    const auto site="0x"+hex_rva(out.arm_site);
    for (std::size_t n=first;n<unique.size();++n) {
        if (n-first>=room) {out.limited=true; break;}
        const auto &arm=unique[n];
        const auto selector=site+"["+std::to_string(arm.index)+"]";
        std::string text="if slot "+site+"["+arm.indices+"] (unproven): ";
        BodyFormat format{};
        format.source_map=mapped;
        format.split_blocks=true;
        auto fragment=explain_function(image,arm.ip,range.end,NativeMode::Explain,Budget::rows,0,
                                       nullptr,true,nullptr,format);
        NativeSourceMap sources;
        bool more=fragment.limited || fragment.resume_rva || !fragment.error.empty();
        std::size_t group=0;
        bool any=false;
        for (const auto &row:fragment.lines) {
            const auto *source=mapped && row.has_sources && group<fragment.sources.size() ?
                &fragment.sources[group++] : nullptr;
            if (row.rva<arm.ip || row.rva>=*range.end || row.text.size()+text.size()>Budget::characters ||
                (mapped && !source)) {more=true; break;}
            if (any) text+="; ";
            any=true;
            for (char c:row.text) {
                if (c=='\n') text+="; ";
                else text+=c;
            }
            if (source) sources.rvas.insert(sources.rvas.end(),source->rvas.begin(),source->rvas.end());
        }
        if (!any || more || fragment.scope.find("partial")!=std::string::npos) text+=" ... see "+selector;
        out.lines.push_back({.rva=arm.ip,.text=std::move(text),.comments_rendered=true,.has_sources=mapped});
        if (mapped) {
            if (sources.rvas.empty()) sources.rvas.push_back(arm.ip);
            sources.ends.push_back(static_cast<std::uint32_t>(sources.rvas.size()));
            out.sources.push_back(std::move(sources));
        }
    }
}
}
