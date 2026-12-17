#pragma once
#include "native_function.hpp"

namespace dfa::native {
// Optional presentation refinement for small, closed ordinary CFGs. The
// old physically witnessed backward edge is not changed or reinterpreted.
inline std::uint32_t cycle_entry(const FunctionCode &code,std::uint32_t start,
                                 std::uint32_t head,std::uint32_t latch) {
    if (code.ops.size()>512 || code.ops.begin()->first!=start || !code.switches.empty()) return head;
    constexpr unsigned missing=UINT32_MAX;
    struct Site {
        std::uint32_t ip;
        std::array<unsigned,2> successors{missing,missing};
        std::vector<unsigned> predecessors;
        bool call=false;
    };
    std::vector<Site> graph;
    graph.reserve(code.ops.size());
    for (const auto &[ip,op]:code.ops) {
        if (ip!=start && op.non_branch_entry) return head;
        graph.push_back({ip});
    }
    const auto find=[&](std::uint32_t ip) {
        const auto it=std::lower_bound(graph.begin(),graph.end(),ip,
            [](const auto &slot,auto rva){return slot.ip<rva;});
        return it!=graph.end() && it->ip==ip ? static_cast<unsigned>(it-graph.begin()) : missing;
    };
    const auto link=[&](unsigned from,unsigned to) {
        if (to==missing) return false;
        auto &list=graph[from].successors;
        if (list[0]==to) return true;
        list[list[0]==missing ? 0 : 1]=to;
        graph[to].predecessors.push_back(from);
        return true;
    };
    unsigned i=0;
    for (const auto &[ip,op]:code.ops) {
        const auto at=i++;
        const auto cat=op.ins.meta.category;
        graph[at].call=cat==ZYDIS_CATEGORY_CALL;
        if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!op.direct || !op.destination || !op.ins.raw.imm[0].is_relative ||
                !link(at,find(*op.direct))) return head;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR) continue;
        }
        if (op.no_return || terminal_instruction(op.ins,0)) continue;
        const auto next=std::uint64_t(ip)+op.ins.length;
        if (next>UINT32_MAX || i==graph.size() || graph[i].ip!=next || !link(at,i)) return head;
    }
    const auto walk=[&](unsigned from,bool reverse) {
        std::vector<bool> seen(graph.size());
        std::vector<unsigned> todo{from};
        seen[from]=true;
        for (std::size_t j=0;j<todo.size();++j) {
            const auto &node=graph[todo[j]];
            const auto visit=[&](unsigned v) {
                if (v!=missing && !seen[v]) {seen[v]=true;todo.push_back(v);}
            };
            if (reverse) for (auto v:node.predecessors) visit(v);
            else for (auto v:node.successors) visit(v);
        }
        return seen;
    };
    const auto h=find(head),tail=find(latch);
    if (h==missing || tail==missing) return head;
    const auto reach=walk(0,false),from=walk(h,false),to=walk(h,true);
    if (!reach[h] || !from[tail] || !to[tail]) return head;
    const auto inside=[&](unsigned v){return from[v] && to[v];};
    if (inside(0)) return head;
    unsigned entry=missing,total=0;
    for (unsigned v=0;v<graph.size();++v) {
        if (!inside(v)) continue;
        if (graph[v].call) return head;
        ++total;
        for (auto u:graph[v].predecessors) {
            if (!reach[u] || inside(u)) continue;
            if (entry!=missing && entry!=v) return head;
            entry=v;
        }
    }
    if (entry==missing || entry==h || graph[entry].ip<head || graph[entry].ip>latch) return head;
    // If another cycle survives removal of the entry, this could be
    // an enclosing SCC. Do not replace an inner-loop bookmark.
    std::vector<unsigned> degree(graph.size()), ready;
    for (unsigned v=0;v<graph.size();++v) {
        if (!inside(v) || v==entry) continue;
        for (auto u:graph[v].predecessors) if (u!=entry && inside(u)) ++degree[v];
        if (!degree[v]) ready.push_back(v);
    }
    for (std::size_t j=0;j<ready.size();++j)
        for (auto v:graph[ready[j]].successors)
            if (v!=missing && v!=entry && inside(v) && !--degree[v]) ready.push_back(v);
    return ready.size()+1==total ? graph[entry].ip : head;
}

// Only physical instructions prove a cycle. The compact row layout is used
// separately to decide whether a shortcut buys anything over one "next".
// An existing table outline takes priority at the caller. Do not compete
// with uncertain dispatch or a table in the initial reading window.
inline std::array<std::uint32_t,5> cycle_rvas(const FunctionCode &code,FunctionBody &body,std::uint32_t start) {
    if (!code.back_edge || !code.bound || code.inferred || code.fragment || code.windowed ||
        code.overlap || !code.partial.empty() || code.resume_rva ||
        !code.jumps.empty()) return {};
    for (const auto &[ip,table]:code.switches)
        if (table.prefix || table.possible()) return {};
    const auto grouped=!body.compact_rows.empty();
    const auto size=grouped ? body.compact_rows.size() : body.rows.size();
    constexpr auto visible=2*default_native_limit;
    if (size<=visible) return {};
    auto row_at=[&](std::size_t i) -> const BodyRow & {
        return grouped ? body.compact_at(body.compact_rows[i]) : body.rows[i];
    };
    auto anchor=[&](std::size_t i) { return row_at(i).rva; };
    if (!code.switches.empty()) {
        for (unsigned i=0;i<visible;++i) {
            const auto &row=row_at(i);
            if (row.kind==BodyRowKind::SwitchPage || code.switches.contains(row.rva)) return {};
        }
    }
    // The first two pages may contain reordered rows from either arm.
    auto seen=[&](std::uint32_t head,std::uint32_t latch) {
        for (unsigned i=0;i<visible;++i) {
            const auto ip=anchor(i);
            if (head<=ip && ip<=latch) return true;
        }
        return false;
    };
    struct Candidate {
        std::uint32_t latch=0;
        std::size_t physical_row=SIZE_MAX;
        const FunctionOp *destination=nullptr;
    };
    std::map<std::uint32_t,Candidate> cycles;
    std::uint64_t after=UINT64_MAX;
    std::uint32_t run=0;
    bool alternate_entry=false;
    // Separate fallback for an already structured loop whose decoded normal
    // path crosses a direct call. It never competes with an existing outline.
    std::map<std::uint32_t,Candidate> call_cycles;
    std::uint64_t call_after=UINT64_MAX;
    std::uint32_t call_run=0, call_at=0;
    for (const auto &[ip,op]:code.ops) {
        // link_targets and local_call_entries share this landing bit.
        alternate_entry|=op.non_branch_entry;
        const auto cat=op.ins.meta.category;
        if (cat==ZYDIS_CATEGORY_INTERRUPT) return {};
        if (ip!=after) run=ip;
        after=std::uint64_t(ip)+op.ins.length;
        if (after>*code.bound) return {};
        // link_targets only supplies destination for an exact decoded
        // address. A folded comparison or a moved latch is not an edge.
        if ((cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) &&
            op.direct && op.destination && op.ins.raw.imm[0].is_relative &&
            *op.direct>=run && *op.direct<ip && !seen(*op.direct,ip)) {
            auto &cycle=cycles[*op.direct];
            cycle.latch=ip; // last qualifying latch for this head
            cycle.destination=op.destination;
        }
        if (op.no_return || cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_UNCOND_BR ||
            terminal_instruction(op.ins,0)) after=UINT64_MAX;

        // The original physical direct edge, not a rendered latch or a
        // shared behind-the-caller RET, must close the contiguous path.
        if (ip!=call_after || op.incoming) {
            call_run=ip;
            call_at=0;
        }
        call_after=std::uint64_t(ip)+op.ins.length;
        if (cat==ZYDIS_CATEGORY_COND_BR && op.loop_latch && op.direct &&
            op.destination && op.destination->loop_head && op.ins.raw.imm[0].is_relative &&
            *op.direct>=call_run && call_at && *op.direct<=call_at && call_at<ip &&
            *op.direct<ip && !seen(*op.direct,ip))
            call_cycles[*op.direct]={ip,SIZE_MAX,op.destination};

        if (cat==ZYDIS_CATEGORY_CALL && !op.no_return && !op.linked() && op.direct &&
            op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && op.ins.opcode==0xe8 &&
            op.ins.length==5 && op.ins.raw.imm[0].is_relative &&
            (*op.direct<start || *op.direct>=*code.bound))
            call_at=ip; // structural normal fall-through, not proof of return
        else if (op.no_return || cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR ||
                 cat==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(op.ins,0))
            call_after=UINT64_MAX;
    }
    const auto call_only=cycles.empty() && !alternate_entry && !body.split_entry && code.switches.empty();
    if (call_only) cycles.swap(call_cycles);
    if (cycles.empty()) return {};
    // A hidden head is not an anchor. Prefer the widest witnessed span;
    // break ties in actual display order, not by a source-level guess.
    std::uint32_t head=0,latch=0;
    std::size_t first_row=0;
    for (auto i=visible;i<size;++i) {
        const auto found=cycles.find(anchor(i));
        if (found==cycles.end()) continue;
        auto &candidate=found->second;
        // A do/label row can share the loop head RVA yet be the final
        // row of a different page. Navigation here locates the actual op.
        if (row_at(i).op==candidate.destination && candidate.physical_row==SIZE_MAX)
            candidate.physical_row=i;
        if ((!call_only || row_at(i).op==candidate.destination) &&
            candidate.latch-found->first>latch-head) {
            head=found->first;
            latch=candidate.latch;
            first_row=i;
        }
    }
    auto target=head;
    if (latch && !call_only && !body.split_entry) {
        const auto entry=cycle_entry(code,start,head,latch);
        for (auto i=visible;entry!=head && i<size;++i)
            if (anchor(i)==entry) {target=entry;break;}
    }
    // A second bookmark buys a separate page, not a second spelling for
    // an overlapping loop or a nearby row. Preserve the primary bookmark.
    // Compute pages using the prior layout, with its one outline row.
    std::uint32_t second_head=0,second_latch=0;
    auto second_row=SIZE_MAX;
    if (latch && !call_only && !body.split_entry && target==head && code.switches.empty() &&
        !alternate_entry) {
        for (const auto &[ip,candidate]:cycles) {
            if (ip<=latch || candidate.physical_row==SIZE_MAX ||
                (candidate.physical_row+1)/default_native_limit <= (first_row+1)/default_native_limit ||
                candidate.physical_row>=second_row) continue;
            second_head=ip;
            second_latch=candidate.latch;
            second_row=candidate.physical_row;
        }
    }
    return {target,head,latch,second_head,second_latch};
}

inline std::optional<NativeLine> rich_cycle(const FunctionCode &code,FunctionBody &body,std::uint32_t start) {
    // Only called after all first-Explain layout changes. The row text
    // is deliberately not cached: annotations belong to each answer.
    if (!body.preview_cycle) body.preview_cycle=cycle_rvas(code,body,start);
    const auto [anchor,head,latch,second_head,second_latch]=*body.preview_cycle;
    if (!latch) return {}; // A backward edge has latch > head, even for head 0.
    if (anchor!=head)
        return NativeLine{anchor,"CFG cycle: entry +0x"+hex_rva(anchor)+
                                 "; back from +0x"+hex_rva(latch)+" to +0x"+hex_rva(head)};
    return NativeLine{head,"CFG cycle: back from +0x"+hex_rva(latch)};
}
inline std::optional<NativeLine> secondary_rich_cycle(const FunctionBody &body) {
    if (!body.preview_cycle) return {};
    const auto &points=*body.preview_cycle;
    if (!points[4]) return {};
    return NativeLine{points[3],"CFG cycle: back from +0x"+hex_rva(points[4])};
}
} // namespace dfa::native
