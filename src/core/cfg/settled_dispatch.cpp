#include "settled_dispatch.hpp"
#include "../native_xref_step.hpp"
#include "../native_xref_request.hpp"
#include "../native_elf.hpp"
#include <algorithm>
#include <bit>

namespace dfa::native::xref {
namespace {
// This is a rejection filter over the existing instruction starts. It
// cannot certify a table. The forward solver still proves stack depth,
// byte ranges and reachability before any pending status is discharged.
bool eligible_writes(const Image &image,InstructionStarts &visited,std::uint32_t first,std::uint32_t end,
                     unsigned &work) {
    const auto code=image.at(first,true);
    for (std::uint64_t pos=first;pos<end;pos=(pos&~UINT64_C(63))+64) {
        const auto hi=static_cast<unsigned>(std::min<std::uint64_t>(63,end-1-(pos&~UINT64_C(63))));
        const auto mask=(UINT64_MAX<<(pos%64)) & (UINT64_MAX>>(63-hi));
        auto starts=visited.word(static_cast<std::uint32_t>(pos))&mask;
        while (starts) {
            if (!work) return false;
            --work;
            const auto ip=static_cast<std::uint32_t>(pos&~UINT64_C(63))+std::countr_zero(starts);
            starts&=starts-1;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (ip-first>=code.size() || !intel_decoder().read_data_selected(code.subspan(ip-first),ins,ops) ||
                ins.length>end-ip) return false;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=ops[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (i>=ins.operand_count_visible &&
                    (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.mnemonic==ZYDIS_MNEMONIC_PUSH)) continue;
                if (bit_string_index(ins,ops) || ins.address_width!=64 || !v.size ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || v.mem.index!=ZYDIS_REGISTER_NONE ||
                    (v.mem.base!=ZYDIS_REGISTER_RSP && v.mem.base!=ZYDIS_REGISTER_RBP &&
                     v.mem.base!=ZYDIS_REGISTER_RIP)) return false;
            }
        }
    }
    return true;
}
}

void SettledDispatch::remember(U32 ip,const SwitchTable &table) {
    auto &record=sites.emplace_back(Record{table.proof_start,ip,table.partial_paths,absent});
    if (table.targets.empty() || table.prefix || table.roots_only || table.stack_candidate ||
        table.targets.size()>=words-values.size() || !std::ranges::is_sorted(table.targets)) return;
    record.offset=static_cast<U32>(values.size());
    values.push_back(static_cast<U32>(table.targets.size()));
    values.insert(values.end(),table.targets.begin(),table.targets.end());
}

bool SettledDispatch::covers(const Image &image,TransferFlow &flow,InstructionStarts &visited,FilePointers &slots,
                             const TransferPaths::Previous &previous,std::span<const Record> group,
                             U32 start,U32 end,unsigned &work) const {
    if (image.go_code(start) || !image.readonly_section(start,end-start,true) ||
        !image.contiguous_code(start,end-start) || !image.loader_unchanged(start,end-start) ||
        (image.is_elf() && elf_eh_frame(image,start,end))) return false;
    if (!eligible_writes(image,visited,start,end,work)) return false;
    std::map<U32,SwitchTable> tables;
    SwitchFacts facts{SwitchFacts::Scope::Scratch};
    const SwitchInput audit{UINT32_MAX,0,work};
    facts.input=&audit;
    for (const auto &site:group) {
        if (site.offset==absent || !work) return false;
        // Reconstruct physical order including aliased cases. Both the
        // provisional and final interpretations must name the same set.
        auto table=switch_at(image,site.jump,start,end,previous,SwitchView::Closure,&tables,&facts);
        if (!table || !table->loop || table->prefix || table->roots_only || table->stack_candidate ||
            !table->other_local.empty() || table->remap_load || table->masked_extent ||
            !table->backing_bytes || table->targets.empty() || table->targets.size()>slots_per_table ||
            table->proof_start!=site.begin || site.alternate>table->loop->header ||
            table->loop->load!=table->table_load || !image.loader_unchanged(table->backing,table->backing_bytes))
            return false;
        const auto expected=std::span(values).subspan(site.offset+1,values[site.offset]);
        auto same=[&](auto &list) {
            std::ranges::sort(list);
            const auto unique=std::ranges::unique(list);
            return std::equal(list.begin(),unique.begin(),expected.begin(),expected.end());
        };
        auto targets=table->targets;
        if (expected.front()<start || expected.back()>=end || !same(targets)) return false;
        table->partial_paths=true;
        facts.adding(*table);
        if (!tables.emplace(site.jump,std::move(*table)).second) return false;
    }
    // A register proof alone cannot account for an open sibling that
    // could jump past the guard. Require the entire forward walk first.
    std::vector<std::uint8_t> checked;
    if (!verified_switch_body(image,start,end,tables,checked,work) ||
        !flow.single_entry_switch(image,visited,start,end,0,checked)) return false;
    for (const auto &site:group) {
        const auto tr=near_transfer(image.at(site.jump,true));
        if (!tr.length || tr.call || tr.reg<0) return false;
        auto result=flow.resolve(image,slots,site.jump,{tr.reg},previous);
        if (!result.imports.empty()) return false;
        const auto expected=std::span(values).subspan(site.offset+1,values[site.offset]);
        std::ranges::sort(result.values);
        const auto unique=std::ranges::unique(result.values);
        if (!std::includes(expected.begin(),expected.end(),result.values.begin(),unique.begin()) ||
            (result.complete && !std::equal(result.values.begin(),unique.begin(),expected.begin(),expected.end())))
            return false;
    }
    return true;
}

void SettledDispatch::review(const Image &image,TransferFlow &flow,InstructionStarts &visited,FilePointers &slots,
                             const TransferPaths::Previous &previous) {
    if (image.dump || image.is_macho() || image.symbols) return;
    std::ranges::sort(sites,{},&Record::jump);
    unsigned bytes=index_bytes,remaining=proofs,work=visits;
    for (auto it=sites.begin();it!=sites.end() && remaining && work && bytes;) {
        if (!it->pending()) {++it;continue;}
        Request::check();
        const auto owner=image.runtime_piece(it->jump);
        if (!owner || (!image.is_elf() && !owner->win64_unwind) || owner->handler || owner->handler_flags ||
            owner->begin!=owner->entry || owner->end!=owner->entry_end ||
            owner->begin>it->jump || owner->end<=it->jump) {++it;continue;}
        const auto start=owner->begin,end=owner->end;
        const auto first=std::ranges::lower_bound(sites.begin(),it,start,{},&Record::jump);
        it=std::ranges::lower_bound(it,sites.end(),end,{},&Record::jump);
        const std::span group(first,it);
        if (group.size()>siblings || group.size()>remaining || end-start>body_bytes || end-start>bytes) continue;
        bytes-=end-start;
        remaining-=static_cast<unsigned>(group.size());
        if (covers(image,flow,visited,slots,previous,group,start,end,work))
            for (auto &site:group) site.closed=true;
    }
}
} // namespace dfa::native::xref
