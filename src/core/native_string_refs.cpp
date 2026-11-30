#include "native_refs.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_xref_indirect.hpp"

namespace dfa::native {
ReferenceIndex::RelocatedPointers::RelocatedPointers(const Image &image) {
    const auto dir = image.xref_dirs.relocations;
    if (!dir.present) return;
    auto bytes = image.at(dir.rva);
    partial = bytes.size() < dir.size;
    bytes = bytes.first(std::min<std::size_t>(dir.size, bytes.size()));
    xref::FilePointers pointers(image, false);
    std::size_t budget = 2u << 20;
    while (bytes.size() >= 8) {
        const auto page = xref::load_word<std::uint32_t>(bytes.data());
        const auto size = xref::load_word<std::uint32_t>(bytes.data()+4);
        if ((page & 4095) || size < 8 || size % 4 || size > bytes.size() || size/2 > budget) break;
        budget -= size/2;
        for (std::size_t i = 8; i < size; i += 2) {
            const auto fixup = xref::load_word<std::uint16_t>(bytes.data()+i);
            if (fixup >> 12 != 10) continue;
            const auto slot = page + (fixup & 4095u);
            if (const auto target = pointers.get(slot)) {
                by_target.emplace_back(*target, slot);
                slots.push_back(slot);
            }
        }
        bytes = bytes.subspan(size);
    }
    partial |= !bytes.empty();
    std::sort(by_target.begin(), by_target.end());
    by_target.erase(std::unique(by_target.begin(),by_target.end()),by_target.end());
    std::sort(slots.begin(),slots.end());
    slots.erase(std::unique(slots.begin(),slots.end()),slots.end());
}

namespace {
// A load directly following this verified LEA reads base + 8*index.
// The result states the index needed to read the slot, never its runtime value.
std::optional<std::uint32_t> indexed_load(const Image &image, std::uint32_t ip, std::uint32_t base) {
    const auto bytes = image.at(ip, true);
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    const auto &decoder = intel_decoder();
    if (!decoder.read(bytes,ins,op) || ins.mnemonic != ZYDIS_MNEMONIC_LEA ||
        op[0].type != ZYDIS_OPERAND_TYPE_REGISTER || op[0].size != 64 ||
        op[1].type != ZYDIS_OPERAND_TYPE_MEMORY || op[1].mem.base != ZYDIS_REGISTER_RIP ||
        std::int64_t(ip)+ins.length+op[1].mem.disp.value != base) return {};
    const auto reg = op[0].reg.value;
    const auto size = ins.length;
    if (!decoder.read(bytes.subspan(size),ins,op) || ins.mnemonic != ZYDIS_MNEMONIC_MOV ||
        op[1].type != ZYDIS_OPERAND_TYPE_MEMORY || op[1].size != 64 || op[1].mem.base != reg ||
        op[1].mem.index == ZYDIS_REGISTER_NONE || op[1].mem.index == reg || op[1].mem.scale != 8 ||
        op[1].mem.disp.value || op[1].mem.segment == ZYDIS_REGISTER_FS || op[1].mem.segment == ZYDIS_REGISTER_GS)
        return {};
    return ip + size;
}
}

NativeAnswer ReferenceIndex::string_uses(const Image &image, const std::filesystem::path &cache,
                                        std::uint32_t hit, bool wide, std::uint32_t limit, std::uint32_t skip) {
    NativeAnswer answer;
    const auto owner = image.string_start(hit,wide);
    bool code_found = false;
    auto group = [&](std::uint32_t target, std::string suffix) {
        if (answer.lines.size() > limit) return;
        // Most interactive queries are the first page. Count a preceding
        // group only when a page begins past its last result.
        if (skip && find(image,cache,target,1,skip-1).lines.empty()) {
            std::uint32_t lo = 0, hi = skip-1;
            while (lo < hi) {
                const auto mid = lo+(hi-lo)/2;
                if (find(image,cache,target,1,mid).lines.empty()) hi=mid;
                else lo=mid+1;
            }
            code_found |= lo != 0;
            skip -= lo;
            return;
        }
        auto page = find(image,cache,target,limit+1-static_cast<unsigned>(answer.lines.size()),skip);
        code_found |= skip || !page.lines.empty();
        skip = 0;
        answer.partial_xref |= page.partial_xref;
        if (answer.scope.empty()) answer.scope = std::move(page.scope);
        for (auto &line : page.lines) {
            line.text += suffix;
            answer.lines.push_back(std::move(line));
        }
    };
    group(hit, {});
    if (owner && *owner != hit) group(*owner, " (string start +0x"+hex_rva(*owner)+")");
    if (answer.scope.empty()) {
        auto first = find(image,cache,hit,1,0);
        answer.scope = std::move(first.scope);
        answer.partial_xref |= first.partial_xref;
    }
    if (!code_found && owner) {
        if (!pointers_) pointers_.emplace(image);
        const auto &p = *pointers_;
        const auto emit = [&](std::uint32_t rva, std::string text) {
            if (skip) --skip;
            else answer.lines.push_back({rva,std::move(text)});
        };
        const auto slots_for = [&](std::uint32_t target) {
            auto it = std::lower_bound(p.by_target.begin(),p.by_target.end(),std::pair{target,0u});
            for (; it != p.by_target.end() && it->first==target && answer.lines.size()<=limit; ++it) {
                const auto slot = it->second;
                emit(slot,"pointer to string +0x"+hex_rva(target));
                for (unsigned n=0; n<128 && n<=slot/8 && answer.lines.size()<=limit; ++n) {
                    const auto base=slot-n*8;
                    if (!std::binary_search(p.slots.begin(),p.slots.end(),base)) break;
                    auto refs=find(image,cache,base,16,0);
                    for (const auto &ref:refs.lines) {
                        if (ref.text != "address") continue;
                        if (const auto load=indexed_load(image,ref.rva,base)) {
                            emit(*load,"table +0x"+hex_rva(base)+" reads slot +0x"+hex_rva(slot)+
                                 " if index="+std::to_string(n));
                            if (answer.lines.size()>limit) break;
                        }
                    }
                }
            }
        };
        slots_for(hit);
        if (*owner != hit) slots_for(*owner);
        answer.scope += "; read-only DIR64 slots; bounded indexed-load search";
        if (p.partial) { answer.partial_xref = true; answer.scope += "; partial relocations"; }
    }
    answer.limited = answer.lines.size()>limit;
    if (answer.limited) answer.lines.resize(limit);
    return answer;
}
} // namespace dfa::native
