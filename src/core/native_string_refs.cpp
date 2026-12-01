#include "native_refs.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_xref_indirect.hpp"
#include <bit>

namespace dfa::native {
struct ReferenceIndex::RelocatedPointers {
    static constexpr std::uint32_t missing = UINT32_MAX;
    using Bitmap = std::array<std::uint64_t, 64>;
    struct Page {
        std::uint32_t rva, unaligned = missing;
        std::uint32_t low = missing, high = 0;
        std::uint64_t regions = 0;
        std::array<std::uint64_t, 8> aligned{};
    };
    // A PE RVA has at most 2^20 pages. Even a very large relocation table
    // needs only one bit per aligned slot, independent of duplicate fixups.
    const Image &image;
    xref::FilePointers verified;
    std::vector<std::uint32_t> by_page;
    std::vector<Page> pages;
    std::vector<Bitmap> unaligned;
    struct CheckedPage {
        std::uint32_t rva = missing;
        Bitmap checked{}, valid{};
    };
    std::array<CheckedPage, 2> checked;
    struct Target {
        std::uint32_t rva = missing, loaded = missing;
        std::vector<std::uint32_t> pages, slots;
    };
    std::array<Target, 2> targets;
    struct BasePage {
        static constexpr unsigned capacity=64;
        std::uint32_t base=missing, skip=0;
        std::array<std::uint32_t,capacity> sites;
        unsigned count=0;
        bool more=false,partial=false;
    };
    std::vector<BasePage> bases;
    struct Position {
        unsigned group=0;
        std::uint32_t slot=0;
        unsigned distance=0;
        std::uint32_t reference=0;
        bool pointer=true;
    };
    struct Continuation {
        std::uint32_t hit,owner;
        std::uint64_t row;
        Position position;
    };
    std::optional<Continuation> next;
    bool partial = false;
    explicit RelocatedPointers(const Image &input);
    bool valid_slot(std::uint32_t slot);
    Target &select(std::uint32_t rva, unsigned group);
    const std::vector<std::uint32_t> &slots(Target &target, std::uint32_t page);

    static std::uint64_t region_bit(std::uint32_t target) {
        return UINT64_C(1) << ((target >> 16) & 63);
    }
    std::uint64_t raw(std::span<const std::uint8_t> bytes, std::uint32_t base, unsigned offset) const {
        if (offset + 8 <= bytes.size()) return xref::load_word<std::uint64_t>(bytes.data() + offset);
        bytes = image.at(base + offset);
        return bytes.size() < 8 ? 0 : xref::load_word<std::uint64_t>(bytes.data());
    }
    // Compare raw values first. Only matching slots incur loader/section
    // validation. Unaligned relocations can coexist with ordinary pointers.
    bool matches(const Page &page, std::uint32_t target, std::vector<std::uint32_t> *found) {
        const auto bytes = image.at(page.rva);
        const auto address = image.pe.image_base + target;
        auto test = [&](unsigned offset) {
            const auto slot = page.rva + offset;
            if (raw(bytes, page.rva, offset) != address || !valid_slot(slot)) return false;
            if (!found) return true;
            found->push_back(slot);
            return false;
        };
        for (unsigned i = 0; i < page.aligned.size(); ++i)
            for (auto bits = page.aligned[i]; bits; bits &= bits - 1)
                if (test(8 * (64 * i + std::countr_zero(bits)))) return true;
        if (page.unaligned != missing) {
            const auto &extra = unaligned[page.unaligned];
            for (unsigned i = 0; i < extra.size(); ++i)
                for (auto bits = extra[i]; bits; bits &= bits - 1)
                    if (test(64 * i + std::countr_zero(bits))) return true;
            if (found) std::sort(found->begin(), found->end());
        }
        return false;
    }
};

void ReferenceIndex::DeletePointers::operator()(RelocatedPointers *p) const { delete p; }

ReferenceIndex::RelocatedPointers::RelocatedPointers(const Image &input) : image(input), verified(input, false) {
    const auto dir = image.xref_dirs.relocations;
    if (!dir.present) return;
    auto bytes = image.at(dir.rva);
    partial = bytes.size() < dir.size;
    bytes = bytes.first(std::min<std::size_t>(dir.size, bytes.size()));
    by_page.resize((std::uint64_t(image.pe.image_size) + 4095) / 4096, missing);
    while (bytes.size() >= 8) {
        const auto base = xref::load_word<std::uint32_t>(bytes.data());
        const auto size = xref::load_word<std::uint32_t>(bytes.data()+4);
        if ((base & 4095) || size < 8 || size % 4 || size > bytes.size()) break;
        const auto block = bytes.first(size);
        bytes = bytes.subspan(size);
        if (base >= image.pe.image_size) continue;
        const auto contents = image.at(base);
        auto &index = by_page[base >> 12];
        Page *page = index == missing ? nullptr : &pages[index];
        for (std::size_t i = 8; i < size; i += 2) {
            const auto fixup = xref::load_word<std::uint16_t>(block.data()+i);
            if (fixup >> 12 != 10) continue;
            const auto offset = fixup & 4095u;
            const auto target = image.from_va(raw(contents, base, offset));
            if (!target || !*target) continue;
            if (!page) {
                index = static_cast<std::uint32_t>(pages.size());
                page = &pages.emplace_back(Page{base});
            }
            page->low = std::min(page->low, *target);
            page->high = std::max(page->high, *target);
            page->regions |= region_bit(*target);
            if ((offset & 7) == 0)
                page->aligned[offset / 512] |= UINT64_C(1) << ((offset / 8) % 64);
            else {
                if (page->unaligned == missing) {
                    page->unaligned = static_cast<std::uint32_t>(unaligned.size());
                    unaligned.emplace_back(Bitmap{});
                }
                unaligned[page->unaligned][offset / 64] |= UINT64_C(1) << (offset % 64);
            }
        }
    }
    partial |= !bytes.empty();
}

bool ReferenceIndex::RelocatedPointers::valid_slot(std::uint32_t slot) {
    const auto id = slot >> 12;
    if (id >= by_page.size() || by_page[id] == missing) return false;
    const auto &page = pages[by_page[id]];
    const unsigned offset = slot & 4095;
    const auto mask = UINT64_C(1) << (offset % 64);
    if ((offset & 7) == 0) {
        if (!(page.aligned[offset / 512] & (UINT64_C(1) << ((offset / 8) % 64)))) return false;
    } else if (page.unaligned == missing || !(unaligned[page.unaligned][offset / 64] & mask)) return false;
    auto &cache = checked[id % checked.size()];
    if (cache.rva != page.rva) {
        cache.checked.fill(0);
        cache.valid.fill(0);
        cache.rva = page.rva;
    }
    if (!(cache.checked[offset / 64] & mask)) {
        if (verified.get(slot)) cache.valid[offset / 64] |= mask;
        cache.checked[offset / 64] |= mask;
    }
    return (cache.valid[offset / 64] & mask) != 0;
}

auto ReferenceIndex::RelocatedPointers::select(std::uint32_t rva, unsigned group) -> Target & {
    auto &target = targets[group];
    if (target.rva == rva) return target;
    target.rva = rva;
    target.loaded = missing;
    target.pages.clear();
    const auto bit = region_bit(rva);
    for (const auto &page : pages)
        if (rva >= page.low && rva <= page.high && (page.regions & bit) && matches(page, rva, nullptr))
            target.pages.push_back(page.rva);
    if (!std::is_sorted(target.pages.begin(), target.pages.end())) std::sort(target.pages.begin(), target.pages.end());
    return target;
}

const std::vector<std::uint32_t> &ReferenceIndex::RelocatedPointers::slots(Target &target, std::uint32_t page) {
    if (target.loaded != page) {
        target.slots.clear();
        matches(pages[by_page[page >> 12]], target.rva, &target.slots);
        target.loaded = page;
    }
    return target.slots;
}

namespace {
// Follow a bounded straight-line table access. The upper bound comes from
// an unsigned check whose taken edge skips the load. The index can be copied
// or scaled between the check and the actual pointer read.
std::optional<std::pair<std::uint32_t,unsigned>> record_load(const Image &image,std::uint32_t lea,
                                                            std::uint32_t base,std::uint32_t slot,bool &outside_bound) {
    const auto range=image.function_range(lea);
    const auto start=range ? std::optional{range->first} : image.preceding_export(lea);
    if (!start || lea<*start || lea-*start>96) return {};
    const auto limit=range ? range->second : std::uint64_t(*start)+image.inferred_length(*start,128);
    struct Index { unsigned scale=0; std::uint64_t maximum=0; bool wide=false; };
    std::array<Index,16> regs{};
    auto id=[](ZydisRegister r) { return ZydisRegisterGetId(r); };
    auto gpr=[](const auto &v) { return v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        (ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR32 || ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64); };
    const auto &decoder=intel_decoder();
    int checked=-1,table_reg=-1;
    ZydisDecodedOperand stack{};
    unsigned checked_width=0;
    std::uint32_t compare_end=0;
    std::uint64_t max_index=0,exit=0;
    for (std::uint32_t ip=*start; ip<limit && ip-*start<128;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!decoder.read(image.at(ip,true),ins,v) || ins.length>limit-ip) return {};
        const auto next=ip+ins.length;
        const auto m=ins.mnemonic;
        // No data facts are live before CMP. Permit a normal straight-line
        // prologue, including a compiler spilling its argument to the frame.
        if (!compare_end && ip<lea && (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_MOV ||
            m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_LEA ||
            m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64)) {
            ip=next;
            continue;
        }
        if (exit && stack.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.operand_count_visible && gpr(v[0]) &&
            (v[0].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) && id(v[0].reg.value)==id(stack.mem.base)) return {};
        if (ip==lea) {
            if (m!=ZYDIS_MNEMONIC_LEA || !gpr(v[0]) || v[0].size!=64 || v[1].mem.base!=ZYDIS_REGISTER_RIP ||
                std::int64_t(next)+v[1].mem.disp.value!=base || !exit) return {};
            table_reg=id(v[0].reg.value);
            regs[table_reg]={};
        } else if (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !exit &&
                   (gpr(v[0]) || ((v[0].size==32 || v[0].size==64) && frame_slot(v[0],ins.address_width)))) {
            checked=gpr(v[0]) ? id(v[0].reg.value) : -1;
            stack=v[0];
            max_index=v[1].imm.value.u;
            checked_width=v[0].size;
            compare_end=next;
        } else if (!exit && compare_end==ip && checked_width && (m==ZYDIS_MNEMONIC_JNB || m==ZYDIS_MNEMONIC_JNBE) && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
            if (dest<=lea || max_index>UINT32_MAX || (m==ZYDIS_MNEMONIC_JNB && !max_index)) return {};
            exit=static_cast<std::uint64_t>(dest);
            max_index-=m==ZYDIS_MNEMONIC_JNB;
            if (checked>=0) regs[checked]={1,max_index,checked_width==64};
            // A 32-bit comparison establishes only the low half of the register.
            // Its value must be zero-extended before a 64-bit address can use it.
        } else if (exit && stack.type==ZYDIS_OPERAND_TYPE_MEMORY && m==ZYDIS_MNEMONIC_MOV && gpr(v[0]) &&
                   same_frame_slot(stack,v[1],ins.address_width)) {
            const auto dst=id(v[0].reg.value);
            if (dst==table_reg) return {};
            regs[dst]={1,max_index,true};
        } else if (table_reg>=0 && m==ZYDIS_MNEMONIC_MOV && gpr(v[0]) && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto &mem=v[1].mem;
            if (v[1].size!=64 || ins.address_width!=64 || mem.segment==ZYDIS_REGISTER_FS || mem.segment==ZYDIS_REGISTER_GS ||
                ZydisRegisterGetClass(mem.base)!=ZYDIS_REGCLASS_GPR64 || ZydisRegisterGetClass(mem.index)!=ZYDIS_REGCLASS_GPR64 || mem.disp.value<0 ||
                next>exit) return {};
            const auto mem_base=id(mem.base), mem_index=id(mem.index);
            if (mem_base!=table_reg && !(mem_index==table_reg && mem.scale==1)) return {};
            const auto &idx=regs[mem_base==table_reg ? mem_index : mem_base];
            const auto stride=idx.scale*mem.scale;
            if (!idx.wide || !stride) return {};
            const auto delta=std::int64_t(slot-base)-mem.disp.value;
            if (delta<0 || delta%stride || std::uint64_t(delta)/stride>idx.maximum) {
                outside_bound=true;
                return {};
            }
            return std::pair{ip,static_cast<unsigned>(delta/stride)};
        } else if ((ins.operand_count_visible==2 || (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3)) &&
                   gpr(v[0]) && (v[0].actions & ZYDIS_OPERAND_ACTION_WRITE)) {
            const auto dst=id(v[0].reg.value);
            if (dst==table_reg || !exit) return {};
            if (m==ZYDIS_MNEMONIC_MOV && gpr(v[1])) regs[dst]=regs[id(v[1].reg.value)];
            else if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 && gpr(v[1]) &&
                     v[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[2].imm.value.u<=1024) {
                regs[dst]=regs[id(v[1].reg.value)];
                regs[dst].scale*=static_cast<unsigned>(v[2].imm.value.u);
            }
            else if (m==ZYDIS_MNEMONIC_LEA && v[1].mem.base==v[1].mem.index && ZydisRegisterGetClass(v[1].mem.base)==ZYDIS_REGCLASS_GPR64 &&
                     ins.address_width==64 && !v[1].mem.disp.value) {
                regs[dst]=regs[id(v[1].mem.base)];
                regs[dst].scale*=1+v[1].mem.scale;
            } else if (m==ZYDIS_MNEMONIC_ADD && gpr(v[1]) && v[1].reg.value==v[0].reg.value) regs[dst].scale*=2;
            else if (m==ZYDIS_MNEMONIC_SHL && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v[1].imm.value.u<=6)
                regs[dst].scale<<=v[1].imm.value.u;
            else if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_XOR) regs[dst]={};
            else return {};
            if (regs[dst].scale>1024 || (v[0].size==32 && regs[dst].maximum*regs[dst].scale>UINT32_MAX)) return {};
            if (v[0].size==32) regs[dst].wide=true;
        } else return {};
        ip=next;
    }
    return {};
}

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
        string_table_uses(image,cache,hit,*owner,limit,skip,answer);
        return answer;
    }
    answer.limited = answer.lines.size()>limit;
    if (answer.limited) answer.lines.resize(limit);
    return answer;
}

void ReferenceIndex::string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,
                                       std::uint32_t owner,std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer) {
    if (!pointers_) pointers_.reset(new RelocatedPointers(image));
    auto &p=*pointers_;
    answer.scope+="; read-only DIR64 slots; bounded indexed-load search";
    if (p.partial) { answer.partial_xref=true; answer.scope+="; partial relocations"; }
    using Position=RelocatedPointers::Position;
    Position start;
    const auto next_row=std::uint64_t(skip)+limit;
    if (p.next && p.next->hit==hit && p.next->owner==owner && skip>=p.next->row) {
        start=p.next->position;
        skip-=static_cast<std::uint32_t>(p.next->row);
    }
    auto emit=[&](Position position,std::uint32_t rva,auto text) {
        if (skip) --skip;
        else if (answer.lines.size()<limit) answer.lines.push_back({rva,text()});
        else {
            answer.limited=true;
            p.next=RelocatedPointers::Continuation{hit,owner,next_row,position};
            return false;
        }
        return true;
    };
    // Neighbouring slots share up to 127 candidate bases. Only keep one
    // page per base; exceptionally popular tables can be resumed at any row.
    constexpr unsigned distance_limit=128;
    auto references=[&](std::uint32_t base,std::uint32_t first) -> const RelocatedPointers::BasePage & {
        if (p.bases.empty()) p.bases.resize(distance_limit);
        auto &page=p.bases[(base/8)%distance_limit];
        if (page.base!=base || page.skip!=first) {
            const auto refs=find(image,cache,base,static_cast<unsigned>(page.sites.size()),first);
            page.base=base;
            page.skip=first;
            page.count=static_cast<unsigned>(refs.lines.size());
            page.more=refs.limited;
            page.partial=refs.partial_xref;
            for (unsigned i=0;i<page.count;++i)
                page.sites[i]=refs.lines[i].text=="address" ? refs.lines[i].rva : UINT32_MAX;
        }
        answer.partial_xref|=page.partial;
        return page;
    };
    auto visit = [&](unsigned group, std::uint32_t target, std::uint32_t slot) {
        const bool resumed=group==start.group && slot==start.slot && !start.pointer;
        if (!resumed && !emit({group,slot},slot,[&]{return "pointer to string +0x"+hex_rva(target);})) return false;
        bool dense=true;
        for (unsigned n=0;n<distance_limit && n<=slot/8;++n) {
            const auto base=slot-n*8;
            dense = dense && p.valid_slot(base);
            if (!dense && !image.readonly_section(base,slot-base+8)) break;
            if (resumed && n<start.distance) continue;
            auto row=resumed && n==start.distance ? start.reference : 0u;
            for (;;) {
                constexpr auto count=RelocatedPointers::BasePage::capacity;
                const auto first=row-row%count;
                const auto &page=references(base,first);
                for (unsigned i=row-first;i<page.count;++i) {
                    const auto site=page.sites[i];
                    if (site==UINT32_MAX) continue;
                    bool outside=false;
                    auto read=record_load(image,site,base,slot,outside);
                    if (!read && dense && !outside) {
                        if (const auto load=indexed_load(image,site,base)) read=std::pair{*load,n};
                    }
                    if (read && !emit({group,slot,n,first+i,false},read->first,[&] {
                            return "table +0x"+hex_rva(base)+" reads slot +0x"+hex_rva(slot)+
                                   " if index="+std::to_string(read->second);
                        })) return false;
                }
                if (!page.more || first>UINT32_MAX-count) break;
                row=first+count;
            }
        }
        return true;
    };
    for (unsigned group=start.group;group<(hit==owner ? 1u : 2u);++group) {
        const auto target=group ? owner : hit;
        const auto first=group==start.group ? start.slot : 0u;
        auto &matches=p.select(target,group);
        auto page=std::lower_bound(matches.pages.begin(),matches.pages.end(),first & ~4095u);
        for (;page!=matches.pages.end();++page) {
            const auto &slots=p.slots(matches,*page);
            for (auto it=std::lower_bound(slots.begin(),slots.end(),first);it!=slots.end();++it)
                if (!visit(group,target,*it)) return;
        }
    }
}
} // namespace dfa::native
