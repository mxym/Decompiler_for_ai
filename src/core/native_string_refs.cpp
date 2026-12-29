#include "native_refs.hpp"
#include "native_decode.hpp"
#include "native_function.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_string_tables.hpp"
#include "search_unicode.hpp"
#include <bit>
#include <list>

namespace dfa::native {
namespace {
struct DisplacedRead {
    std::uint32_t base,lea,site;
    ZydisRegister index;
    unsigned scale;
    std::optional<std::uint32_t> second;
};
struct TableRead {
    std::uint32_t site;
    unsigned index;
    std::optional<std::uint32_t> second;
};
// A proven straight-line access has the same start, scale and bound for
// every slot. Only the required subscript changes between adjacent hits.
struct TableAccess {
    std::uint64_t first=0,last=0;
    std::uint32_t site=0;
    unsigned stride=0;
    std::optional<std::uint32_t> second;
    bool needs_dense=false;
    std::optional<TableRead> at(std::uint32_t slot) const {
        if (!stride || slot<first || slot>last || (slot-first)%stride) return {};
        return TableRead{site,static_cast<unsigned>((slot-first)/stride),second};
    }
};
}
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
    xref::InitialTables initial;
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
        // Positive only for pages proven to have no indexed reads. Count
        // validated slots, including any unaligned ones, in output order.
        std::vector<std::uint16_t> plain;
        std::size_t bytes() const {
            return (pages.capacity()+slots.capacity())*sizeof(std::uint32_t)+plain.capacity()*sizeof(std::uint16_t);
        }
    };
    std::list<Target> targets;
    struct Anchor { std::uint32_t start; bool entry; };
    struct BasePage {
        static constexpr unsigned capacity=64;
        std::uint32_t base=missing, skip=0;
        std::array<std::uint32_t,capacity> sites;
        std::array<std::optional<Anchor>,capacity> anchors;
        std::array<TableAccess,capacity> accesses;
        unsigned count=0;
        bool more=false,partial=false;
    };
    std::vector<BasePage> bases;
    struct ImageTable {
        DisplacedRead read;
        std::optional<Anchor> anchor;
        std::optional<std::vector<Anchor>> incoming;
    };
    std::vector<ImageTable> image_tables;
    std::vector<std::uint32_t> table_ends;
    bool image_tables_ready=false;
    bool table_overlaps(std::uint32_t page,std::uint64_t end) const {
        if (image_tables.empty() || table_ends[1]<page) return false;
        // Only the prefix whose bases precede end can reach this page.
        // Inspect complete subtrees of that prefix. Unknown bounds stay live.
        const auto last=std::lower_bound(image_tables.begin(),image_tables.end(),end,
                                        [](const auto &t,auto limit){return t.read.base<limit;});
        const auto leaves=table_ends.size()/2;
        auto left=leaves,right=leaves+static_cast<std::size_t>(last-image_tables.begin());
        while (left<right) {
            if ((right&1) && table_ends[--right]>=page) return true;
            if ((left&1) && table_ends[left++]>=page) return true;
            left/=2;
            right/=2;
        }
        return false;
    }
    struct Position {
        unsigned group=0;
        std::uint32_t slot=0;
        unsigned distance=0;
        std::uint32_t reference=0;
        bool pointer=true;
        unsigned access=0;
        bool image_relative=false;
    };
    struct Continuation {
        std::uint32_t hit,owner;
        std::uint64_t row;
        Position position;
        bool single_slot;
    };
    std::array<std::optional<Continuation>,64> recent;
    unsigned hand=0;
    bool partial = false;
    explicit RelocatedPointers(const Image &input);
    bool valid_slot(std::uint32_t slot);
    Target &select(std::uint32_t rva);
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
    const auto length=bytes.size();
    by_page.resize((std::uint64_t(image.pe.image_size) + 4095) / 4096, missing);
    while (bytes.size() >= 8) {
        xref::Request::check();
        const auto base = xref::load_word<std::uint32_t>(bytes.data());
        const auto size = xref::load_word<std::uint32_t>(bytes.data()+4);
        if ((base & 4095) || size < 8 || size % 4 || size > bytes.size()) break;
        const auto block_offset=static_cast<std::uint32_t>(length-bytes.size());
        const auto block = bytes.first(size);
        bytes = bytes.subspan(size);
        if (base >= image.pe.image_size) continue;
        // FilePointers accepts slots only in read-only data. A section can
        // start partway through a relocation page, so keep any overlap and
        // leave the exact slot checks to valid_slot().
        bool immutable=false,writable=false;
        for (const auto &s:image.pe.sections) {
            if (s.rva>=std::uint64_t(base)+4096 || base>=std::uint64_t(s.rva)+s.virtual_bytes()) continue;
            immutable|=(s.characteristics&0xe0000000u)==0x40000000u;
            writable|=(s.characteristics&0xe0000000u)==0xc0000000u;
        }
        initial.block(base,block_offset,size,writable);
        if (!immutable) continue;
        const auto contents = image.at(base);
        auto &index = by_page[base >> 12];
        Page *page = index == missing ? nullptr : &pages[index];
        for (std::size_t i = 8; i < size; i += 2) {
            if (!(i&8191)) xref::Request::check();
            const auto fixup = xref::load_word<std::uint16_t>(block.data()+i);
            if (fixup>>12==4) { i+=2; continue; }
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
    initial.finish(partial);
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

auto ReferenceIndex::RelocatedPointers::select(std::uint32_t rva) -> Target & {
    const auto hit=std::find_if(targets.begin(),targets.end(),[&](const auto &t){return t.rva==rva;});
    if (hit!=targets.end()) {
        targets.splice(targets.begin(),targets,hit);
        return *hit;
    }
    Target target;
    target.rva = rva;
    const auto bit = region_bit(rva);
    for (const auto &page : pages) {
        xref::Request::check();
        if (rva >= page.low && rva <= page.high && (page.regions & bit) && matches(page, rva, nullptr))
            target.pages.push_back(page.rva);
    }
    if (!std::is_sorted(target.pages.begin(), target.pages.end())) std::sort(target.pages.begin(), target.pages.end());
    target.plain.resize(target.pages.size());
    targets.push_front(std::move(target));
    std::size_t bytes=0;
    for (const auto &t:targets) bytes+=t.bytes();
    while (targets.size()>1 && (targets.size()>32 || bytes>(16u<<20))) {
        bytes-=targets.back().bytes();
        targets.pop_back();
    }
    return targets.front();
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
bool guarded_lea(const Image &image,std::uint32_t lea) {
    if (lea<6) return false;
    const auto bytes=image.at(lea-6,true);
    if (bytes.size()<6) return false;
    return bytes[4]==0x73 || bytes[4]==0x77 ||
           (bytes[0]==0x0f && (bytes[1]==0x83 || bytes[1]==0x87));
}

// The non-null arm of a pointer test can read the same element again.
// Both the conditional edge and the complete effective address must agree.
std::optional<std::uint32_t> nonnull_read(const Image &image, std::uint32_t at, std::uint64_t end,
                                          const ZydisDecodedOperand &tested) {
    const auto &decoder=intel_decoder();
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (at>=end || !decoder.read(image.at(at,true),ins,v)) return {};
    if (ins.mnemonic==ZYDIS_MNEMONIC_JZ && ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s>0) {
        if (ins.length>end-at) return {};
        at+=ins.length;
        end=std::min(end,static_cast<std::uint64_t>(at)+ins.raw.imm[0].value.u);
        if (at>=end || !decoder.read(image.at(at,true),ins,v) || ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return {};
    } else if (ins.mnemonic!=ZYDIS_MNEMONIC_CMOVNZ) return {};
    const auto &read=v[1];
    if (ins.length>end-at || ins.address_width!=64 || ins.operand_count_visible!=2 ||
        read.type!=ZYDIS_OPERAND_TYPE_MEMORY || read.size!=64 || read.mem.segment!=tested.mem.segment ||
        read.mem.base!=tested.mem.base || read.mem.index!=tested.mem.index || read.mem.scale!=tested.mem.scale ||
        read.mem.disp.value!=tested.mem.disp.value) return {};
    return at;
}

// Follow a bounded straight-line table access. The upper bound comes from
// an unsigned check whose taken edge skips the load. The index can be copied
// or scaled between the check and the actual pointer read.
std::optional<TableAccess> record_load(const Image &image,std::uint32_t lea,std::uint32_t base,
                                       std::uint32_t start,std::uint64_t limit,bool &bounded) {
    struct Index { unsigned scale=0; std::uint64_t maximum=0; bool wide=false; };
    std::array<Index,16> regs{};
    std::array<bool,16> zero_high{};
    auto id=[](ZydisRegister r) { return ZydisRegisterGetId(r); };
    auto gpr=[](const auto &v) { return v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        (ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR32 || ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64); };
    const auto &decoder=intel_decoder();
    int checked=-1,table_reg=-1;
    ZydisDecodedOperand stack{};
    unsigned checked_width=0;
    std::uint32_t compare_end=0;
    std::uint64_t max_index=0,exit=0,first_join=limit;
    for (std::uint32_t ip=start; ip<limit && ip-start<128;) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!decoder.read(image.at(ip,true),ins,v) || ins.length>limit-ip) return {};
        const auto next=ip+ins.length;
        const auto m=ins.mnemonic;
        const bool below=m==ZYDIS_MNEMONIC_JB || m==ZYDIS_MNEMONIC_JBE;
        const bool above=m==ZYDIS_MNEMONIC_JNB || m==ZYDIS_MNEMONIC_JNBE;
        if (!exit && ip<lea && m!=ZYDIS_MNEMONIC_CMP && !(compare_end==ip && (above || below))) {
            compare_end=0;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative) {
                const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
                if (dest<=lea) return {};
                first_join=std::min(first_join,static_cast<std::uint64_t>(dest));
            } else if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                       m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD ||
                       m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_OR) {
                if (gpr(v[0])) zero_high[id(v[0].reg.value)]=v[0].size==32;
            } else if (m==ZYDIS_MNEMONIC_PUSH) zero_high[id(ZYDIS_REGISTER_RSP)]=false;
            else if (m!=ZYDIS_MNEMONIC_NOP && m!=ZYDIS_MNEMONIC_ENDBR64 && m!=ZYDIS_MNEMONIC_TEST) return {};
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
            bounded=true;
        } else if (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !exit &&
                   (gpr(v[0]) || ((v[0].size==32 || v[0].size==64) && frame_slot(v[0],ins.address_width)))) {
            checked=gpr(v[0]) ? id(v[0].reg.value) : -1;
            stack=v[0];
            max_index=v[1].imm.value.u;
            checked_width=v[0].size;
            compare_end=next;
        } else if (!exit && compare_end==ip && checked_width && (above || below) && ins.raw.imm[0].is_relative) {
            const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
            const bool exclusive=m==ZYDIS_MNEMONIC_JNB || m==ZYDIS_MNEMONIC_JB;
            if (max_index>UINT32_MAX || (exclusive && !max_index)) return {};
            if (above ? dest<=lea : (dest<next || dest>lea)) return {};
            exit=above ? static_cast<std::uint64_t>(dest) : limit;
            max_index-=exclusive;
            if (checked>=0) regs[checked]={1,max_index,checked_width==64 || zero_high[checked]};
            if (below) {ip=static_cast<std::uint32_t>(dest);continue;}
        } else if (exit && stack.type==ZYDIS_OPERAND_TYPE_MEMORY && m==ZYDIS_MNEMONIC_MOV && gpr(v[0]) &&
                   same_frame_slot(stack,v[1],ins.address_width)) {
            const auto dst=id(v[0].reg.value);
            if (dst==table_reg) return {};
            regs[dst]={1,max_index,true};
        } else if (table_reg>=0 && ((m==ZYDIS_MNEMONIC_MOV && gpr(v[0]) && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY) ||
                   (m==ZYDIS_MNEMONIC_CMP && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE))) {
            const bool compare=m==ZYDIS_MNEMONIC_CMP;
            const auto &read=v[compare ? 0 : 1];
            const auto &mem=read.mem;
            const auto end=std::min(first_join,exit);
            if (read.size!=64 || ins.address_width!=64 || mem.segment==ZYDIS_REGISTER_FS || mem.segment==ZYDIS_REGISTER_GS ||
                ZydisRegisterGetClass(mem.base)!=ZYDIS_REGCLASS_GPR64 || ZydisRegisterGetClass(mem.index)!=ZYDIS_REGCLASS_GPR64 || mem.disp.value<0 ||
                next>end) return {};
            const auto mem_base=id(mem.base), mem_index=id(mem.index);
            if (mem_base!=table_reg && !(mem_index==table_reg && mem.scale==1)) return {};
            const auto &idx=regs[mem_base==table_reg ? mem_index : mem_base];
            const auto stride=idx.scale*mem.scale;
            if (!stride) return {};
            // A low-dword test cannot certify a complete 64-bit range. For
            // a dense array it can still rule out individual small indices.
            // Keep only a conditional read of a validated element, never
            // treat the test as closing an indirect branch or table extent.
            if (!idx.wide && (idx.scale!=1 || mem_base!=table_reg || mem.scale!=8 ||
                              checked_width!=32 || mem.disp.value)) return {};
            const auto first=std::uint64_t(base)+mem.disp.value;
            return TableAccess{first,first+idx.maximum*stride,ip,stride,
                               compare && !v[1].imm.value.u ? nonnull_read(image,next,end,read) : std::nullopt,
                               !idx.wide};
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

// Some compilers materialize the image base and encode the table RVA in the
// displacement of the following read. The code index already records each
// such LEA as a reference to RVA zero.
std::optional<DisplacedRead> displaced_table(const Image &image,std::uint32_t site) {
    const auto bytes=image.at(site,true);
    const auto &decoder=intel_decoder();
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!decoder.read(bytes,ins,v) || ins.mnemonic!=ZYDIS_MNEMONIC_LEA || v[0].size!=64 ||
        v[1].mem.base!=ZYDIS_REGISTER_RIP || std::int64_t(site)+ins.length+v[1].mem.disp.value!=0) return {};
    const auto reg=v[0].reg.value;
    const auto load=site+ins.length;
    if (!decoder.read(bytes.subspan(ins.length),ins,v) || ins.address_width!=64 ||
        (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_CMP)) return {};
    const auto &op=v[ins.mnemonic==ZYDIS_MNEMONIC_CMP ? 0 : 1];
    if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || op.size!=64 || op.mem.base!=reg || op.mem.index==reg ||
        ZydisRegisterGetClass(op.mem.index)!=ZYDIS_REGCLASS_GPR64 || op.mem.segment==ZYDIS_REGISTER_FS ||
        op.mem.segment==ZYDIS_REGISTER_GS || op.mem.disp.value<=0 || op.mem.disp.value>=image.pe.image_size) return {};
    const auto base=static_cast<std::uint32_t>(op.mem.disp.value);
    if (!image.readonly_section(base,8)) return {};
    const bool null_test=ins.mnemonic==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v[1].imm.value.u;
    return DisplacedRead{base,site,load,op.mem.index,op.mem.scale,
                         null_test ? nonnull_read(image,load+ins.length,image.pe.image_size,op) : std::nullopt};
}

// Check one concrete subscript against the compiled unsigned dispatch. An
// expression tracks the original index plus a constant, so guards such as
// (unsigned)(error - first) <= last - first select exactly their real arm.
// A low-half comparison alone cannot bound a 64-bit address calculation.
std::optional<TableRead> checked_subscript(const Image &image,std::uint32_t start,std::uint64_t end,
                                          const DisplacedRead &read,std::uint32_t slot,std::uint32_t *same_until=nullptr) {
    if (slot<read.base || !read.scale || (slot-read.base)%read.scale) return {};
    const auto index=(slot-read.base)/read.scale;
    const auto reg=ZydisRegisterGetId(read.index);
    struct Value { std::uint64_t offset=0; bool known=false,full=true; };
    std::array<Value,16> regs{};
    regs[reg]={0,true,true};
    auto gpr=[](const auto &v) {return v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        (ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64 || ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR32);};
    bool bounded=false,bounded_low=false,input32=false;
    struct Comparison { std::uint64_t lhs,rhs,mask; bool full; };
    std::optional<Comparison> cmp;
    auto ip=start;
    for (unsigned count=0;count<64 && ip>=start && ip<end;++count) {
        if (ip==read.lea) {
            const auto &source=regs[reg];
            if (!(bounded || (bounded_low && input32)) || !source.known || source.offset) return {};
            return TableRead{read.site,index,read.second};
        }
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip,true),ins,v) || ins.length>end-ip) return {};
        ip+=ins.length;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_CMP && gpr(v[0]) && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto source=regs[ZydisRegisterGetId(v[0].reg.value)];
            if (!source.known) return {};
            const bool wide=v[0].size==64;
            auto value=index+source.offset;
            if (!wide || !source.full) value=static_cast<std::uint32_t>(value);
            const auto rhs=wide ? v[1].imm.value.u : static_cast<std::uint32_t>(v[1].imm.value.u);
            cmp=Comparison{value,rhs,(wide && source.full) ? UINT64_MAX : UINT32_MAX,(wide && source.full) || input32};
        } else if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || m==ZYDIS_MNEMONIC_JMP) {
            if (!ins.raw.imm[0].is_relative) return {};
            bool take=true;
            if (m!=ZYDIS_MNEMONIC_JMP) {
                if (!cmp) return {};
                const bool below=m==ZYDIS_MNEMONIC_JB || m==ZYDIS_MNEMONIC_JBE;
                if (!below && m!=ZYDIS_MNEMONIC_JNB && m!=ZYDIS_MNEMONIC_JNBE) return {};
                const bool inclusive=m==ZYDIS_MNEMONIC_JBE || m==ZYDIS_MNEMONIC_JNBE;
                take=(inclusive ? cmp->lhs<=cmp->rhs : cmp->lhs<cmp->rhs)==below;
                if (take==below && cmp->rhs<=UINT32_MAX) {
                    if (cmp->full) bounded=true;
                    else bounded_low=true;
                }
                if (same_until && (inclusive || cmp->rhs)) {
                    const auto last_below=cmp->rhs-!inclusive;
                    if (last_below<cmp->mask) {
                        const auto last=cmp->lhs<=last_below ? last_below : cmp->mask;
                        *same_until=index+static_cast<std::uint32_t>(
                            std::min<std::uint64_t>(last-cmp->lhs,*same_until-index));
                    }
                }
            }
            if (take) {
                const auto dest=std::int64_t(ip)+ins.raw.imm[0].value.s;
                if (dest<start || static_cast<std::uint64_t>(dest)>=end) return {};
                ip=static_cast<std::uint32_t>(dest);
            }
        } else if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA ||
                    m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && gpr(v[0])) {
            const auto dst=ZydisRegisterGetId(v[0].reg.value);
            Value value;
            if (m==ZYDIS_MNEMONIC_MOV && gpr(v[1])) value=regs[ZydisRegisterGetId(v[1].reg.value)];
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[1].mem.index==ZYDIS_REGISTER_NONE &&
                ZydisRegisterGetClass(v[1].mem.base)==ZYDIS_REGCLASS_GPR64) {
                value=regs[ZydisRegisterGetId(v[1].mem.base)];
                value.offset+=v[1].mem.disp.value;
            }
            if (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) {
                cmp.reset();
                if (v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    value=regs[dst];
                    value.offset+=m==ZYDIS_MNEMONIC_ADD ? v[1].imm.value.u : 0-v[1].imm.value.u;
                }
            }
            // Widening a previously truncated value after arithmetic is not
            // generally equivalent to a single affine expression.
            if (v[0].size==64 && !value.full && m!=ZYDIS_MNEMONIC_MOV) return {};
            if (v[0].size==32) {value.full=false;value.offset=static_cast<std::uint32_t>(value.offset);}
            regs[dst]=value;
            if (dst==reg) input32=value.known && !value.full && !value.offset;
        } else if (m!=ZYDIS_MNEMONIC_NOP && m!=ZYDIS_MNEMONIC_ENDBR64) return {};
    }
    return {};
}

// Record the furthest slot accepted from this entry. Neighbouring input
// indices take the same path until an unsigned comparison changes or wraps.
std::uint32_t displaced_end(const Image &image,const DisplacedRead &read,std::uint32_t begin,std::uint64_t end) {
    if (begin>read.lea || read.lea-begin>96) return 0;
    bool bounded=false;
    const auto access=record_load(image,read.lea,0,begin,end,bounded);
    std::uint64_t last=access ? access->last : 0;
    const auto maximum=(image.pe.image_size-1-read.base)/read.scale;
    std::uint32_t index=0;
    for (unsigned part=0;part<128;++part) {
        auto until=maximum;
        if (checked_subscript(image,begin,end,read,read.base+index*read.scale,&until))
            last=std::max<std::uint64_t>(last,read.base+until*read.scale);
        if (until==maximum) return static_cast<std::uint32_t>(std::min<std::uint64_t>(UINT32_MAX,last));
        index=until+1;
    }
    return UINT32_MAX;
}
}

std::uint32_t ReferenceIndex::remaining_skip(const Image &image,const std::filesystem::path &cache,
                                            std::uint32_t target,std::uint32_t skip) {
    if (!skip || !find(image,cache,target,1,skip-1,xref::Detail::Silent).lines.empty()) return 0;
    if (find(image,cache,target,1,0,xref::Detail::Silent).lines.empty()) return skip;
    std::uint32_t lo=1,hi=skip-1;
    while (lo<hi) {
        const auto mid=lo+(hi-lo)/2;
        if (find(image,cache,target,1,mid,xref::Detail::Silent).lines.empty()) hi=mid;
        else lo=mid+1;
    }
    return skip-lo;
}

std::optional<std::uint32_t> ReferenceIndex::string_start(const Image &image,std::uint32_t hit,bool wide) {
    // A verified span still needs a code point boundary at the hit. Both
    // verified and rejected UTF-16 runs require the original alignment.
    const auto bytes=image.at(hit);
    if (wide ? (bytes.size()<2 || (bytes[1]&0xfc)==0xdc)
             : (bytes.empty() || (bytes[0]&0xc0)==0x80)) return {};
    for (const auto &s:strings_)
        if (wide==s.wide && hit>=s.first && hit<s.end && (!wide || (hit-s.first)%2==0))
            return s.verified ? std::optional{s.first} : std::nullopt;
    if (const auto span=image.string_span(hit,wide)) {
        strings_[next_string_++%strings_.size()]=*span;
        if (span->verified) return span->first;
    }
    return {};
}

std::optional<std::uint32_t> ReferenceIndex::big_string_start(const Image &image,std::uint32_t hit) {
    const auto bytes=image.at(hit);
    if (bytes.size()<2 || (bytes.front()&0xfc)==0xdc) return {};
    for (const auto &s:big_strings_)
        if (hit>=s.first && hit<s.end && !((hit-s.first)&1))
            return s.verified ? std::optional{s.first} : std::nullopt;
    const auto *section=image.readonly_section(hit,2);
    if (!section) return {};
    const auto data=image.at(section->rva);
    const auto at=static_cast<std::size_t>(hit-section->rva);
    if (at>=data.size() || data.size()-at<2) return {};
    const auto unit=[&](std::size_t i){return (unsigned(data[i])<<8)|data[i+1];};
    const auto text=[](unsigned c){return c==9 || c==10 || c==13 || (c>=32 && c!=127 && c!=0xfeff);};
    constexpr std::size_t budget=8u<<20;
    auto first=at;
    while (first>=2 && at-first<budget && text(unit(first-2))) {
        first-=2;
        if (!((at-first)&65535)) xref::Request::check();
    }
    if (at-first>=budget || (first>=2 && unit(first-2) && unit(first-2)!=0xfeff)) return {};
    auto end=at;
    while (data.size()-end>=2 && end-first<budget && text(unit(end))) {
        end+=2;
        if (!((end-at)&65535)) xref::Request::check();
    }
    if (at==end || !image.readonly_section(section->rva+static_cast<std::uint32_t>(first),end-first)) return {};
    const auto start=section->rva+static_cast<std::uint32_t>(first);
    bool valid=data.size()-end>=2 && !unit(end) && image.readonly_section(start,end-first+2);
    for (auto pos=first;valid && pos<end;) {
        if (!((pos-first)&65535)) xref::Request::check();
        valid=search_detail::unicode::decode(data.first(end),pos,2)!=UINT32_MAX;
    }
    big_strings_[next_big_string_++%big_strings_.size()]={start,section->rva+static_cast<std::uint32_t>(end),true,valid};
    return valid ? std::optional{start} : std::nullopt;
}

NativeAnswer ReferenceIndex::string_uses(const Image &image, const std::filesystem::path &cache,
                                        std::uint32_t hit, bool wide, std::uint32_t limit, std::uint32_t skip,
                                        xref::Detail detail,bool big_endian) {
    NativeAnswer answer;
    const auto owner=big_endian ? big_string_start(image,hit) : string_start(image,hit,wide);
    auto group = [&](std::uint32_t target, std::string suffix) {
        if (answer.lines.size() > limit) return;
        // Most interactive queries are the first page. Count a preceding
        // group only when a page begins past its last result.
        if (const auto rest=remaining_skip(image,cache,target,skip)) { skip=rest; return; }
        auto page = find(image,cache,target,limit+1-static_cast<unsigned>(answer.lines.size()),skip,detail);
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
        auto first = find(image,cache,hit,1,0,detail);
        answer.scope = std::move(first.scope);
        answer.partial_xref |= first.partial_xref;
    }
    if (!owner) {
        answer.partial_xref=true;
        answer.scope+="; string start unverified, exact hit only";
    }
    if (answer.lines.size()<=limit && image.xref_dirs.relocations.present &&
        (owner || image.readonly_section(hit,wide ? 2 : 1))) {
        string_table_uses(image,cache,hit,owner.value_or(hit),limit,skip,answer);
    }
    if (answer.lines.size()>limit) {
        answer.limited=true;
        answer.lines.resize(limit);
    }
    if (!answer.limited && owner) {
        if (!pointers_) pointers_.reset(new RelocatedPointers(image));
        pointers_->initial.append(image,hit,*owner,limit,skip,answer,[&](auto slot,auto count,auto first) {
            return find(image,cache,slot,count,first,xref::Detail::Silent);
        });
    }
    return answer;
}

void ReferenceIndex::string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,
                                       std::uint32_t owner,std::uint32_t limit,std::uint32_t &skip,NativeAnswer &answer,
                                       bool single_slot) {
    if (!pointers_) pointers_.reset(new RelocatedPointers(image));
    auto &p=*pointers_;
    if (p.partial) { answer.partial_xref=true; answer.scope+="; partial relocations"; }
    using Position=RelocatedPointers::Position;
    Position start;
    const auto requested_row=skip;
    const auto next_row=std::uint64_t(skip)+limit-answer.lines.size();
    std::uint32_t resumed_at=0;
    for (const auto &saved:p.recent) {
        if (saved && saved->hit==hit && saved->owner==owner && saved->single_slot==single_slot &&
            saved->row<=skip && saved->row>=resumed_at) {
            start=saved->position;
            resumed_at=static_cast<std::uint32_t>(saved->row);
        }
    }
    skip-=resumed_at;
    const auto first_line=answer.lines.size();
    auto save=[&](std::uint64_t row, Position position) {
        p.recent[p.hand++%p.recent.size()]=RelocatedPointers::Continuation{hit,owner,row,position,single_slot};
    };
    bool described=false;
    auto emit=[&](Position position,std::uint32_t rva,auto text,std::uint32_t entry=UINT32_MAX) {
        if (!skip && !described) {
            answer.scope+=single_slot ? "; read-only DIR64 slot; bounded indexed-load search" :
                                        "; read-only DIR64 slots; bounded indexed-load search";
            described=true;
        }
        if (skip) --skip;
        else if (answer.lines.size()<limit) {
            if (answer.lines.size()==first_line) save(requested_row,position);
            answer.lines.push_back({rva,text(),entry});
            if (entry!=UINT32_MAX) answer.reader_entries.push_back((std::uint64_t(rva)<<32)|entry);
        }
        else {
            answer.limited=true;
            save(next_row,position);
            return false;
        }
        return true;
    };
    // Neighbouring slots share up to 127 candidate bases. Only keep one
    // page per base; exceptionally popular tables can be resumed at any row.
    constexpr unsigned distance_limit=128;
    auto image_tables=[&] {
        if (p.image_tables_ready) return;
        // A cancelled traversal must not leave a prefix to be appended twice.
        p.image_tables.clear();
        p.table_ends.clear();
        constexpr unsigned batch=512;
        for (std::uint32_t first=0;;first+=batch) {
            const auto refs=find(image,cache,0,batch,first,xref::Detail::Silent);
            for (const auto &line:refs.lines) {
                if (line.text!="address") continue;
                if (const auto table=displaced_table(image,line.rva))
                    p.image_tables.push_back({*table,{},{}});
            }
            if (!refs.limited || first>UINT32_MAX-batch) break;
        }
        std::sort(p.image_tables.begin(),p.image_tables.end(),[](const auto &a,const auto &b) {
            return a.read.base!=b.read.base ? a.read.base<b.read.base : a.read.site<b.read.site;
        });
        if (!p.image_tables.empty()) {
            const auto leaves=std::bit_ceil(p.image_tables.size());
            p.table_ends.resize(2*leaves);
            for (std::size_t i=0;i<p.image_tables.size();++i) {
                if (!(i&1023)) xref::Request::check();
                const auto &read=p.image_tables[i].read;
                const auto piece=image.runtime_piece(read.lea);
                p.table_ends[leaves+i]=piece ? displaced_end(image,read,piece->begin,piece->end) : UINT32_MAX;
            }
            for (auto i=leaves-1;i;i--) p.table_ends[i]=std::max(p.table_ends[2*i],p.table_ends[2*i+1]);
        }
        p.image_tables_ready=true;
    };
    auto references=[&](std::uint32_t base,std::uint32_t first) -> RelocatedPointers::BasePage & {
        if (p.bases.empty()) p.bases.resize(distance_limit);
        auto &page=p.bases[(base/8)%distance_limit];
        if (page.base!=base || page.skip!=first) {
            const auto refs=find(image,cache,base,static_cast<unsigned>(page.sites.size()),first,xref::Detail::Silent);
            page.base=base;
            page.skip=first;
            page.count=static_cast<unsigned>(refs.lines.size());
            page.more=refs.limited;
            page.partial=refs.partial_xref;
            page.anchors.fill(std::nullopt);
            for (unsigned i=0;i<page.count;++i)
                page.sites[i]=refs.lines[i].text=="address" ? refs.lines[i].rva : UINT32_MAX;
        }
        answer.partial_xref|=page.partial;
        return page;
    };
    using Anchor=RelocatedPointers::Anchor;
    auto leaf_start=[&](std::uint32_t site) {
        auto named=image.preceding_export(site);
        if (!named && image.has_entry() && image.pe.entry_rva<=site) named=image.pe.entry_rva;
        return named;
    };
    // Only a decoded transfer certifies a new starting boundary. There can
    // be ordinary address references before the first call to a leaf.
    auto incoming=[&](std::uint32_t site,auto accept) {
        constexpr unsigned batch=64;
        for (unsigned offset=1;offset<=std::min(site,96u);++offset) {
            const auto candidate=site-offset;
            bool branch=false,entry=false;
            for (unsigned skip=0;;skip+=batch) {
                const auto refs=find(image,cache,candidate,batch,skip,xref::Detail::Silent);
                for (const auto &line:refs.lines) {
                    entry|=line.text=="call" || line.text=="indirect-call";
                    branch|=line.text=="jump" || line.text=="branch" || line.text=="indirect-jump";
                }
                if (entry || !refs.limited || skip>UINT32_MAX-batch) break;
            }
            if ((entry || branch) && accept(Anchor{candidate,entry})) return;
        }
    };
    auto checked_read=[&](std::uint32_t site,std::uint32_t base,std::uint32_t slot,
                          std::optional<RelocatedPointers::Anchor> &anchor,bool &bounded,
                          RelocatedPointers::ImageTable *displaced=nullptr,TableAccess *saved=nullptr) -> std::optional<TableRead> {
        if (anchor && anchor->start==RelocatedPointers::missing) return {};
        const auto piece=image.runtime_piece(site);
        auto try_from=[&](std::uint32_t begin) -> std::optional<TableRead> {
            if (begin>site || site-begin>96) return {};
            const auto end=piece && begin>=piece->begin ? std::uint64_t(piece->end) :
                std::uint64_t(begin)+image.inferred_length(begin,128);
            const auto access=record_load(image,site,base,begin,end,bounded);
            if (saved && access) *saved=*access;
            auto read=access ? access->at(slot) : std::nullopt;
            if (!read && displaced) {
                read=checked_subscript(image,begin,end,displaced->read,slot);
                if (read) bounded=true;
            }
            return read;
        };
        if (anchor) {
            auto read=try_from(anchor->start);
            if (read || !displaced) return read;
        }
        if (displaced && displaced->incoming) {
            for (const auto &source:*displaced->incoming) {
                if (auto read=try_from(source.start)) { anchor=source; return read; }
            }
            return {};
        }
        if (const auto begin=piece ? std::optional{piece->begin} : leaf_start(site)) {
            auto read=try_from(*begin);
            if (read || (bounded && !displaced)) { anchor=Anchor{*begin,!piece}; return read; }
        }
        if (!piece && (!base || guarded_lea(image,site))) {
            std::optional<TableRead> read;
            incoming(site,[&](Anchor source) {
                read=try_from(source.start);
                if (bounded) anchor=source;
                return bounded;
            });
            if (bounded) return read;
        }
        // A displaced table may have a separate guarded path for another
        // subscript. A failed query for this index cannot rule it out.
        if (!displaced) anchor=Anchor{RelocatedPointers::missing,false};
        return {};
    };
    std::array<std::vector<std::uint32_t>,8> candidates;
    bool planned=false;
    auto visit = [&](unsigned group, std::uint32_t target, std::uint32_t slot) {
        const bool resumed=group==start.group && slot==start.slot && !start.pointer;
        if (!single_slot && !resumed && !emit({group,slot},slot,[&]{return "pointer to string +0x"+hex_rva(target);})) return false;
        image_tables();
        auto emit_read=[&](const TableRead &read,std::uint32_t base,unsigned n,std::uint32_t row,bool relative,
                           const std::optional<RelocatedPointers::Anchor> &anchor) {
            auto text=[&] {return "table +0x"+hex_rva(base)+" reads slot +0x"+hex_rva(slot)+
                                  " if index="+std::to_string(read.index);};
            Position pos{group,slot,n,row,false,0,relative};
            const auto entry=anchor && anchor->entry ? anchor->start : UINT32_MAX;
            if (!(resumed && n==start.distance && row==start.reference && relative==start.image_relative && start.access) &&
                !emit(pos,read.site,text,entry)) return false;
            pos.access=1;
            return !read.second || emit(pos,*read.second,text,entry);
        };
        unsigned validated=0;
        bool dense=true;
        auto dense_through=[&](unsigned n) {
            while (dense && validated<=n) dense=p.valid_slot(slot-8*validated++);
            return dense;
        };
        const auto &bases=candidates[slot%8];
        auto cursor=planned ? std::upper_bound(bases.begin(),bases.end(),slot) : bases.end();
        for (unsigned step=0;step<distance_limit && step<=slot/8 && !(resumed && start.image_relative);++step) {
            unsigned n=step;
            if (planned) {
                if (cursor==bases.begin()) break;
                n=(slot-*--cursor)/8;
                if (n>=distance_limit) break;
            }
            const auto base=slot-n*8;
            if (!planned) dense_through(n);
            if ((planned || !dense) && !image.readonly_section(base,slot-base+8) && !dense_through(n)) break;
            if (resumed && n<start.distance) continue;
            const bool same=resumed && n==start.distance;
            auto row=same ? start.reference : 0u;
            bool no_readers=row==0;
            for (;;) {
                constexpr auto count=RelocatedPointers::BasePage::capacity;
                const auto first=row-row%count;
                auto &page=references(base,first);
                for (unsigned i=row-first;i<page.count;++i) {
                    const auto site=page.sites[i];
                    if (site==UINT32_MAX) continue;
                    auto &access=page.accesses[i];
                    if (!page.anchors[i]) {
                        access={};
                        bool bounded=false;
                        checked_read(site,base,slot,page.anchors[i],bounded,nullptr,&access);
                        if (!bounded && !guarded_lea(image,site)) {
                            if (const auto load=xref::adjacent_load(image,site,base,8))
                                access={base,UINT32_MAX,*load,8,{},true};
                        }
                    }
                    if (access.stride) no_readers=false;
                    if (access.needs_dense && !dense_through(n)) continue;
                    const auto read=access.at(slot);
                    if (read && !emit_read(*read,base,n,first+i,false,page.anchors[i])) return false;
                }
                if (!page.more) {
                    // A complete scan without any indexed access applies to
                    // every slot. Retain an empty first page instead of the
                    // last page of a long list of ordinary address references.
                    if (first && no_readers) page.skip=page.count=0;
                    break;
                }
                if (first>UINT32_MAX-count) break;
                row=first+count;
            }
        }
        if (p.image_tables.empty()) return true;
        const auto *section=image.readonly_section(slot,8);
        if (!section) return true;
        const auto tables=std::span(p.image_tables);
        auto first=static_cast<std::size_t>(std::lower_bound(tables.begin(),tables.end(),section->rva,
                             [](const auto &item,auto key){return item.read.base<key;})-tables.begin());
        if (resumed && start.image_relative) first=std::max<std::size_t>(first,start.reference);
        const auto last=static_cast<std::size_t>(std::upper_bound(tables.begin(),tables.end(),slot,
                             [](auto key,const auto &item){return key<item.read.base;})-tables.begin());
        auto overlaps=[&](auto &&self,std::size_t node,std::size_t at,std::size_t length) -> bool {
            if (at>=last || at+length<=first || p.table_ends[node]<slot) return true;
            if (length>1) return self(self,2*node,at,length/2) && self(self,2*node+1,at+length/2,length/2);
            auto &table=tables[at];
            if ((slot-table.read.base)%table.read.scale || !image.readonly_section(table.read.base,slot-table.read.base+8)) return true;
            // A leaf without unwind metadata may have several viable entries.
            // Discover them once, then tighten the range tree for later slots.
            if (p.table_ends[node]==UINT32_MAX && !table.incoming && !image.runtime_piece(table.read.lea)) {
                const auto site=table.read.lea;
                std::vector<Anchor> roots;
                if (const auto start=leaf_start(site);start && *start<=site && site-*start<=96)
                    roots.push_back({*start,true});
                incoming(site,[&](Anchor source) {
                    if (roots.empty() || source.start!=roots.front().start) roots.push_back(source);
                    return false;
                });
                std::uint32_t end=0;
                for (const auto &root:roots)
                    end=std::max(end,displaced_end(image,table.read,root.start,
                        std::uint64_t(root.start)+image.inferred_length(root.start,128)));
                p.table_ends[node]=end;
                table.incoming=std::move(roots);
                for (auto parent=node/2;parent;parent/=2) {
                    const auto last_slot=std::max(p.table_ends[2*parent],p.table_ends[2*parent+1]);
                    if (p.table_ends[parent]==last_slot) break;
                    p.table_ends[parent]=last_slot;
                }
                if (end<slot) return true;
            }
            bool bounded=false;
            const auto read=checked_read(table.read.lea,0,slot,table.anchor,bounded,&table);
            return !read || emit_read(*read,table.read.base,distance_limit,static_cast<std::uint32_t>(at),true,table.anchor);
        };
        return overlaps(overlaps,1,0,p.table_ends.size()/2);
    };
    if (single_slot) { visit(0,0,hit); return; }
    // A reader would need either an image-relative table or an address
    // reference to one of the preceding 128 candidate bases. Intersect the
    // gaps of every index run, and recheck at regional cache boundaries.
    std::uint32_t empty_until=0;
    auto plan_page=[&](std::uint32_t page) {
        image_tables();
        for (auto &list:candidates) list.clear();
        const auto end=std::uint64_t(page)+4096;
        constexpr auto back=8u*(distance_limit-1);
        std::uint64_t at=std::max(empty_until,page>back ? page-back : 0u);
        unsigned occupied=0;
        while (at<end) {
            const auto addr=static_cast<std::uint32_t>(at);
            const auto probe=find(image,cache,addr,1,0,xref::Detail::Silent);
            answer.partial_xref|=probe.partial_xref;
            if (probe.xref_gap_end>addr) {
                at=probe.xref_gap_end;
                // The next page looks back into this one. A gap after an
                // occupied address cannot exclude that earlier candidate.
                if (!occupied) empty_until=probe.xref_gap_end;
                continue;
            }
            // Keep every occupied address, including those with mixed kinds.
            // For dense pages or a missing gap proof retain the ordinary walk.
            if (probe.lines.empty() || ++occupied>distance_limit) return false;
            candidates[addr%8].push_back(addr);
            ++at;
        }
        planned=true;
        return !occupied && !p.table_overlaps(page,end);
    };
    for (unsigned group=start.group;group<(hit==owner ? 1u : 2u);++group) {
        const auto target=group ? owner : hit;
        const auto first=group==start.group ? start.slot : 0u;
        auto &matches=p.select(target);
        empty_until=0;
        auto page=std::lower_bound(matches.pages.begin(),matches.pages.end(),first & ~4095u);
        for (;page!=matches.pages.end();++page) {
            xref::Request::check();
            planned=false;
            auto &plain=matches.plain[page-matches.pages.begin()];
            if (skip && first<=*page) {
                if (!plain && plan_page(*page))
                    plain=static_cast<std::uint16_t>(p.slots(matches,*page).size());
                if (plain && skip>=plain) { skip-=plain; continue; }
            }
            const auto &slots=p.slots(matches,*page);
            for (auto it=std::lower_bound(slots.begin(),slots.end(),first);it!=slots.end();++it)
                if (!visit(group,target,*it)) return;
        }
    }
}

void ReferenceIndex::slot_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t slot,
                               std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer) {
    if (!image.xref_dirs.relocations.present || !image.readonly_section(slot,8)) return;
    const auto bytes=image.at(slot);
    if (bytes.size()<8 || !image.from_va(xref::load_word<std::uint64_t>(bytes.data()))) return;
    if (!pointers_) pointers_.reset(new RelocatedPointers(image));
    if (pointers_->valid_slot(slot)) {
        auto rest=answer.lines.empty() ? remaining_skip(image,cache,slot,skip) : 0;
        string_table_uses(image,cache,slot,slot,limit,rest,answer,true);
    }
}
} // namespace dfa::native
