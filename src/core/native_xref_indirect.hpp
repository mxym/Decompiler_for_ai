#pragma once

#include "native_image.hpp"
#include "native_elf.hpp"
#include "native_apx.hpp"
#include "native_decode.hpp"
#include "native_xref_step.hpp"
#include <cstring>
#include <memory>
#include <vector>

namespace dfa::native::xref {
template<class T> inline T load_word(const std::uint8_t *p) {
    T value;
    std::memcpy(&value, p, sizeof(value));
    return value;
}

// Zero for an invalid run. A valid prefix returns its length, or
// the full extent when all later fixups also preserve word boundaries.
unsigned relocated_pointer_run(const Image &image,std::uint32_t first,unsigned count,unsigned extent);

// Read an initial pointer only from an unambiguous, read-only data section.
// Loader-written slots can initially contain addresses inside this same image.
struct ThreadedSite {
    std::uint32_t ip,table;
    bool strict;
};

class FilePointers {
    const Image &image;
    bool executable_target;
    std::uint32_t last_slot = UINT32_MAX;
    std::optional<std::uint32_t> last_target;

    struct ByteTable {
        std::array<std::uint32_t,256> entries, sorted;
        std::uint32_t address;
        unsigned distinct;
    };
    std::unique_ptr<ByteTable> last_table;

    // A byte table may be reached by many independent control-flow
    // paths. Its contents and the proof that a register contains its
    // address are different caches. The latter depends on the roots
    // of the current graph, including local calls discovered on retry.
    struct Threaded {
        std::uint32_t start=0,end=0,version=0;
        ZydisRegister reg=ZYDIS_REGISTER_NONE;
        std::vector<ThreadedSite> sites;
    };
    std::unique_ptr<Threaded> dispatch;
    friend struct TransferPaths;

    std::optional<std::uint32_t> read(std::uint32_t slot,bool code_only,bool writable=false,bool location=false) {
        if (image.is_elf()) {
            if (const auto p=elf_loaded_pointer(image,slot)) {
                if (p->relro==writable) return {};
                if (location) return slot;
                if (!p->target || image.at(p->target,code_only).empty()) return {};
                return p->target;
            }
            if (!location || elf_relro(image,slot,8)) return {};
        }
        const auto &iat = image.xref_dirs.iat;
        if (iat.present && std::uint64_t(slot) < std::uint64_t(iat.rva) + iat.size &&
             std::uint64_t(slot) + 8 > iat.rva) return {};
        const PeSection *found = nullptr;
        if (image.dump) {
            found=image.dump_section_at(slot,8);
            if (!found || (found->characteristics&0xe0000000u)!=(writable ? 0xc0000000u : 0x40000000u))
                return {};
        } else for (const auto &s : image.pe.sections) {
            const auto end = std::uint64_t(s.rva) + (s.vsize ? s.vsize : s.raw_size);
            if (slot >= end || std::uint64_t(slot) + 8 <= s.rva) continue;
            if (found || slot < s.rva || std::uint64_t(slot) + 8 > end ||
                (s.characteristics & 0xe0000000u) != (writable ? 0xc0000000u : 0x40000000u)) return {};
            found = &s;
        }
        if (!found || std::uint64_t(slot)+8>image.pe.image_size) return {};
        // A proven store can define a pointer in zero-filled virtual data.
        // Only reads of the original bytes require file-backed storage.
        if (location) return image.loader_unchanged(slot,8) ? std::optional<std::uint32_t>{slot} : std::nullopt;
        const auto bytes = image.at(slot);
        if (bytes.size() < 8) return {};
        const auto target = image.from_va(load_word<std::uint64_t>(bytes.data()));
        if (!target || !*target || image.at(*target, code_only).empty()) return {};
        if (!image.loader_unchanged(slot,8)) return {};
        return target;
    }

public:
    // Narrow signed offsets and selector remaps share the loader-written
    // exclusions of pointer slots. These reads must fit in one data mapping.
    bool fixed_word(std::uint32_t slot,unsigned width) {
        return image.readonly_section(slot,width) && image.at(slot).size()>=width && image.loader_unchanged(slot,width);
    }
    bool writable(std::uint32_t slot) { return read(slot,false,true,true).has_value(); }
    explicit FilePointers(const Image &input, bool code_only = true) : image(input), executable_target(code_only) {}
    // Threaded interpreters dispatch through the same immutable table at
    // many sites. Cache one fully validated table per image walk, separate
    // from each site's guards and control-flow proof.
    const ByteTable *byte_table(std::uint32_t base) {
        if (last_table && last_table->address==base) return last_table.get();
        if (std::uint64_t(base)+256*8>image.pe.image_size ||
            (!image.readonly_section(base,256*8) && !(image.is_elf() && elf_relro(image,base,256*8)))) return nullptr;
        ByteTable result;
        result.address=base;
        for (unsigned i=0;i<result.entries.size();++i) {
            const auto target=get(base+i*8);
            if (!target) return nullptr;
            result.entries[i]=*target;
        }
        result.sorted=result.entries;
        auto &a=result.sorted;
        std::sort(a.begin(),a.end());
        result.distinct=static_cast<unsigned>(std::unique(a.begin(),a.end())-a.begin());
        if (last_table) *last_table=result;
        else last_table=std::make_unique<ByteTable>(result);
        return last_table.get();
    }
    // Intermediate object and table pointers may name data. Retain all
    // loader, section and overlap checks without polluting the code cache.
    // The on-disk value of a mutable slot is display evidence only.
    std::optional<std::uint32_t> initial(std::uint32_t slot,bool code_only=true) { return read(slot,code_only,true); }
    std::optional<std::uint32_t> mapped(std::uint32_t slot) { return read(slot,false); }
    std::optional<std::uint32_t> get(std::uint32_t slot) {
        if (slot != last_slot) {
            last_slot = slot;
            last_target = read(slot,executable_target);
        }
        return last_target;
    }
};

// Reuse the instruction-start bitmap. Every accepted sequence starts at an
// already decoded producer and consists entirely of exact fall-through forms.
// An overlapping decoding can hide a producer, but cannot invent a path.
template<class Previous>
std::optional<std::uint32_t> register_target(unsigned reg, std::uint32_t ip, const std::uint8_t *end,
                                            const Image &image, FilePointers &slots, Previous previous,std::uint32_t &producer) {
    for (unsigned n = 0; n < register_window; ++n) {
        const unsigned len = previous(ip);
        if (!len || len>ip) break;
        const auto after = std::int64_t(ip);
        ip -= len;
        const std::uint8_t *p;
        if (end) {
            end-=len;
            p=end;
        } else {
            // A streaming dump window need not include earlier bytes.
            // The predecessor bitmap supplies an RVA, not a file offset.
            const auto bytes=image.at(ip,true);
            if (bytes.size()<len) break;
            p=bytes.data();
        }
        if (const auto step = register_step({p, len}); step.length == len) {
            if (step.destination == static_cast<int>(reg)) {
                if (step.copy_from < 0) break;
                reg = static_cast<unsigned>(step.copy_from);
            }
            continue;
        }
        if (len < 3 || (p[0] & 0xf8) != 0x48) break;
        const auto op = p[1], modrm = p[2];
        const unsigned r = ((modrm >> 3) & 7) | ((p[0] & 4) << 1);
        producer=ip;
        if (len == 10 && (op & 0xf8) == 0xb8 && reg == ((op & 7u) | ((p[0] & 1u) << 3)))
            return image.from_va(load_word<std::uint64_t>(p + 2));
        if (len == 7 && (modrm & 0xc7) == 5 && reg == r && (op == 0x8d || op == 0x8b)) {
            const auto rva = after + load_word<std::int32_t>(p + 3);
            if (rva < 0 || rva >= image.pe.image_size) break;
            const auto dest = static_cast<std::uint32_t>(rva);
            return op == 0x8d ? std::optional{dest} : slots.get(dest);
        }
        break;
    }
    return {};
}

// REX2 transfers use physical register numbers 0..31. Never index the
// legacy 16-register state with these numbers. Read each predecessor by
// RVA, including when two consecutive instructions have disjoint storage.
template<class Previous>
std::optional<std::uint32_t> apx_register_target(unsigned reg,std::uint32_t site,const Image &image,
        FilePointers &slots,Previous previous,std::uint32_t &producer) {
    for (unsigned n=0;n<register_window && reg<32 && reg!=4;++n) {
        const unsigned length=previous(site);
        if (!length || length>15 || site<length) break;
        site-=length;
        const auto bytes=image.at(site,true);
        if (bytes.size()<length) break;
        const auto code=bytes.first(length);
        if (const auto step=register_step(code);step.length==length) {
            if (step.destination==static_cast<int>(reg)) {
                if (step.copy_from<0) break;
                reg=step.copy_from;
            }
            continue;
        }
        producer=site;
        const auto va=image.pe.image_base+site;
        if (code[0]==0xd5) {
            ApxWrites writes;
            const auto apx=decode_apx_data(code,va,nullptr,&writes);
            if (apx.length!=length || apx.transfer!=ApxInstruction::Transfer::None) break;
            if (!writes.writes(reg)) continue;
            if (writes.conditional || writes.bits!=64) break;
            if (apx.address && apx.reference) return image.from_va(*apx.reference);
            const auto &move=writes.move;
            if (move.bits!=64) break;
            if (move.source<32) {reg=move.source;continue;}
            if (move.immediate) return image.from_va(*move.immediate);
            if (apx.reference)
                if (const auto slot=image.from_va(*apx.reference)) return slots.get(*slot);
            break;
        }
        // A preceding full copy can lead back into an ordinary register.
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (reg>=16 || !intel_decoder().read(code,ins,ops) || ins.length!=length ||
            ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            ops[0].reg.value!=ZYDIS_REGISTER_RAX+reg ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA)) break;
        if (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return image.from_va(ops[1].imm.value.u);
        if (ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || ops[1].mem.base!=ZYDIS_REGISTER_RIP ||
            ops[1].mem.index!=ZYDIS_REGISTER_NONE || ops[1].mem.segment==ZYDIS_REGISTER_FS ||
            ops[1].mem.segment==ZYDIS_REGISTER_GS) break;
        const auto addr=image.from_va(va+length+ops[1].mem.disp.value);
        if (addr) return ins.mnemonic==ZYDIS_MNEMONIC_LEA ? addr : slots.get(*addr);
        break;
    }
    return {};
}
} // namespace dfa::native::xref
