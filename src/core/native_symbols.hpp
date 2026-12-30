#pragma once

#include "dfa/pe.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <span>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace dfa::native {
struct Image;
struct ElfFrames;
struct ElfRelocations;
struct ElfExceptions;
struct ElfEhFrame {
    std::uint32_t begin=0,end=0,lsda=0,personality=0;
    bool indirect=false;
    // Physical .eh_frame offsets, independent of the instruction order.
    std::uint32_t cie=0,record=0,record_end=0,previous=UINT32_MAX;
};

// ELF and Mach-O names refer to the mapped input. Layout and named sections
// are cheap to inspect. Read function and symbol tables only on first use.
struct NativeSymbols {
    enum class Format { Elf, MachO, Coff };
    using Reader = void (*)(const Image &,NativeSymbols &);
    struct Section { std::string_view name; std::uint32_t rva, size; };
    Format format;
    bool has_entry = false;
    bool has_go_section = false;
    std::vector<Section> sections;
    // Published by load() after the PC tables and their module agree.
    struct GoModule { std::uint32_t rva,size,pcln_magic; };
    std::optional<GoModule> go_module;
    struct ElfLoaderSection { std::uint32_t type,rva,size; };
    // Mapped sections used for static ELF images with no PT_DYNAMIC.
    std::vector<ElfLoaderSection> elf_loader_sections;
    // Oversized GNU unwind indices stay mapped. Published by load().
    std::shared_ptr<const ElfFrames> large_frames;
    // A validated static ELF can omit .eh_frame_hdr. Only these
    // images keep an auxiliary key -> FDE offset map.
    std::span<const std::uint8_t> unindexed_records;
    std::uint32_t unindexed_base=0;
    std::vector<std::pair<std::uint32_t,std::uint32_t>> unindexed_fdes;
    // Independent lazy views. Point queries need not enumerate
    // exception paths, resolver slots or xref seeds.
    std::once_flag relocation_once,exceptions_once;
    std::shared_ptr<const ElfRelocations> relocations;
    std::shared_ptr<const ElfExceptions> exceptions;
    std::vector<ElfEhFrame> protected_frames;
    std::uint32_t elf_frame_header=0;
    bool has_elf_unwind=false; // A usable FDE need not have an LSDA.
    std::vector<std::uint32_t> lsda_limits;
    // Positive proofs for pairs of indexed ELF frames. Each atomic key
    // contains both entries, so concurrent decoders may only evict one.
    mutable std::array<std::atomic<std::uint64_t>,64> split_frames{};
    // Cold frame -> unique entry, computed from its outgoing branches.
    mutable std::array<std::atomic<std::uint64_t>,64> split_parents{};

    NativeSymbols(Format format,Reader reader,Reader slot_reader=nullptr)
        : format(format), reader(reader), slot_reader(slot_reader) {}
    using NamedAddress=std::pair<std::string_view,std::uint32_t>;
    // Export identity is a property of the defining table and binding,
    // independent of whether the label also has a private definition.
    std::vector<NamedAddress> exported;
    // Executable definitions identified as STT_GNU_IFUNC.
    std::vector<std::uint32_t> elf_ifuncs;
    // Kept separate from code name and export resolution. UINT32_MAX is ambiguous.
    std::vector<NamedAddress> coff_crt_sentinels;
    std::span<const NamedAddress> definitions() const { return names; }
    std::span<const std::pair<std::uint32_t,std::string_view>> imported(const Image &image) {
        load_slots(image);
        return slots;
    }
    void add_function(std::uint32_t rva,std::uint32_t size,std::string_view name);
    void add_name(std::uint32_t rva,std::string_view name);
    void ambiguous_name(std::uint32_t rva) { ambiguous_names.push_back(rva); }
    void add_slot(std::uint32_t rva,std::string_view name);
    // An unread suffix could contain a second binding for any earlier slot.
    void discard_slots() { decltype(slots){}.swap(slots); mark_limited(); }
    void read_go(const Image &image);
    static bool pe_go_header(std::span<const std::uint8_t> data,const PeInfo &layout);
    static bool go_name(std::string_view name);
    bool go_code(std::uint32_t rva) const;
    void mark_limited() { truncated.store(true,std::memory_order_relaxed); }
    bool limited() const { return truncated.load(std::memory_order_relaxed); }
    const NativeSymbols &load(const Image &image);
    const std::vector<std::uint32_t> &entries() const { return starts; }
    // Only the bounded ELF definition reader writes this before load()
    // publishes names. Lazy import/slot truncation cannot affect its value.
    void mark_elf_names_limited() { elf_names_truncated=true; mark_limited(); }
    bool elf_names_limited() const { return elf_names_truncated; }
    std::optional<std::pair<std::uint32_t,std::uint32_t>> function(std::uint32_t rva) const;
    std::optional<std::uint32_t> resolve(std::string_view name) const;
    // Include aliases and ambiguous spellings. Callers interpreting a
    // particular name as a unique address must still use resolve().
    std::span<const std::pair<std::string_view,std::uint32_t>> prefix(std::string_view needle) const {
        if (needle.empty()) return {};
        const auto first=std::lower_bound(names.begin(),names.end(),needle,
                                          [](const auto &row,auto s){return row.first<s;});
        const auto last=std::partition_point(first,names.end(),[needle](const auto &row){
            return row.first.starts_with(needle);
        });
        return {first,last};
    }
    std::string_view label(std::uint32_t rva) const;
    // Empty string means anonymous. No value means ambiguous identity.
    std::optional<std::string_view> evidence_name(std::uint32_t rva) const;
    std::optional<std::uint32_t> next_named_address(std::uint32_t rva) const;
    std::pair<std::string_view,std::string_view> alias_pair(std::uint32_t rva) const;
    std::string_view slot_name(const Image &image,std::uint32_t rva);
    std::optional<std::uint32_t> slot(const Image &image,std::string_view name);

    // File bytes at an exact typed load. No substitution or runtime claim.
    struct FileScalar { std::uint32_t rva; unsigned bits; std::string literal; };
    bool scalar_candidate(const Image &image) const;
    std::optional<FileScalar> file_scalar(const Image &image,std::uint32_t rva,unsigned bits);

private:
    static constexpr std::uint64_t scalar_limit=64u<<10;
    static std::span<const std::uint8_t> scalar_bytes(const Image &image,std::uint32_t rva,std::uint64_t n);
    static bool scalar_layout(const Image &image);
    std::once_flag scalar_once;
    std::atomic_bool scalar_rejected=false;
    Reader reader,slot_reader;
    void load_slots(const Image &image);
    std::atomic_bool truncated=false;
    std::once_flag once;
    std::vector<std::pair<std::uint32_t,std::uint32_t>> ranges;
    std::vector<std::pair<std::uint32_t,std::uint32_t>> go_ranges;
    std::vector<std::uint32_t> starts;
    std::vector<std::pair<std::string_view,std::uint32_t>> names;
    std::vector<std::uint32_t> by_address;
    bool elf_names_truncated=false;
    std::vector<std::uint32_t> ambiguous_names;
    std::vector<std::pair<std::uint32_t,std::string_view>> slots;
    std::once_flag slot_once,slot_names_once;
    std::vector<std::uint32_t> slots_by_name;
};

// PE keeps the Win64 image model. COFF is an optional source of names.
std::unique_ptr<NativeSymbols> load_coff(std::span<const std::uint8_t> data,const PeInfo &layout);
} // namespace dfa::native
