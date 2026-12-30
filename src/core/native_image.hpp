#pragma once

#include "dfa/pe.hpp"
#include "dfa/minidump.hpp"
#include "lifecycle_roots.hpp"
#include "native_elf.hpp"
#include "native_macho.hpp"
#include "native_pdb.hpp"
#include "debug/names.hpp"
#include "native_project.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <limits>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>

namespace dfa::native {
std::string hex_rva(std::uint64_t value);
std::string msvc_class_name(std::string_view raw);
struct NoReturnImports {
    std::vector<std::uint32_t> exits, unwinds;
    // A raise can return unless its noncontinuable flag is established.
    // The remaining slot lists are ABI evidence, never terminal by themselves.
    std::vector<std::uint32_t> raises, setjmps;
    // Views into the static table, never the mapping of a previous image.
    struct LibcSlot {std::uint32_t slot; std::string_view name,inputs;};
    std::vector<LibcSlot> libc;
    // A self-referencing ELF PLT slot is only a candidate. Its complete
    // local definition must still be checked before dropping fall-through.
    struct Definition {std::uint32_t slot,begin,end; bool unwind;};
    std::vector<Definition> definitions;
    const Definition *definition(std::int64_t slot) const {
        if (slot<0 || slot>UINT32_MAX || definitions.empty()) return nullptr;
        const auto it=std::ranges::lower_bound(definitions,std::uint32_t(slot),{},&Definition::slot);
        return it!=definitions.end() && it->slot==slot ? &*it : nullptr;
    }
    // An optional setup operation in a C++ cleanup, never a stop itself.
    std::optional<std::uint32_t> begin_catch;
    // One image, one ABI. Cache a target and its proof in the same
    // atomic word. Concurrent collisions can evict, never mix results.
    static constexpr unsigned proof_bits=13;
    using Proofs=std::array<std::atomic<std::uint64_t>,1u<<proof_bits>;
    std::unique_ptr<Proofs> proofs;
    std::atomic<std::uint64_t> &proof(std::uint32_t target) const {
        const auto hash=(target^(target>>12))*2654435761u;
        return (*proofs)[hash>>(32-proof_bits)];
    }
    bool empty() const { return exits.empty() && unwinds.empty() && raises.empty(); }
};

struct Image {
    bool legacy_text=false; // Fixed for this image/session, never changed by a page request.
    std::span<const std::uint8_t> bytes;
    PeDirectoryInfo import_directory;
    PeXrefDirectories xref_dirs;
    PeInfo pe;
    std::unique_ptr<DumpModule> dump;
    std::unique_ptr<NativeSymbols> symbols;
    std::unique_ptr<NativeSymbols> coff;
    std::unique_ptr<const Project> project;
    mutable std::once_flag lifecycle_once;
    mutable LifecycleRoots lifecycle;
    // File-backed images borrow the session path for adjacent PDB lookup.
    // A dump has no adjacent image file.
    const std::filesystem::path *input_path=nullptr;
    mutable std::unique_ptr<DebugTypes> debug;
    // Displaying an S_PUB32 must not turn on ABI hints for later commands.
    // Share the physical mapping, but only the type lookup opens that view.
    mutable std::once_flag debug_names_once;
    mutable debug::Names debug_names;
    mutable std::once_flag pdb_once;
    mutable std::unique_ptr<PdbTypes> pdb_file;
    mutable PdbTypes *pdb=nullptr;
    PdbTypes *local_pdb() const {
        if (symbols || !input_path) return nullptr;
        std::call_once(pdb_once,[this]{pdb_file=std::make_unique<PdbTypes>(*this,*input_path);});
        return pdb_file.get();
    }
    bool is_elf() const { return symbols && symbols->format==NativeSymbols::Format::Elf; }
    bool is_macho() const { return symbols && symbols->format==NativeSymbols::Format::MachO; }
    bool sysv_abi() const { return symbols!=nullptr; }
    // True only for code covered by a corroborated Go runtime record.
    // The record by itself does not distinguish ABIInternal from ABI0.
    bool go_code(std::uint32_t rva) const {
        auto *table=symbols ? symbols.get() : coff.get();
        return table && table->has_go_section && table->load(*this).go_code(rva);
    }
    bool has_entry() const { return symbols ? symbols->has_entry : pe.entry_rva!=0; }

    struct GuardSlots {
        std::uint32_t check=0,dispatch=0;
        bool overlaps(std::uint32_t slot) const {
            const auto intersects=[slot](std::uint32_t address) {
                return address && std::uint64_t(slot)<std::uint64_t(address)+8 &&
                       std::uint64_t(address)<std::uint64_t(slot)+8;
            };
            return intersects(check) || intersects(dispatch);
        }
    };
    const GuardSlots &guard_slots() const;
    mutable std::once_flag guard_once;
    mutable GuardSlots guards;

    // All consumers of raw tables share the same loader-write checks.
    // This index also covers unnamed and delay-loaded slots.
    struct LoaderRange { std::uint32_t begin; std::uint64_t end; };
    mutable std::once_flag loader_once;
    mutable std::vector<LoaderRange> loader_slots;
    mutable bool loader_valid=false;
    bool loader_unchanged(std::uint32_t slot,unsigned width) const;

    // Built on the first RIP-relative indirect call/jump in the session.
    struct ImportRange {
        std::uint32_t first, lookup, name, count;
        bool delayed;
    };
    bool has_imports() const { return symbols || import_directory.present || xref_dirs.delay_imports.present; }
    mutable std::optional<std::vector<ImportRange>> imports;
    mutable std::once_flag import_once;
    struct PeImportBudget {
        // Per table. Stop before an unterminated or oversized table supplies slots.
        static constexpr std::size_t descriptors=4096, thunks=262144;
    };
    mutable bool imports_complete=true;
    std::span<const ImportRange> pe_import_ranges(bool *complete=nullptr) const;
    std::string_view pe_import_module(const ImportRange &range) const;
    std::string import_slot_name(std::uint32_t slot) const;
    std::optional<std::uint32_t> import_slot(std::string_view qualified) const;
    struct RuntimePiece {
        std::uint32_t entry, entry_end, begin, end, handler = 0, handler_data = 0;
        unsigned handler_flags = 0;
        // A PE extent can exist without a readable UNWIND_INFO record.
        bool win64_unwind = false;
    };
    std::optional<RuntimePiece> runtime_piece(std::uint32_t rva) const;
    std::optional<std::uint32_t> preceding_runtime_end(std::uint32_t rva) const;
    bool runtime_start(std::uint32_t rva,std::pair<std::uint32_t,std::uint32_t> &interior) const;
    struct StackAllocation {
        std::uint32_t begin, body, end, bytes, probe_call=0, first_save=UINT32_MAX;
        // Original register values pushed at the offsets certified by unwind
        // data. This does not by itself prove restoration on any exit.
        unsigned pushed=0,saved_bytes=0;
        // Byte mask for saves in the caller's incoming Win64 home space.
        std::uint32_t saved_home=0;
        std::int64_t stack_pointer() const {return -std::int64_t(bytes)-saved_bytes;}
        unsigned outgoing() const { return std::min(bytes,first_save); }
        static std::uint32_t home_bytes(std::int64_t start,std::int64_t end) {
            const auto lo=std::clamp<std::int64_t>(start,8,40)-8;
            const auto hi=std::clamp<std::int64_t>(end,8,40)-8;
            return lo>=hi ? 0 : std::uint32_t((UINT64_C(1)<<hi)-(UINT64_C(1)<<lo));
        }
    };
    // An in-prologue request must identify the verified probe call itself.
    std::optional<StackAllocation> fixed_stack_allocation(std::uint32_t call,bool at_probe=false) const;
    struct FrameOp {
        enum Kind { Push, Allocate, Save, SaveXmm, SetFrame } kind;
        unsigned end, reg, value; // Instruction end, register id, byte count or slot relative to the final RSP.
    };
    bool matches_frame(std::uint32_t begin,std::uint32_t end,std::span<const FrameOp> proof) const;
    // Check only the entry's physical prologue, even if the logical
    // function also has contiguous chained runtime records.
    bool matches_primary_frame(std::uint32_t begin,std::uint32_t body,std::span<const FrameOp> proof) const;
    // Normal-flow display only, after proving the cleanup roots separate.
    bool matches_cleanup_frame(std::uint32_t begin,std::uint32_t end,std::span<const FrameOp> proof) const;
    bool matches_cold_frame(std::uint32_t site,const RuntimePiece &cold) const;
    std::vector<RuntimePiece> split_frames(const RuntimePiece &cold) const;
    struct UnwindPeers;
    mutable std::once_flag unwind_peers_once;
    mutable std::shared_ptr<UnwindPeers> unwind_peers;
    std::optional<std::pair<std::uint32_t,std::uint32_t>> function_range(std::uint32_t rva) const {
        if (auto p=runtime_piece(rva)) return std::pair{p->begin,p->end};
        return {};
    }
    std::optional<std::pair<std::uint32_t,std::uint32_t>> function_home(std::uint32_t rva,
                                                                       std::uint32_t *handler=nullptr) const {
        if (auto p=runtime_piece(rva)) {
            if (handler && p->handler && !at(p->handler,true).empty()) *handler=p->handler;
            return std::pair{p->entry,p->entry_end};
        }
        return {};
    }
    std::size_t inferred_length(std::uint32_t start, std::size_t limit) const;
    std::optional<std::uint32_t> preceding_export(std::uint32_t target) const;
    // A search window for frame-less PE exports. This is never a function boundary.
    std::optional<std::pair<std::uint32_t,std::uint32_t>> export_window(std::uint32_t ip) const;
    const std::vector<std::uint32_t> &executable_exports() const;
    mutable std::once_flag export_entries_once;
    mutable std::vector<std::uint32_t> export_entries;
    mutable std::once_flag export_names_once;
    mutable std::vector<std::pair<std::uint32_t,std::uint32_t>> names_by_rva;
    std::span<const std::pair<std::uint32_t,std::uint32_t>> export_aliases(std::uint32_t rva) const;
    std::string export_label(std::uint32_t rva,std::size_t limit=96) const;
    std::optional<std::uint32_t> coff_rva(std::string_view name) const;
    std::string coff_label(std::uint32_t rva,std::size_t limit) const;
    std::string compact_callee(std::uint32_t rva,bool repeated=false) const;
    std::string public_callee(std::uint32_t rva,bool repeated=false) const;
    std::optional<std::uint32_t> incremental_target(std::uint32_t entry) const;
    std::string data_operand(std::uint32_t rva) const;
    std::string display_name(std::uint32_t rva,std::size_t limit=96) const {
        if (project) if (auto name=project->label(rva);!name.empty()) return std::string(name);
        auto name=export_label(rva,limit);
        if (name.empty() && coff) return coff_label(rva,limit);
        return name;
    }
    bool vectorcall_entry(std::uint32_t rva) const;
    mutable std::once_flag exits_once;
    mutable NoReturnImports exit_slots;
    struct CallbackWrites;
    mutable std::once_flag callback_writes_once;
    mutable std::shared_ptr<const CallbackWrites> callback_writes;
    struct InputSummaries;
    mutable std::once_flag inputs_once;
    mutable std::shared_ptr<InputSummaries> input_summaries;
    struct CallPeerCache;
    mutable std::once_flag peers_once;
    mutable std::shared_ptr<CallPeerCache> call_peers;
    struct DispatchCatalog;
    mutable std::once_flag dispatch_once;
    mutable std::shared_ptr<const DispatchCatalog> dispatch_catalog;
    const NoReturnImports &nonreturning_imports() const;

    explicit Image(std::span<const std::uint8_t> data, std::string_view module={}) : bytes(data) {
        if (minidump_file(data)) {
            dump=std::make_unique<DumpModule>(read_dump_module(data,module));
            pe=read_dump_layout(data,*dump,&import_directory,&xref_dirs);
            if (pe.valid) prepare_dump_windows();
        } else if (!module.empty()) pe.error="--module requires a Windows minidump";
        else if (elf_magic(data)) symbols=load_elf(data,pe);
        else if (macho_magic(data)) symbols=load_macho(data,pe);
        else {
            pe=read_pe_layout(data,&import_directory,&xref_dirs);
            coff=load_coff(data,pe);
        }
    }

    // Only a direct file span can be converted to an input-file offset.
    static constexpr std::uint32_t lookahead=65536;
    struct DumpWindows;
    std::shared_ptr<DumpWindows> windows;
    void prepare_dump_windows();
    std::uint32_t available_end(std::uint32_t rva,std::size_t available) const;
    const PeSection *dump_section_at(std::uint32_t rva,std::size_t size) const;
    // Linear scans use short-lived storage at a record boundary.
    std::span<const std::uint8_t> stream_at(std::uint32_t rva,std::uint32_t end,
                                            std::span<std::uint8_t> scratch) const;
    std::span<const std::uint8_t> joined_at(std::uint32_t rva,std::span<const std::uint8_t> raw) const;

    std::span<const std::uint8_t> at(std::uint32_t rva, bool executable = false) const {
        const auto raw=physical_at(rva,executable);
        if (!windows || raw.size()>=lookahead || raw.empty()) return raw;
        return joined_at(rva,raw);
    }

    std::span<const std::uint8_t> physical_at(std::uint32_t rva, bool executable = false) const {
        if (rva >= pe.image_size)
            return {};
        // ELF, Mach-O and dump loaders reject overlaps and sort mappings.
        // PE keeps its original first-matching section semantics.
        std::span<const PeSection> mappings(pe.sections);
        if ((symbols || dump) && mappings.size()>8) {
            const auto it=std::upper_bound(mappings.begin(),mappings.end(),rva,
                                           [](auto value,const auto &s){return value<s.rva;});
            if (it==mappings.begin()) return {};
            mappings=mappings.subspan(static_cast<std::size_t>(it-mappings.begin()-1),1);
        }
        for (const auto &section : mappings) {
            if (rva < section.rva || (executable && !(section.characteristics & 0x20000000u)))
                continue;
            const auto delta = rva - section.rva;
            const auto span = section.vsize ? std::min(section.raw_size, section.vsize) : section.raw_size;
            if (delta >= span)
                continue;
            const auto offset = std::uint64_t(section.raw_offset) + delta;
            if (offset >= bytes.size())
                return {};
            const auto count = std::min<std::uint64_t>({span - delta, bytes.size() - offset, pe.image_size - rva});
            return bytes.subspan(static_cast<std::size_t>(offset), static_cast<std::size_t>(count));
        }
        return {};
    }

    bool contiguous_code(std::uint32_t start, std::size_t length) const {
        if (windows) return at(start,true).size()>=length;
        const auto end = std::uint64_t(start) + length;
        return std::none_of(pe.sections.begin(), pe.sections.end(), [&](const auto &section) {
            return (section.characteristics & 0x20000000u) && section.rva > start && section.rva < end;
        });
    }

    std::optional<std::uint32_t> from_va(std::uint64_t va) const {
        if (va < pe.image_base || va - pe.image_base >= pe.image_size)
            return {};
        return static_cast<std::uint32_t>(va - pe.image_base);
    }

    static std::optional<std::uint64_t> number(std::string_view value) {
        const bool decimal = value.starts_with("dec:");
        if (decimal) value.remove_prefix(4);
        else if (value.starts_with("0x") || value.starts_with("0X")) value.remove_prefix(2);
        if (value.empty()) return {};
        std::uint64_t n;
        const auto end = value.data() + value.size();
        const auto r = std::from_chars(value.data(), end, n, decimal ? 10 : 16);
        if (r.ec != std::errc{} || r.ptr != end) return {};
        return n;
    }
    struct ExportLookup {
        std::optional<std::uint32_t> rva;
        std::string_view forwarder;
        bool ambiguous=false;
    };
    struct PeExportAddresses {
        std::span<const std::uint8_t> header, targets;
    };
    // An empty table is valid. A malformed declaration returns nullopt.
    std::optional<PeExportAddresses> pe_export_addresses() const;
    std::string_view pe_export_forwarder(std::uint32_t rva) const;
    ExportLookup lookup_export(std::string_view name) const;
    std::optional<std::uint32_t> export_rva(std::string_view name) const { return lookup_export(name).rva; }
    std::optional<std::uint32_t> from_offset(std::uint64_t offset) const {
        if (offset >= bytes.size()) return {};
        std::optional<std::uint32_t> found;
        for (const auto &section : pe.sections) {
            const auto length=section.vsize ? std::min(section.vsize,section.raw_size) : section.raw_size;
            if (offset < section.raw_offset || offset-section.raw_offset >= length) continue;
            const auto rva=section.rva+(offset-section.raw_offset);
            if (found || rva>=pe.image_size) return {};
            const auto mapped=physical_at(static_cast<std::uint32_t>(rva));
            if (mapped.empty() || mapped.data()!=bytes.data()+offset) return {};
            found=static_cast<std::uint32_t>(rva);
        }
        return found;
    }
    const PeSection *readonly_section(std::uint32_t rva, std::size_t size, bool allow_code = false) const;
    struct StringSpan { std::uint32_t first, end; bool wide, verified; };
    std::optional<StringSpan> string_span(std::uint32_t hit, bool wide) const;
    std::string literal(std::uint32_t rva) const;
    std::optional<std::string> float_literal(std::uint32_t rva, unsigned bits, bool substitute=false) const;
    std::optional<std::uint64_t> fixed_word(std::uint32_t rva,unsigned bits) const;
    std::optional<std::uint64_t> fixed_float_bits(std::uint32_t rva,unsigned bits) const;
    static std::string float_text(std::uint64_t value,unsigned bits);

    std::optional<std::uint32_t> resolve(std::string_view value) const {
        if (project) if (auto address=project->resolve(value)) return address;
        const auto original = value;
        if (value.starts_with("sym:")) {
            const auto name=value.substr(4);
            if (!symbols) {
                if (coff) {
                    const auto matches=coff->load(*this).prefix(name);
                    if (!matches.empty() && matches.front().first==name) return coff_rva(name);
                }
                const auto match=lookup_export(name);
                if (match.rva || match.ambiguous || !match.forwarder.empty()) return match.rva;
                return native::debug::names(*this).resolve(name);
            }
            const auto plain=export_rva(name);
            if (plain || !is_elf()) return plain;
            if (name.find('@')==name.npos) {
                const auto found=symbols->load(*this).prefix(name);
                if (!found.empty() && found.front().first==name) return {};
                return native::debug::names(*this).resolve(name);
            }
            const auto &table=symbols->load(*this);
            if (table.elf_names_limited() || table.has_go_section) return {};
            const auto literals=table.prefix(name);
            if (!literals.empty() && literals.front().first==name) return {};
            return elf_symbol_version(*this,name);
        }
        if (symbols && value.starts_with("got:")) return symbols->slot(*this,value.substr(4));
        if (symbols && value.starts_with("got[") && value.ends_with(']'))
            return symbols->slot(*this,value.substr(4,value.size()-5));
        if (value.starts_with("export:")) return export_rva(value.substr(7));
        if (value.starts_with("iat[") && value.ends_with(']'))
            return import_slot(value.substr(4, value.size() - 5));
        if (value.find('!') != value.npos) return import_slot(value);
        if (value == "entry") {
            if (symbols && !has_entry()) return {};
            return pe.entry_rva;
        }
        // Pseudo-C displays image-relative symbols that can be pasted back
        // into a query even when the preferred PE base is unusually low.
        const bool label = value.starts_with('L');
        const bool symbol = label || value.starts_with("sub_") || value.starts_with("fn_") || value.starts_with("image+");
        if (label) {
            value.remove_prefix(1);
            if (value.ends_with(':')) value.remove_suffix(1);
        } else if (symbol) {
            value.remove_prefix(value.starts_with("sub_") ? 4 : value.starts_with("fn_") ? 3 : 6);
        }
        const bool offset = !symbol && value.starts_with("off:");
        const bool va = !symbol && value.starts_with("va:");
        const bool explicit_rva = !symbol && (value.starts_with("rva:") || value.starts_with("+0x") || value.starts_with("+0X"));
        if (symbol && value.empty()) return {};
        if (value.starts_with('+') && explicit_rva)
            value.remove_prefix(1);
        else if (offset || va || explicit_rva)
            value.remove_prefix(value.find(':') + 1);
        const bool decimal = value.starts_with("dec:");
        const auto parsed = number(value);
        if (!parsed) {
            if (original.find(':')!=original.npos) return {};
            if (auto address=export_rva(original)) return address;
            return coff_rva(original);
        }
        const auto n = *parsed;
        if (va)
            return from_va(n);
        if (!offset) {
            if (n < pe.image_size)
                return static_cast<std::uint32_t>(n);
            return explicit_rva || symbol || decimal || is_elf() ? std::nullopt : from_va(n);
        }
        return from_offset(n);
    }
};

// Only probe a remote unwind row when an actual edge leaves the current span.
// Reaching a cold piece does not authorize decoding any bytes in the gap.
struct FunctionRegions {
    using Span = std::pair<std::uint32_t,std::uint32_t>;
    const Image &image;
    Span initial;
    bool bounded;
    bool fragment = false;
    std::optional<std::uint32_t> owner;
    std::vector<Span> pieces;
    std::vector<std::uint32_t> unrelated;

    bool linked_elf_frame(Span other);
    bool linked_mingw_frame(Span other);

    // Probe one byte past a fall-through to distinguish a known entry from
    // the end of the file-backed span or the caller's scan window.
    bool ends_at_entry() const {
        if (bounded) return false;
        const auto size=std::size_t(initial.second-initial.first);
        return size<image.at(initial.first,true).size() && image.inferred_length(initial.first,size+1)==size;
    }

    Span locate(std::uint32_t ip,bool branch=false) {
        if (ip >= initial.first && ip < initial.second) return initial;
        if (!bounded || (fragment && ip < initial.first)) return {};
        for (const auto &span : pieces)
            if (ip >= span.first && ip < span.second) return span;
        if (!owner) {
            const auto p = image.runtime_piece(initial.first);
            owner = p ? p->entry : UINT32_MAX;
        }
        const auto p = image.runtime_piece(ip);
        if (!p || (p->begin <= initial.first && initial.first < p->end)) return {};
        if (p->entry!=*owner) {
            if (!branch || fragment || *owner!=initial.first) return {};
            const Span cold{p->begin,p->end};
            if (!(image.is_elf() ? linked_elf_frame(cold) :
                  !image.symbols && p->win64_unwind && p->handler && linked_mingw_frame(cold))) return {};
        }
        pieces.emplace_back(p->begin, p->end);
        return pieces.back();
    }
};
} // namespace dfa::native
