#include "native_elf_records.hpp"

namespace dfa::native {
struct ElfRelocations {
    std::vector<ElfRelativePointer> pointers;
    std::vector<ElfClassBinding> class_bindings;
    LifecycleRoots roots;
    // A symbol in a relocation describes the requested name, not the
    // final definition selected by the loader.
    struct Binding { std::uint32_t slot; bool imported_function; std::string_view name; };
    std::vector<Binding> bindings;
    // Merged half-open intervals, including non-pointer writes.
    std::vector<std::pair<std::uint32_t,std::uint32_t>> writes;
    std::uint64_t relro=0,relro_end=0;
    bool valid=false,dynamic=false;
};

namespace {
using namespace elf_detail;
using Source=LifecycleSource;

bool untouched(const ElfRelocations &data,U32 slot,U32 bytes) {
    const auto &rows=data.writes;
    const auto it=std::lower_bound(rows.begin(),rows.end(),slot,
        [](const auto &r,U32 key){return r.second<=key;});
    return it==rows.end() || U64(slot)+bytes<=it->first;
}

std::optional<ElfRelativePointer> lookup(std::span<const ElfRelativePointer> rows,U32 slot) {
    const auto it=std::lower_bound(rows.begin(),rows.end(),slot,
        [](const auto &p,U32 key){return p.slot<key;});
    if (it!=rows.end() && it->slot==slot) return *it;
    return {};
}

// The dynamic segment is authoritative, even without section headers.
// Resolve only self-relative words with a unique full-width loader write.
// A second relocation, including a partial overlap, disqualifies a slot.
struct Loader {
    const Image &image;
    ElfRelocations &out;
    enum Tag : unsigned {
        PltSize=2,Got=3,Strings=5,Symbols=6,Rela=7,RelaSize=8,RelaEnt=9,
        StringSize=10,SymEnt=11,Init=12,Fini=13,PltType=20,JumpRel=23,
        InitArray=25,FiniArray=26,InitSize=27,FiniSize=28,Preinit=32,PreinitSize=33,
        RelrSize=35,Relr=36,RelrEnt=37
    };
    std::array<U64,38> tags{};
    U64 seen=0;
    Bytes symbols,strings;
    static constexpr unsigned max_records=1u<<21;
    // Fewer than 2^28 dynamic symbols fit in the RVA space. Keep
    // relocation evidence in the symbol word during the one loader pass.
    static constexpr U32 absolute=1u<<31,plus16=1u<<30,global=1u<<29,procedure=1u<<28;
    // These two binding bits are never combined for an ordinary symbol.
    static constexpr U32 irelative=absolute|procedure;
    static constexpr unsigned array_bytes_limit=8u<<20;
    struct Write { U32 begin,end,pointee,symbol; };
    std::vector<Write> writes;

    Bytes mapped(U64 va,U64 bytes) const {
        const auto rva=image.from_va(va);
        return rva ? slice(image.at(*rva),0,bytes) : Bytes{};
    }
    bool read_tags() {
        const auto file=image.bytes;
        auto ph=slice(file,field<U64>(file,32),U64(field<U16>(file,56))*56);
        Bytes data;
        for (;!ph.empty();ph=ph.subspan(56)) {
            const auto type=field<U32>(ph,0);
            const auto va=field<U64>(ph,16);
            if (type==0x6474e552) { // PT_GNU_RELRO
                const auto len=field<U64>(ph,40);
                if (!len) continue;
                if (out.relro_end || va>UINT64_MAX-len || !image.from_va(va) || !image.from_va(va+len-1)) return false;
                out.relro=va;
                // The trailing partial page is writable. The nominal
                // RELRO interval alone cannot protect its last words.
                out.relro_end=(va+len)&~U64(4095);
            } else if (type==2) {
                const auto size=field<U64>(ph,32);
                if (!data.empty() || !size || size%16 || size>4096*16u) return false;
                data=mapped(va,size);
                if (data.empty() || data.data()!=slice(file,field<U64>(ph,8),size).data()) return false;
            }
        }
        if (data.empty()) return true;
        out.dynamic=true;
        for (;!data.empty();data=data.subspan(16)) {
            const auto tag=field<U64>(data,0);
            if (!tag) break;
            if ((tag>=17 && tag<=19) || tag==0x6000000f || tag==0x60000011) return false; // REL or Android packed
            if (tag>=tags.size() || tag==1 || tag==15 || tag==29) continue;
            const auto bit=U64{1}<<tag;
            if (seen&bit) return false;
            seen|=bit;
            tags[tag]=field<U64>(data,8);
        }
        if (data.empty()) return false;
        if (tags[Symbols] && tags[SymEnt]==24 && tags[Strings] && tags[StringSize]) {
            if (const auto rva=image.from_va(tags[Symbols])) {
                symbols=image.at(*rva);
                if (tags[Strings]>tags[Symbols] && tags[Strings]-tags[Symbols]<symbols.size())
                    symbols=symbols.first(static_cast<std::size_t>(tags[Strings]-tags[Symbols]));
                strings=mapped(tags[Strings],tags[StringSize]);
            }
        }
        return true;
    }

    bool add(U64 va,U64 bytes,U32 target=UINT32_MAX,U32 symbol=0) {
        const auto slot=image.from_va(va);
        if (!slot || !bytes || bytes>image.pe.image_size-*slot || writes.size()>=max_records) return false;
        writes.push_back({*slot,*slot+static_cast<U32>(bytes),target,symbol});
        return true;
    }
    bool rela(Tag at,Tag size) {
        const auto count=tags[size];
        if (!count) return true;
        if (count%24 || count/24>max_records || !tags[at] ||
            (at==Rela ? tags[RelaEnt]!=24 : tags[PltType]!=Rela)) return false;
        const auto rows=mapped(tags[at],count);
        return !rows.empty() && rela_rows(rows,at);
    }
    bool rela_rows(Bytes rows,Tag at) {
        if (rows.size()%24 || rows.size()/24>max_records) return false;
        for (;!rows.empty();rows=rows.subspan(24)) {
            const auto va=field<U64>(rows,0),addend=field<U64>(rows,16);
            const auto type=field<U32>(rows,8),symbol=field<U32>(rows,12);
            if (!type) continue;
            if (type==8 && !symbol && at==Rela) { // R_X86_64_RELATIVE
                if (!add(va,8,image.from_va(addend).value_or(UINT32_MAX))) return false;
            } else if (type==37) { // R_X86_64_IRELATIVE names the resolver, not its result.
                const auto resolver=!symbol ? image.from_va(addend) : std::nullopt;
                if (!add(va,8,resolver.value_or(UINT32_MAX),irelative)) return false;
            } else if (type==5) { // COPY can overwrite several consecutive slots
                if (!symbol || symbol>=symbols.size()/24 ||
                    !add(va,std::max<U64>(8,field<U64>(symbols,std::size_t(symbol)*24+16)))) return false;
            } else {
                // Include all narrow writes conservatively. TLSDESC is
                // the only ordinary AMD64 relocation wider than a word.
                U32 ref=0;
                if (symbol && symbol<symbols.size()/24 && symbol<procedure) {
                    if (type==1 && at==Rela && (addend==0 || addend==16))
                        ref=symbol|absolute|(addend ? plus16 : 0);
                    else if (!addend && type==6 && at==Rela) ref=symbol|global;
                    else if (!addend && type==7 && at==JumpRel) ref=symbol|procedure;
                    else if (!addend && (type==1 || type==6 || type==7)) ref=symbol;
                }
                if (!add(va,type==36 ? 16 : 8,UINT32_MAX,ref)) return false;
            }
        }
        return true;
    }
    // Only a sealed, single R_X86_64_64 write can identify one of
    // these roles. In particular GLOB_DAT, COPY, IFUNC and PLT entries
    // never prove an in-image virtual method. An object may still be
    // preempted at load time, even with a definition in this image.
    void class_binding(const Write &w,Bytes symbol,std::string_view name) {
        using K=ElfClassBinding;
        const auto va=image.pe.image_base+w.begin;
        if (!(va>=out.relro && va+8<=out.relro_end) && !image.readonly_section(w.begin,8)) return;
        const auto type=symbol[4]&15;
        if (w.symbol&plus16) {
            if (type!=1 && type!=0) return;
            if (name=="_ZTVN10__cxxabiv117__class_type_infoE") out.class_bindings.push_back({w.begin,0,K::Plain});
            else if (name=="_ZTVN10__cxxabiv120__si_class_type_infoE") out.class_bindings.push_back({w.begin,0,K::Single});
            else if (name=="_ZTVN10__cxxabiv121__vmi_class_type_infoE") out.class_bindings.push_back({w.begin,0,K::Multiple});
            return;
        }
        const auto section=field<U16>(symbol,6);
        if (!section || section>=0xff00) return;
        const auto target=image.from_va(field<U64>(symbol,8));
        if (!target || !*target) return;
        if (type==2 && !image.at(*target,true).empty())
            out.class_bindings.push_back({w.begin,*target,(w.symbol&global) ? K::GlobalMethod : K::Method});
        else if (!(w.symbol&global) && type==1 && !image.at(*target).empty()) {
            if (name.starts_with("_ZTI")) out.class_bindings.push_back({w.begin,*target,K::TypeInfo});
            else if (name.starts_with("_ZTS")) out.class_bindings.push_back({w.begin,*target,K::TypeName});
        }
    }
    bool relocate() {
        if (!rela(Rela,RelaSize) || !rela(JumpRel,PltSize)) return false;
        if (!out.dynamic && field<U16>(image.bytes,16)==2) {
            for (const auto &section:image.symbols->elf_loader_sections) {
                if (section.type!=4) continue;
                if (!rela_rows(image.at(section.rva).first(section.size),JumpRel)) return false;
            }
        }
        if (tags[Got] && tags[PltSize] && !add(tags[Got],24)) return false;
        if (const auto size=tags[RelrSize]) {
            if (size%8 || size/8>max_records || !tags[Relr] || tags[RelrEnt]!=8) return false;
            const auto data=mapped(tags[Relr],size);
            if (data.empty() || !packed_slots(image,data,0,image.pe.image_size,[&](U64 va,U64 width) {
                const auto raw=mapped(va,width);
                return add(va,width,raw.empty() ? UINT32_MAX : image.from_va(field<U64>(raw,0)).value_or(UINT32_MAX));
            })) return false;
        }
        const auto less=[](const Write &a,const Write &b){return a.begin<b.begin;};
        if (!std::is_sorted(writes.begin(),writes.end(),less))
            std::sort(writes.begin(),writes.end(),less);
        for (std::size_t i=0;i<writes.size();++i) {
            const auto &w=writes[i];
            auto &merged=out.writes;
            const bool left=!merged.empty() && merged.back().second>w.begin;
            const bool right=i+1<writes.size() && writes[i+1].begin<w.end;
            if (!merged.empty() && merged.back().second>=w.begin)
                merged.back().second=std::max(merged.back().second,w.end);
            else merged.emplace_back(w.begin,w.end);
            if (w.symbol==irelative) {
                if (left || right || (w.begin&7) || !data_slot(w.begin) ||
                    !root(w.pointee,Source::ElfIrelative,w.begin)) out.roots.complete=false;
                continue;
            }
            if (left || right || w.end-w.begin!=8 || (w.begin&7) || image.at(w.begin).size()<8 ||
                !image.at(w.begin,true).empty()) continue;
            if (w.pointee!=UINT32_MAX) {
                const auto va=image.pe.image_base+w.begin;
                const bool sealed=(va>=out.relro && va+8<=out.relro_end) || image.readonly_section(w.begin,8);
                out.pointers.push_back({w.begin,w.pointee,sealed});
            } else if (w.symbol) {
                const auto index=w.symbol&~(absolute|plus16|global|procedure);
                if (!index || index>=symbols.size()/24) continue;
                const auto symbol=symbols.subspan(std::size_t(index)*24,24);
                const auto name=string_at(strings,field<U32>(symbol,0));
                if (name.empty()) continue;
                if (!(w.symbol&plus16)) {
                    // A single, aligned GLOB_DAT or JUMP_SLOT for a strong
                    // undefined STT_FUNC can attest an external transfer.
                    // Never use this to infer its target, ABI or return type.
                    const bool external=(w.symbol&(procedure|global)) && symbol[4]==0x12 && !symbol[5] &&
                        !field<U16>(symbol,6) && !field<U64>(symbol,8) && !field<U64>(symbol,16);
                    out.bindings.push_back({w.begin,external,name});
                }
                if ((w.symbol&(absolute|global)) && name.starts_with("_Z")) class_binding(w,symbol,name);
            }
        }
        return true;
    }

    bool data_slot(U32 rva) const {
        const auto &mappings=image.pe.sections;
        const auto next=std::ranges::upper_bound(mappings,rva,{},&PeSection::rva);
        if (next==mappings.begin()) return false;
        const auto &section=*std::prev(next);
        return !(section.characteristics&0x20000000u) && U64(rva)-section.rva+8<=section.vsize;
    }
    bool root(std::optional<U32> target,Source source,std::optional<U32> slot={}) {
        if (!target || image.at(*target,true).empty()) return false;
        out.roots.entries.push_back({*target,source,slot});
        return true;
    }
    bool array(U32 rva,Bytes words,Source source,bool fixed) {
        if (words.empty() || words.size()%8 || words.size()>array_bytes_limit || rva%8) return false;
        bool complete=true;
        for (U32 offset=0;offset<words.size();offset+=8) {
            const auto slot=rva+offset;
            if (const auto p=lookup(out.pointers,slot)) complete&=root(p->target,source,slot);
            else if (fixed && untouched(out,slot,8)) {
                if (const auto va=field<U64>(words,offset)) complete&=root(image.from_va(va),source,slot);
            } else if (field<U64>(words,offset) || !untouched(out,slot,8)) complete=false;
        }
        return complete;
    }
    bool dynamic_array(Tag addr,Tag length,Source source) {
        const auto size=tags[length];
        if (!size) return !tags[addr] || (seen&(U64{1}<<length));
        const auto rva=image.from_va(tags[addr]);
        return tags[addr] && rva && array(*rva,mapped(tags[addr],size),source,field<U16>(image.bytes,16)==2);
    }
    bool read() {
        if (!read_tags() || !relocate()) return false;
        if (tags[Init]) out.roots.complete&=root(image.from_va(tags[Init]),Source::ElfInit);
        if (tags[Fini]) out.roots.complete&=root(image.from_va(tags[Fini]),Source::ElfFini);
        out.roots.complete&=dynamic_array(Preinit,PreinitSize,Source::ElfPreinitArray);
        out.roots.complete&=dynamic_array(InitArray,InitSize,Source::ElfInitArray);
        out.roots.complete&=dynamic_array(FiniArray,FiniSize,Source::ElfFiniArray);
        if (!out.dynamic && field<U16>(image.bytes,16)==2) {
            for (const auto &section:image.symbols->elf_loader_sections) {
                if (section.type<14) continue;
                const auto source=section.type==14 ? Source::ElfInitArray :
                    section.type==15 ? Source::ElfFiniArray : Source::ElfPreinitArray;
                out.roots.complete&=array(section.rva,image.at(section.rva).first(section.size),source,true);
            }
        }
        return true;
    }
};

const ElfRelocations &loaded(const Image &image) {
    static const ElfRelocations empty;
    if (!image.is_elf()) return empty;
    auto &table=*image.symbols;
    std::call_once(table.relocation_once,[&] {
        auto data=std::make_shared<ElfRelocations>();
        if (Loader{image,*data}.read()) {
            data->valid=true;
            table.relocations=std::move(data);
        }
    });
    return table.relocations ? *table.relocations : empty;
}
} // namespace

std::span<const ElfClassBinding> elf_class_bindings(const Image &image) {
    return loaded(image).class_bindings;
}
const ElfClassBinding *elf_class_binding(const Image &image,std::uint32_t slot) {
    const auto rows=elf_class_bindings(image);
    const auto it=std::lower_bound(rows.begin(),rows.end(),slot,
        [](const auto &r,std::uint32_t key){return r.slot<key;});
    return it!=rows.end() && it->slot==slot ? &*it : nullptr;
}
std::span<const ElfRelativePointer> elf_relative_pointers(const Image &image) {
    return loaded(image).pointers;
}
std::optional<ElfRelativePointer> elf_relative_pointer(const Image &image,std::uint32_t slot) {
    return lookup(elf_relative_pointers(image),slot);
}
bool elf_relro(const Image &image,std::uint32_t slot,std::uint32_t bytes) {
    const auto &data=loaded(image);
    const auto va=image.pe.image_base+slot;
    return data.valid && va>=data.relro && va<data.relro_end && bytes<=data.relro_end-va;
}
std::optional<ElfRelativePointer> elf_loaded_pointer(const Image &image,std::uint32_t slot) {
    const auto &data=loaded(image);
    if (!data.valid || (slot&7)) return {};
    if (const auto p=lookup(data.pointers,slot)) return p;
    // A bare image without PT_DYNAMIC has no fixups. Absolute addressing
    // in that image uses the supplied link-time coordinates.
    if ((data.dynamic && field<U16>(image.bytes,16)!=2) || !untouched(data,slot,8)) return {};
    const auto bytes=image.at(slot);
    if (bytes.size()<8 || !image.at(slot,true).empty()) return {};
    const auto target=image.from_va(field<U64>(bytes,0));
    if (!target) return {};
    return ElfRelativePointer{slot,*target,elf_relro(image,slot,8) || image.readonly_section(slot,8)};
}
const LifecycleRoots &elf_lifecycle_roots(const Image &image) {
    static const LifecycleRoots incomplete{{},false};
    const auto &data=loaded(image);
    return data.valid ? data.roots : incomplete;
}
bool elf_loader_complete(const Image &image) {
    return elf_lifecycle_roots(image).complete;
}
bool elf_unrelocated(const Image &image,std::uint32_t slot,std::uint32_t bytes) {
    const auto &data=loaded(image);
    return data.valid && slot<image.pe.image_size && bytes<=image.pe.image_size-slot &&
           untouched(data,slot,bytes);
}
std::string_view elf_relocation_name(const Image &image,std::uint32_t slot,ElfBinding use) {
    const auto &names=loaded(image).bindings;
    const auto it=std::ranges::lower_bound(names,slot,{},&ElfRelocations::Binding::slot);
    if (it==names.end() || it->slot!=slot || (use==ElfBinding::FunctionImport && !it->imported_function)) return {};
    return it->name;
}
} // namespace dfa::native
