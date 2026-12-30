#include "native_elf.hpp"
#include "native_elf_records.hpp"
#include "native_image.hpp"
#include "native_noreturn.hpp"
#include "native_unwind.hpp"
#include <array>
#include <bit>
#include <cstring>

namespace dfa::native {
namespace {
using Bytes=std::span<const std::uint8_t>;
using U16=std::uint16_t;
using U32=std::uint32_t;
using U64=std::uint64_t;
constexpr U32 MaxSymbols=1u<<20;

using elf_detail::field;
using elf_detail::slice;
using elf_detail::string_at;
using elf_detail::packed_slots;

// Section metadata is optional. Only PT_LOAD governs address translation,
// including when the section table has been removed entirely.
struct Sections {
    Bytes file,rows;
    bool limited=false;
    explicit Sections(Bytes data) : file(data) {
        const auto offset=field<U64>(file,40);
        if (offset<64 || field<U16>(file,58)!=64) return;
        auto count=U64(field<U16>(file,60));
        if (!count) {
            const auto first=slice(file,offset,64);
            if (first.empty()) return;
            count=field<U64>(first,32);
        }
        limited=count>262144;
        if (!limited) rows=slice(file,offset,count*64);
    }
    Bytes row(U32 index) const { return slice(rows,U64(index)*64,64); }
    Bytes strings(U32 index) const {
        const auto header=row(index);
        if (header.empty() || field<U32>(header,4)!=3) return {}; // SHT_STRTAB
        return slice(file,field<U64>(header,24),field<U64>(header,32));
    }
};

// Validate section storage against one load command before trusting a name
// or an extent. Never map an SHT_NOBITS section back to arbitrary file bytes.
std::optional<U32> allocated(const PeInfo &layout,Bytes section) {
    if (section.empty() || !(field<U64>(section,8)&2)) return {};
    const auto va=field<U64>(section,16),size=field<U64>(section,32);
    if (!size || va<layout.image_base || va-layout.image_base>=layout.image_size) return {};
    const auto rva=static_cast<U32>(va-layout.image_base);
    const auto it=std::upper_bound(layout.sections.begin(),layout.sections.end(),rva,
                                   [](U32 address,const auto &s){return address<s.rva;});
    if (it==layout.sections.begin()) return {};
    const auto &segment=*std::prev(it);
    const auto delta=rva-segment.rva;
    if (delta>=segment.vsize || size>segment.vsize-delta) return {};
    if (field<U32>(section,4)==8) {
        if (delta<segment.raw_size) return {};
    } else if (delta>=segment.raw_size || size>segment.raw_size-delta ||
               field<U64>(section,24)!=segment.raw_offset+delta) return {};
    return rva;
}

void named_sections(Bytes file,const PeInfo &layout,NativeSymbols &table) {
    const Sections sections(file);
    if (sections.limited) table.mark_limited();
    if (sections.rows.empty()) return;
    const auto index=field<U16>(file,62);
    const auto names=sections.strings(index==0xffff ? field<U32>(sections.row(0),40) : index);
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto sh=sections.row(i);
        const auto type=field<U32>(sh,4);
        if (type==8) continue;
        const auto rva=allocated(layout,sh);
        if (!rva) continue;
        const auto size=static_cast<U32>(field<U64>(sh,32));
        // SHT_RELA, SHT_INIT_ARRAY, SHT_FINI_ARRAY and SHT_PREINIT_ARRAY.
        if ((type==4 && field<U64>(sh,56)==24) || (type>=14 && type<=16))
            table.elf_loader_sections.push_back({type,*rva,size});
        const auto name=string_at(names,field<U32>(sh,0));
        if (name==".gopclntab" || name==".data.rel.ro.gopclntab") table.has_go_section=true;
        if (!name.empty()) table.sections.push_back({name,*rva,size});
    }
}

// Bound scanning by file-backed input and symbol work by actual import
// records. A long sequence of RELATIVE entries consumes no symbol slots.
struct SlotBudget {
    std::size_t bytes;
    U32 imports=MaxSymbols;
    void stop(NativeSymbols &table) {
        bytes=0;
        table.discard_slots();
    }
};

// Record the loader's slot and symbol separately from local function names.
// A PLT trampoline can bind to another image even when this one defines a
// function of the same name, so never manufacture a direct call to its body.
void read_slots(const Image &image,NativeSymbols &table,Bytes rows,Bytes symbols,Bytes strings,SlotBudget &budget) {
    if (strings.empty() || symbols.size()%24 || rows.size()%24) return;
    if (rows.size()>budget.bytes) return budget.stop(table);
    budget.bytes-=rows.size();
    for (std::size_t pos=0;pos<rows.size();pos+=24) {
        const auto row=rows.subspan(pos,24);
        const auto type=field<U32>(row,8),index=field<U32>(row,12);
        if ((type!=6 && type!=7) || field<U64>(row,16) || !index || index>=symbols.size()/24) continue;
        if (!budget.imports) return budget.stop(table);
        --budget.imports;
        const auto slot=image.from_va(field<U64>(row,0));
        if (!slot || (*slot&7) || image.at(*slot).size()<8 || !image.at(*slot,true).empty()) continue;
        const auto symbol=symbols.subspan(std::size_t(index)*24,24);
        const auto kind=symbol[4]&15;
        if (kind!=0 && kind!=2 && kind!=10) continue;
        table.add_slot(*slot,string_at(strings,field<U32>(symbol,0)));
    }
}

void relocation_slots(const Image &image,NativeSymbols &table,const Sections &sections) {
    SlotBudget budget{image.bytes.size()};
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto sh=sections.row(i);
        if (field<U32>(sh,4)!=4 || field<U64>(sh,56)!=24 || !allocated(image.pe,sh)) continue; // SHT_RELA
        const auto symbols=sections.row(field<U32>(sh,40));
        if (symbols.empty() || field<U32>(symbols,4)!=11 || field<U64>(symbols,56)!=24 ||
            !allocated(image.pe,symbols)) continue;
        const auto strings=sections.strings(field<U32>(symbols,40));
        const auto names=slice(image.bytes,field<U64>(symbols,24),field<U64>(symbols,32));
        const auto rows=slice(image.bytes,field<U64>(sh,24),field<U64>(sh,32));
        read_slots(image,table,rows,names,strings,budget);
    }
}

bool plt_section(std::string_view name) {
    return name==".plt" || name.starts_with(".plt.") || name==".iplt";
}

// Some linkers keep .eh_frame without a search index. Accept only one
// uncompressed, read-only section, and a precise executable section owner.
// Never use this fallback to bypass contradictory index evidence.
void unindexed_frames(const Image &image,NativeSymbols &table,const Sections &sections) {
    if (sections.rows.empty() || std::none_of(table.sections.begin(),table.sections.end(),
        [](const auto &s) { return s.name==".eh_frame"; })) return;
    const auto index=field<U16>(image.bytes,62);
    const auto names=sections.strings(index==0xffff ? field<U32>(sections.row(0),40) : index);
    Bytes records;
    U32 frame=0;
    std::vector<std::pair<U32,U32>> code;
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto sh=sections.row(i);
        const auto name=string_at(names,field<U32>(sh,0));
        if (name==".eh_frame_hdr") return;
        const auto type=field<U32>(sh,4);
        const auto flags=field<U64>(sh,8);
        if (name==".eh_frame") {
            const auto rva=allocated(image.pe,sh);
            if (!records.empty() || !rva || (*rva&3) || flags!=2 || field<U64>(sh,56) ||
                (type!=1 && type!=0x70000001)) return; // PROGBITS or X86_64_UNWIND
            frame=*rva;
            records=slice(image.bytes,field<U64>(sh,24),field<U64>(sh,32));
        } else if (!name.empty() && !plt_section(name) && type==1 && (flags&0x807)==6) {
            const auto rva=allocated(image.pe,sh);
            if (rva) code.emplace_back(*rva,*rva+static_cast<U32>(field<U64>(sh,32)));
        }
    }
    if (records.empty() || (records.size()&3) || code.empty()) return;
    if (records.size()>(64u<<20)) { table.mark_limited(); return; }
    std::sort(code.begin(),code.end());
    for (std::size_t i=0;i<code.size();++i) {
        if (i && code[i].first<code[i-1].second) return;
        if (code[i].second>frame && code[i].first<frame+records.size()) return;
    }

    // Validate the complete DWARF32 record chain before adding any
    // ranges. A CIE pointer must name the physical start of a prior CIE.
    std::vector<U32> cies;
    U32 count=0;
    for (U32 pos=0;pos<records.size();) {
        const auto length=field<U32>(records,pos);
        if (!length) {
            const auto padding=records.subspan(pos);
            if (padding.size()>8 || std::any_of(padding.begin(),padding.end(),[](auto b) { return b!=0; })) return;
            records=records.first(pos);
            break;
        }
        if ((length&3) || length>records.size()-pos-4) return;
        if (++count>MaxSymbols) { table.mark_limited(); return; }
        const auto back=field<U32>(records,pos+4);
        if (!back) {
            if (cies.size()>=4096) { table.mark_limited(); return; }
            cies.push_back(pos);
        } else if (back>pos+4 || !std::binary_search(cies.begin(),cies.end(),pos+4-back)) return;
        pos+=4+length;
    }
    table.unindexed_base=frame;
    table.unindexed_records=records;
    table.unindexed_fdes.reserve(count-cies.size());
    for (U32 pos=0;pos<records.size();pos+=4+field<U32>(records,pos)) {
        if (!field<U32>(records,pos+4)) continue;
        ElfEhFrame language;
        const auto range=frame_range(image,records,frame,pos,&language);
        if (!range) continue;
        const auto next=std::upper_bound(code.begin(),code.end(),std::pair{range->first,UINT32_MAX});
        if (next!=code.begin() && range->second<=std::prev(next)->second) {
            table.add_function(range->first,range->second-range->first,{});
            if (language.lsda) table.protected_frames.push_back(language);
            table.unindexed_fdes.emplace_back(range->first,pos);
            table.has_elf_unwind=true;
        }
    }
    std::sort(table.unindexed_fdes.begin(),table.unindexed_fdes.end());
}

} // namespace

struct ElfFrames {
    Bytes header,records;
    U32 base=0,frame=0,count=0;
    U32 resolver=0,through=0;
    std::vector<std::pair<U32,U32>> stubs;
    std::int64_t start(U32 i) const {
        return std::int64_t(base)+field<std::int32_t>(header,12+8*i);
    }
    std::optional<U32> offset(U32 i) const {
        const auto at=std::int64_t(base)+field<std::int32_t>(header,16+8*i)-frame;
        if (at<0 || U64(at)>=records.size()) return {};
        return static_cast<U32>(at);
    }
    U32 after(U32 rva) const {
        U32 lo=0,hi=count;
        while (lo<hi) {
            const auto mid=lo+(hi-lo)/2;
            if (start(mid)<=rva) lo=mid+1;
            else hi=mid;
        }
        return lo;
    }
    std::optional<std::pair<U32,U32>> read(const Image &image,U32 i,ElfEhFrame *language=nullptr) const {
        const auto pc=start(i);
        const auto off=offset(i);
        if (pc<0 || pc>=image.pe.image_size || !off) return {};
        const auto rva=static_cast<U32>(pc);
        const auto next=std::upper_bound(stubs.begin(),stubs.end(),std::pair{rva,UINT32_MAX});
        if (next!=stubs.begin() && rva<std::prev(next)->second) return {};
        const auto range=frame_range(image,records,frame,*off,language);
        if (!range || range->first!=rva || (through && rva==resolver && range->second>=through)) return {};
        return range;
    }
};

namespace {
// Distinguish an absent index (empty header) from a malformed one.
std::optional<ElfFrames> frame_index(const Image &image,NativeSymbols *table) {
    const auto file=image.bytes;
    const auto ph=slice(file,field<U64>(file,32),U64(field<U16>(file,56))*56);
    Bytes header;
    U32 base=0;
    for (std::size_t pos=0;pos<ph.size();pos+=56) {
        const auto row=ph.subspan(pos,56);
        if (field<U32>(row,0)!=0x6474e550) continue;
        if (!header.empty()) return {};
        header=slice(file,field<U64>(row,8),field<U64>(row,32));
        const auto rva=image.from_va(field<U64>(row,16));
        if (header.size()<12 || !rva) return {};
        base=*rva;
        const auto mapped=image.at(base);
        if (mapped.data()!=header.data() || mapped.size()<header.size()) return {};
    }
    // version 1, PC-relative signed 32-bit EH pointer, unsigned count,
    // then pairs of signed 32-bit offsets from the header's address.
    if (header.empty()) return ElfFrames{};
    if (field<U32>(header,0)!=0x3b031b01) return {};
    const auto count=field<U32>(header,8);
    if (count>(header.size()-12)/8) return {};
    if (count>MaxSymbols) {
        if (table) table->mark_limited();
        else if (!image.symbols->load(image).large_frames) return {};
        // Bound the one-time ordering check to 64 MiB of index entries.
        if (count>8*MaxSymbols) return {};
    }
    const auto frame=std::int64_t(base)+4+field<std::int32_t>(header,4);
    if (frame<0 || frame>=image.pe.image_size) return {};
    const auto rva=static_cast<U32>(frame);
    return ElfFrames{header,image.at(rva),base,rva,count,0,0,{}};
}

struct PltResolver { U32 start=0, through=0; };

void frame_ranges(const Image &image,NativeSymbols &table,const Sections &sections,PltResolver resolver={}) {
    auto index=frame_index(image,&table);
    if (!index) return;
    if (index->header.empty()) return unindexed_frames(image,table,sections);
    table.elf_frame_header=index->base;
    // GNU linkers can emit one FDE for an entire bank of independently
    // callable PLT stubs. Its first stub does not own the others.
    index->resolver=resolver.start;
    index->through=resolver.through;
    auto &stubs=index->stubs;
    for (const auto &s:table.sections)
        if (plt_section(s.name))
            stubs.emplace_back(s.rva,s.rva+s.size);
    std::sort(stubs.begin(),stubs.end());
    if (index->count>MaxSymbols) {
        // A remote duplicate or reversal would make a binary lookup
        // ambiguous. Check all keys, but decode only the requested FDE.
        std::int64_t previous=-1;
        for (U32 i=0;i<index->count;++i) {
            const auto pc=index->start(i);
            if (pc<=previous || pc>=image.pe.image_size) return;
            previous=pc;
        }
        table.large_frames=std::make_shared<ElfFrames>(std::move(*index));
        table.has_elf_unwind=true;
        return;
    }
    for (U32 i=0;i<index->count;++i) {
        ElfEhFrame language;
        if (auto range=index->read(image,i,&language)) {
            table.has_elf_unwind=true;
            table.add_function(range->first,range->second-range->first,{});
            if (language.lsda) table.protected_frames.push_back(language);
        }
    }
}

void definitions(const Image &image,NativeSymbols &table,Bytes symbols,Bytes names,const Sections *sections,bool dynamic) {
    for (std::size_t pos=24;pos<symbols.size();pos+=24) {
        const auto row=symbols.subspan(pos,24);
        const auto type=row[4]&15;
        const auto index=field<U16>(row,6);
        if (!index || index>=0xff00 || (type!=0 && type!=1 && type!=2 && type!=10)) continue;
        const auto rva=image.from_va(field<U64>(row,8));
        if (!rva) continue;
        const bool function=type==2 || type==10; // STT_FUNC or a GNU IFUNC resolver
        U64 remaining=0;
        if (sections) {
            const auto section=sections->row(index);
            const auto owner=allocated(image.pe,section);
            if (!owner || *rva<*owner || (function && !(field<U64>(section,8)&4))) continue;
            const auto delta=*rva-*owner;
            const auto extent=field<U64>(section,32);
            if (delta>=extent) continue;
            remaining=extent-delta;
        } else remaining=image.at(*rva).size();
        if (!remaining) continue;
        const auto name=string_at(names,field<U32>(row,0));
        if (function) {
            if (image.at(*rva,true).empty()) continue;
            const auto size=field<U64>(row,16);
            table.add_function(*rva,size<=remaining ? static_cast<U32>(size) : 0,name);
            if (type==10) table.elf_ifuncs.push_back(*rva);
        } else table.add_name(*rva,name);
        const unsigned binding=row[4]>>4,visibility=row[5]&3;
        if (dynamic && !name.empty() && (binding==1 || binding==2 || binding==10) &&
            (visibility==0 || visibility==3)) table.exported.emplace_back(name,*rva);
    }
}

// DT_HASH gives the exact chain count. GNU hash instead groups symbols by
// bucket, so the final bucket's terminating chain bit determines the end.
U32 dynamic_count(Bytes hash,bool gnu,NativeSymbols *table) {
    if (hash.size()<(gnu ? 16u : 8u)) return 0;
    const auto buckets=field<U32>(hash,0),first=field<U32>(hash,4);
    if (!buckets) return 0;
    if (buckets>MaxSymbols || first>MaxSymbols) { if (table) table->mark_limited(); return 0; }
    if (!gnu) return U64(2+buckets+first)*4<=hash.size() ? first : 0;
    const auto bloom=field<U32>(hash,8);
    if (!std::has_single_bit(bloom)) return 0;
    const auto list=slice(hash,16+U64(bloom)*8,4*buckets);
    if (list.empty()) return 0;
    U32 last=0;
    for (U32 i=0;i<buckets;++i) {
        const auto symbol=field<U32>(list,4*i);
        if (symbol && symbol<first) return 0;
        last=std::max(last,symbol);
    }
    if (!last) return first;
    const auto chains=hash.subspan(static_cast<std::size_t>(16+U64(bloom)*8+4*buckets));
    for (U32 i=last;i<MaxSymbols;++i) {
        if (i-first>=chains.size()/4) return 0;
        if (field<U32>(chains,4*(i-first))&1) return i+1;
    }
    if (table) table->mark_limited();
    return 0;
}

// A symbol spelling is not a contract. Require version-need records and
// an explicit dependency on the corresponding provider.
struct RuntimeVersions {
    enum Provider { Unknown, Libc, Libm, Libgcc, Libstdcpp, ProviderCount };
    enum Version : std::uint8_t { Absent, Other, Glibc, Math, Gcc30, Cxx13, Std, Defined };
    enum Binding { None, Exit, Unwind, BeginCatch, ReturnsTwice, LibcCall, LocalExit, LocalUnwind };
    std::array<Version,512> version{};
    std::array<U32,512> labels{};
    Bytes indices,packed;

    static Provider provider(std::string_view name) {
        if (name=="libc.so.6") return Libc;
        if (name=="libm.so.6") return Libm;
        if (name=="libgcc_s.so.1") return Libgcc;
        if (name=="libstdc++.so.6") return Libstdcpp;
        return Unknown;
    }

    struct Fixed {
        std::string_view name,version;
        Provider library;
        std::string_view inputs;
    };

    static const Fixed *fixed(Provider library,std::string_view name,std::string_view version) {
        static constexpr Fixed table[]={
#include "native_sysv_libc.inc"
        };
        // Some math routines have public versions in both libraries.
        auto it=std::ranges::lower_bound(table,name,{},&Fixed::name);
        for (;it!=std::end(table) && it->name==name;++it) {
            if (it->library!=library) continue;
            if (it->version==version) return it;
            // Historical x86-64 memcpy predates the default GLIBC_2.14
            // version. Its parameter locations did not change.
            if (library==Libc && version=="2.2.5" && name=="memcpy") return it;
        }
        return nullptr;
    }

    static U32 name_hash(std::string_view name) {
        U32 hash=0;
        for (unsigned char ch:name) {
            hash=(hash<<4)+ch;
            hash=(hash^((hash&0xf0000000u)>>24))&0x0fffffffu;
        }
        return hash;
    }

    // A runtime may reference one of its own global definitions via
    // a PLT entry. Verdef is a different namespace from Verneed. Reject
    // a duplicate version ID, a missing base or a conflicting SONAME.
    // These entries are only candidates for a body proof.
    void definitions(const Image &image,Bytes tags,Bytes strings) {
        U64 address=0,count=0,soname=0;
        for (;tags.size()>=16;tags=tags.subspan(16)) {
            const auto key=field<U64>(tags,0),value=field<U64>(tags,8);
            if (!key) break;
            auto *p=key==14 ? &soname : key==0x6ffffffc ? &address : key==0x6ffffffd ? &count : nullptr;
            if (!p) continue;
            if (!value || *p) return;
            *p=value;
        }
        if (!count || count>=version.size() || !address || !soname || soname>UINT32_MAX) return;
        const auto file=string_at(strings,U32(soname));
        const auto owner=provider(file);
        if (owner!=Libstdcpp && owner!=Libgcc) return;
        auto start=image.from_va(address);
        if (!start) return;
        auto list=image.at(*start);
        std::array<U32,512> names{};
        for (U32 i=0;i<count;++i) {
            if (list.size()<20 || field<U16>(list,0)!=1) return;
            const auto flags=field<U16>(list,2),id=field<U16>(list,4),n=field<U16>(list,6);
            const auto aux=field<U32>(list,12),next=field<U32>(list,16);
            if (!id || id>=names.size() || names[id] || version[id]!=Absent ||
                !n || n>128 || aux<20 || (aux&3) || (next&3) ||
                (i+1<count ? next<28 || next>list.size() : next!=0)) return;
            auto row=next ? list.first(next) : list;
            U64 off=aux;
            for (unsigned j=0;j<n;++j) {
                if (off+8>row.size()) return;
                const auto p=field<U32>(row,off),step=field<U32>(row,off+4);
                const auto name=string_at(strings,p);
                if (name.empty() || !p || (step&3) || (j+1<n ? step<8 : step!=0)) return;
                if (!j) {
                    if (name_hash(name)!=field<U32>(row,8)) return;
                    if ((id==1 && (flags!=1 || name!=file)) || (id!=1 && (flags&~2))) return;
                    names[id]=flags ? UINT32_MAX : p;
                }
                off+=step;
            }
            list=list.subspan(next);
        }
        if (!names[1]) return;
        for (unsigned id=2;id<names.size();++id) if (names[id] && names[id]!=UINT32_MAX) {
            const auto name=string_at(strings,names[id]);
            if ((owner==Libgcc && name=="GCC_3.0") ||
                (owner==Libstdcpp && (name=="CXXABI_1.3" || name.starts_with("GLIBCXX_3.4")))) {
                version[id]=Defined;
                labels[id]=names[id];
            }
        }
    }

    bool read(const Image &image,Bytes tags,Bytes strings,U32 symbols) {
        const auto all_tags=tags;
        U64 versions=0,needs=0,files=0;
        std::array<std::optional<U64>,3> relr{}; // DT_RELRSZ, DT_RELR, DT_RELRENT
        std::array<unsigned,ProviderCount> dependencies{};
        for (;!tags.empty();tags=tags.subspan(16)) {
            const auto key=field<U64>(tags,0),value=field<U64>(tags,8);
            if (!key) break;
            // Other relocation tables could alias an otherwise unique GOT slot.
            if (key>=17 && key<=19) return false; // REL
            if (key>=35 && key<=37) {
                auto &entry=relr[key-35];
                if (entry) return false;
                entry=value;
            }
            if (key==1 && value<=UINT32_MAX)
                ++dependencies[provider(string_at(strings,static_cast<U32>(value)))];
            U64 *slot=key==0x6ffffff0 ? &versions : key==0x6ffffffe ? &needs : key==0x6fffffff ? &files : nullptr;
            if (slot) {
                if (*slot || !value) return false;
                *slot=value;
            }
        }
        if (!files || files>128 || !versions || !needs) return false;
        if (relr[0] || relr[1] || relr[2]) {
            if (!relr[0] || !relr[1] || relr[2]!=8 || *relr[0]%8) return false;
            const auto start=image.from_va(*relr[1]);
            if (!start) return false;
            packed=slice(image.at(*start),0,*relr[0]);
            if (packed.size()!=*relr[0]) return false;
        }
        if (dependencies[Libc]!=1 && dependencies[Libm]!=1 &&
            dependencies[Libgcc]!=1 && dependencies[Libstdcpp]!=1) return false;
        const auto ids=image.from_va(versions),base=image.from_va(needs);
        if (!ids || !base) return false;
        indices=slice(image.at(*ids),0,2*symbols);
        if (indices.empty()) return false;
        // GNU ld interleaves each Verneed with its Vernaux records. LLD
        // can put all headers first. Both lists use record-relative links.
        const auto records=image.at(*base);
        std::array<U32,128+512> offsets;
        unsigned used=0;
        const auto record=[&](U64 pos) -> Bytes {
            if ((pos&3) || pos+16>records.size() || used==offsets.size()) return {};
            offsets[used++]=static_cast<U32>(pos);
            return records.subspan(static_cast<std::size_t>(pos),16);
        };
        std::array<bool,ProviderCount> listed{};
        bool supported=false;
        U64 pos=0;
        for (U32 i=0;i<files;++i) {
            const auto need=record(pos);
            if (need.empty() || field<U16>(need,0)!=1) return false;
            const auto count=field<U16>(need,2);
            const auto aux=field<U32>(need,8),next=field<U32>(need,12);
            if (!count || count>version.size()-2 || aux<16 || (i+1<files ? next<16 : next!=0)) return false;
            const auto library=provider(string_at(strings,field<U32>(need,4)));
            if (library!=Unknown && listed[library]) return false;
            listed[library]=true;
            auto at=pos+aux;
            for (unsigned j=0;j<count;++j) {
                const auto row=record(at);
                if (row.empty()) return false;
                const auto id=field<U16>(row,6);
                const auto step=field<U32>(row,12);
                if (id<2 || id>=version.size() || version[id]!=Absent ||
                    (j+1<count ? step<16 : step!=0)) return false;
                at+=step;
                version[id]=Other;
                if (library==Unknown || dependencies[library]!=1 || field<U16>(row,4)) continue;
                const auto name=string_at(strings,field<U32>(row,8));
                if (field<U32>(row,0)!=name_hash(name)) continue;
                if ((library==Libc || library==Libm) && name.starts_with("GLIBC_")) {
                    version[id]=library==Libc ? Glibc : Math;
                    labels[id]=field<U32>(row,8);
                } else if (library==Libgcc && name=="GCC_3.0") version[id]=Gcc30;
                else if (library==Libstdcpp && name=="CXXABI_1.3") version[id]=Cxx13;
                else if (library==Libstdcpp && name.starts_with("GLIBCXX_3.4")) {
                    version[id]=Std;
                    labels[id]=field<U32>(row,8);
                }
                supported|=version[id]!=Other;
            }
            pos+=next;
        }
        std::sort(offsets.begin(),offsets.begin()+used);
        for (unsigned i=1;i<used;++i) if (offsets[i]-offsets[i-1]<16) return false;
        definitions(image,all_tags,strings);
        return supported || std::ranges::find(version,Defined)!=version.end();
    }

    // Bind the imported slot, never just a symbol spelling. Call signature
    // consumers share the provider, version and relocation proof used
    // to separate process termination from unwinding.
    Binding binding(Bytes strings,Bytes symbols,U32 index,const Fixed *&contract) const {
        if (!index || index>=symbols.size()/24) return None;
        const auto sym=symbols.subspan(24*index,24);
        // Only public strong functions. Local definitions need a separate
        // version record and an exact body. Ordinary imports have neither.
        if (sym[4]!=0x12 || sym[5]) return None;
        const auto id=field<U16>(indices,2*index);
        if (id>=version.size() || version[id]<=Other) return None;
        const auto name=string_at(strings,field<U32>(sym,0));
        const auto section=field<U16>(sym,6);
        if (version[id]==Defined) {
            if (!section || section>=0xff00 || !field<U64>(sym,8) || !field<U64>(sym,16)) return None;
            const auto abi=string_at(strings,labels[id]);
            if (abi=="GCC_3.0") return name=="_Unwind_Resume" ? LocalUnwind : None;
            if (abi=="CXXABI_1.3")
                return name=="__cxa_throw" || name=="__cxa_rethrow" ? LocalUnwind : None;
            if (name=="_ZSt9terminatev") return abi=="GLIBCXX_3.4" ? LocalExit : None;
            return libstdcpp_throw_abi(name)==abi ? LocalUnwind : None;
        }
        if (section || field<U64>(sym,8) || field<U64>(sym,16)) return None;
        switch (version[id]) {
        case Gcc30: return name=="_Unwind_Resume" ? Unwind : None;
        case Cxx13:
            if (name=="__cxa_begin_catch") return BeginCatch;
            return name=="__cxa_throw" || name=="__cxa_rethrow" ? Unwind : None;
        case Std: {
            const auto abi=string_at(strings,labels[id]);
            if (name=="_ZSt9terminatev") return abi=="GLIBCXX_3.4" ? Exit : None;
            return !abi.empty() && libstdcpp_throw_abi(name)==abi ? Unwind : None;
        }
        case Glibc:
        case Math: {
            const auto ver=string_at(strings,labels[id]).substr(6);
            if (version[id]==Glibc) {
                if (ver=="2.2.5") {
                    if (name=="longjmp" || name=="_longjmp" || name=="siglongjmp") return Unwind;
                    if (name=="_setjmp" || name=="setjmp" || name=="__sigsetjmp") return ReturnsTwice;
                    if (name=="abort" || name=="exit" || name=="_exit" ||
                        name=="__assert_fail" || name=="__assert_perror_fail") return Exit;
                } else if (ver=="2.4" && name=="__stack_chk_fail") return Exit;
                else if (ver=="2.11" && name=="__longjmp_chk") return Unwind;
                else if (ver=="2.24" && name=="quick_exit") return Exit;
            }
            contract=fixed(version[id]==Glibc ? Libc : Libm,name,ver);
            return contract ? LibcCall : None;
        }
        default: return None;
        }
    }
};

// GNU -z mark-plt stores the original branch PC, not a symbol addend.
// Accept only the fixed-width non-IBT bank used by this form. Prove the
// marked branch and its physical RIP-relative GOT word independently.
struct MarkedPlt {
    U32 start=0;
    Bytes code;

    static MarkedPlt read(const Image &image,Bytes tags) {
        std::array<U64,3> values{};
        std::array<bool,3> present{};
        bool now=false;
        for (;!tags.empty();tags=tags.subspan(16)) {
            const auto tag=field<U64>(tags,0),value=field<U64>(tags,8);
            if (!tag) break;
            if (tag==24 || (tag==30 && (value&8)) || (tag==0x6ffffffb && (value&1))) now=true;
            const unsigned i=tag==0x70000000 ? 0 : tag==0x70000001 ? 1 : tag==0x70000003 ? 2 : 3;
            if (i==3) continue;
            if (present[i]) return {};
            present[i]=true;
            values[i]=value;
        }
        if (!now || !values[0] || values[1]<32 || values[1]>(1u<<20) ||
            values[1]%16 || values[2]!=16) return {};
        const auto start=image.from_va(values[0]);
        if (!start || (*start&15)) return {};
        const auto size=static_cast<U32>(values[1]);
        const auto *section=image.readonly_section(*start,size,true);
        if (!section || !(section->characteristics&0x20000000u) ||
            !image.contiguous_code(*start,size)) return {};
        const auto code=image.at(*start,true);
        return code.size()>=size ? MarkedPlt{*start,code.first(size)} : MarkedPlt{};
    }

    bool matches(const Image &image,U64 addend,U32 slot) const {
        if (code.empty()) return false;
        const auto branch=image.from_va(addend);
        if (!branch || *branch<start) return false;
        const auto offset=*branch-start;
        if (offset<16 || (offset&15) || offset>=code.size()) return false;
        const auto stub=code.subspan(offset,16);
        return stub[0]==0xff && stub[1]==0x25 &&
            std::int64_t(*branch)+6+field<std::int32_t>(stub,2)==slot;
    }
};

void terminal_slots(const Image &image,Bytes tags,Bytes strings,Bytes symbols,Bytes data,Bytes jumps,
                    NoReturnImports &out) {
    if (data.size()%24 || jumps.size()%24) return;
    RuntimeVersions versions;
    if (!versions.read(image,tags,strings,static_cast<U32>(symbols.size()/24))) return;
    struct Candidate {
        U32 first;
        RuntimeVersions::Binding kind;
        U32 symbol;
        const RuntimeVersions::Fixed *contract;
    };
    std::vector<Candidate> candidates;
    std::optional<MarkedPlt> marked;
    U32 imports=MaxSymbols;
    for (bool plt:{false,true}) for (auto rows=plt ? jumps : data;!rows.empty();rows=rows.subspan(24)) {
        const auto type=field<U32>(rows,8),index=field<U32>(rows,12);
        const auto addend=field<U64>(rows,16);
        if (type!=(plt ? 7u : 6u) || (!plt && addend)) continue;
        if (!addend) {
            if (!imports) return;
            --imports;
        }
        const RuntimeVersions::Fixed *contract=nullptr;
        const auto binding=versions.binding(strings,symbols,index,contract);
        if (binding==RuntimeVersions::None) continue;
        const auto slot=image.from_va(field<U64>(rows,0));
        if (!slot || (*slot&7) || image.at(*slot).size()<8) continue;
        const auto it=std::upper_bound(image.pe.sections.begin(),image.pe.sections.end(),*slot,
                                      [](U32 addr,const auto &s){return addr<s.rva;});
        if (it==image.pe.sections.begin() || (std::prev(it)->characteristics&0xe0000000u)!=0xc0000000u) continue;
        if (addend) {
            // Do not widen symbol/exception discovery or general addends.
            if (binding!=RuntimeVersions::Exit) continue;
            if (!marked) marked=MarkedPlt::read(image,tags);
            if (!marked->matches(image,addend,*slot)) continue;
            if (!imports) return;
            --imports;
        }
        candidates.push_back({*slot,binding,index,contract});
    }
    // A second relocation may change what the same slot denotes.
    if (candidates.empty()) return;
    std::ranges::sort(candidates,{},&Candidate::first);
    // The prefix can contain millions of unrelated relative relocations.
    // Reject partial writes, and count exact matches across all tables.
    const auto first=image.pe.image_base+candidates.front().first;
    const auto last=image.pe.image_base+candidates.back().first+7;
    std::vector<U32> hits(candidates.size());
    const auto visit=[&](U64 va,U64 width) {
        if (va>last || (va<first && first-va>=width)) return true;
        const auto start=va>image.pe.image_base+7 ? U32(va-image.pe.image_base-7) : 0u;
        const auto it=std::lower_bound(candidates.begin(),candidates.end(),start,
                                       [](const Candidate &c,U32 value) { return c.first<value; });
        if (it==candidates.end()) return true;
        const auto target=image.pe.image_base+it->first;
        if (target>=va && target-va>=width) return true;
        if (target!=va || width!=8) return false;
        ++hits[it-candidates.begin()];
        return true;
    };
    for (auto rows:{data,jumps}) for (;!rows.empty();rows=rows.subspan(24)) {
        const auto type=field<U32>(rows,8);
        U64 width=8;
        if (type==36) width=16; // R_X86_64_TLSDESC
        if (type==5) { // R_X86_64_COPY can span multiple GOT words.
            const auto index=field<U32>(rows,12);
            if (!index || index>=symbols.size()/24) return;
            width=std::max<U64>(width,field<U64>(symbols,std::size_t(index)*24+16));
        }
        if (!visit(field<U64>(rows,0),width)) return;
    }
    if (!packed_slots(image,versions.packed,candidates.front().first,candidates.back().first,visit)) return;
    unsigned catches=0;
    for (unsigned i=0;i<candidates.size();++i) {
        const auto [slot,kind,index,contract]=candidates[i];
        if (kind==RuntimeVersions::BeginCatch) ++catches;
        if (hits[i]!=1) continue;
        if (kind==RuntimeVersions::BeginCatch) out.begin_catch=slot;
        else if (kind==RuntimeVersions::Unwind) out.unwinds.push_back(slot);
        else if (kind==RuntimeVersions::ReturnsTwice) out.setjmps.push_back(slot);
        else if (kind==RuntimeVersions::LibcCall)
            out.libc.push_back({slot,contract->name,contract->inputs});
        else if (kind==RuntimeVersions::LocalExit || kind==RuntimeVersions::LocalUnwind) {
            const auto sym=symbols.subspan(std::size_t(index)*24,24);
            const auto pc=image.from_va(field<U64>(sym,8));
            const auto len=field<U64>(sym,16);
            if (!pc || !len || len>4096 || *pc>=image.pe.image_size || len>image.pe.image_size-*pc ||
                !image.readonly_section(*pc,U32(len),true)) continue;
            out.definitions.push_back({slot,*pc,*pc+U32(len),kind==RuntimeVersions::LocalUnwind});
        }
        else out.exits.push_back(slot);
    }
    if (catches!=1) out.begin_catch.reset();
}

// Without section names the initial lazy GOT slot can still prove that
// a single FDE covers distinct PLT entries. Check its first JUMP_SLOT,
// the relocation index pushed by its stub, its direct jump to PLT0 and
// both PLT0 references to the reserved GOT words. Do not infer a stride.
PltResolver lazy_resolver(const Image &image,U64 got_va,Bytes jumps,Bytes symbols) {
    if (!got_va || jumps.empty() || jumps.size()%24 || field<U32>(jumps,8)!=7 || field<U64>(jumps,16)) return {};
    const auto sym=field<U32>(jumps,12);
    const auto got=image.from_va(got_va),slot=image.from_va(field<U64>(jumps,0));
    if (!sym || sym>=symbols.size()/24 || !got || (*got&7) || !slot || !image.at(*got,true).empty()) return {};
    const auto words=image.at(*got);
    if (words.size()<32 || *slot!=*got+24) return {};
    const auto first=image.from_va(field<U64>(words,24));
    if (!first) return {};
    const auto code=image.at(*first,true);
    const bool ibt=code.size()>=15 && !std::memcmp(code.data(),"\xf3\x0f\x1e\xfa\x68",5);
    const auto length=ibt ? 15u : 10u;
    if (code.size()<length || field<U32>(code,ibt ? 5 : 1) || code[length-5]!=0xe9) return {};
    if (ibt) {
        if (code[9]!=0xf2) return {};
    } else {
        if (code[0]!=0x68 || *first<6) return {};
        const auto jump=image.at(*first-6,true);
        if (jump.size()<6 || jump[0]!=0xff || jump[1]!=0x25 ||
            std::int64_t(*first)+field<std::int32_t>(jump,2)!=*slot) return {};
    }
    const auto start=std::int64_t(*first)+length+field<std::int32_t>(code,length-4);
    const auto jmp=ibt ? 7u : 6u;
    if (start<0 || start+jmp+6>std::int64_t(*first)-(ibt ? 0 : 6)) return {};
    const auto bytes=image.at(static_cast<U32>(start),true);
    if (bytes.size()<jmp+6 || bytes[0]!=0xff || bytes[1]!=0x35 || (ibt && bytes[6]!=0xf2) ||
        bytes[jmp]!=0xff || bytes[jmp+1]!=0x25 || start+6+field<std::int32_t>(bytes,2)!=*got+8 ||
        start+jmp+6+field<std::int32_t>(bytes,jmp+2)!=*got+16) return {};
    return {static_cast<U32>(start),*first+length};
}

// With section headers removed, require a terminated, mapped PT_DYNAMIC
// and a hash-backed symbol count. Never guess the table end from a gap.
void dynamic_symbols(const Image &image,NativeSymbols &table,NoReturnImports *exits=nullptr,
                     PltResolver *resolver=nullptr) {
    const auto file=image.bytes;
    const auto ph=slice(file,field<U64>(file,32),U64(field<U16>(file,56))*56);
    const auto mapped=[&](U64 va) {
        const auto rva=image.from_va(va);
        return rva ? image.at(*rva) : Bytes{};
    };
    Bytes tags;
    for (std::size_t pos=0;pos<ph.size();pos+=56) {
        const auto row=ph.subspan(pos,56);
        if (field<U32>(row,0)!=2) continue;
        if (!tags.empty()) return;
        tags=slice(file,field<U64>(row,8),field<U64>(row,32));
        const auto segment=mapped(field<U64>(row,16));
        if (tags.empty() || tags.size()%16 || tags.data()!=segment.data() || tags.size()>segment.size()) return;
    }
    if (tags.size()/16>4096) { if (!exits) table.mark_limited(); return; }
    const auto all_tags=tags;
    enum Tag { PltSize=2, PltGot=3, Hash=4, Str=5, Sym=6, Rela=7, RelaSize=8, RelaEntry=9, StrSize=10, SymEntry=11,
               PltType=20, JumpRel=23 };
    std::array<U64,24> values{};
    U64 gnu_hash=0;
    for (;!tags.empty();tags=tags.subspan(16)) {
        const auto tag=field<U64>(tags,0),value=field<U64>(tags,8);
        if (!tag) break;
        if (tag==0x6ffffef5) {
            if (gnu_hash) return;
            gnu_hash=value;
        } else if (tag>=PltSize && tag<=JumpRel) {
            if (values[tag]) return;
            values[tag]=value;
        }
    }
    if (tags.empty() || !values[Sym] || values[SymEntry]!=24 || !values[Str] || (!values[Hash] && !gnu_hash)) return;
    const auto source=values[Hash] ? values[Hash] : gnu_hash;
    auto hash=mapped(source);
    if (values[Sym]>source && values[Sym]-source<hash.size())
        hash=hash.first(static_cast<std::size_t>(values[Sym]-source));
    const auto count=dynamic_count(hash,!values[Hash],exits ? nullptr : &table);
    const auto names=slice(mapped(values[Str]),0,values[StrSize]);
    const auto symbols=slice(mapped(values[Sym]),0,24*count);
    if (names.empty() || symbols.empty() || names.front()!=0) return;
    if (exits) {
        if ((values[RelaSize] && (!values[Rela] || values[RelaEntry]!=24)) ||
            (values[PltSize] && (!values[JumpRel] || values[PltType]!=Rela))) return;
        const auto data=slice(mapped(values[Rela]),0,values[RelaSize]);
        const auto jumps=slice(mapped(values[JumpRel]),0,values[PltSize]);
        if (data.size()!=values[RelaSize] || jumps.size()!=values[PltSize]) return;
        terminal_slots(image,all_tags,names,symbols,data,jumps,*exits);
        return;
    }
    if (resolver) {
        definitions(image,table,symbols,names,nullptr,true);
        if (values[JumpRel] && values[PltType]==Rela)
            *resolver=lazy_resolver(image,values[PltGot],slice(mapped(values[JumpRel]),0,values[PltSize]),symbols);
        return;
    }
    SlotBudget budget{image.bytes.size()};
    if (values[Rela] && values[RelaEntry]==24)
        read_slots(image,table,slice(mapped(values[Rela]),0,values[RelaSize]),symbols,names,budget);
    if (values[JumpRel] && values[PltType]==Rela) {
        const auto jumps=slice(mapped(values[JumpRel]),0,values[PltSize]);
        read_slots(image,table,jumps,symbols,names,budget);
    }
}

void read_elf_slots(const Image &image,NativeSymbols &table) {
    const Sections sections(image.bytes);
    if (sections.rows.empty()) dynamic_symbols(image,table);
    else relocation_slots(image,table,sections);
}

void read_symbols(const Image &image,NativeSymbols &table) {
    const Sections sections(image.bytes);
    if (sections.rows.empty()) {
        PltResolver resolver;
        dynamic_symbols(image,table,nullptr,&resolver);
        return frame_ranges(image,table,sections,resolver);
    }
    frame_ranges(image,table,sections);
    // Cap work across all tables. An oversized debug table must not force a
    // large allocation or a full-file read just to inspect a single function.
    std::size_t budget=MaxSymbols;
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto sh=sections.row(i);
        const auto kind=field<U32>(sh,4);
        if ((kind!=2 && kind!=11) || field<U64>(sh,56)!=24) continue; // SYMTAB, DYNSYM
        const auto names=sections.strings(field<U32>(sh,40));
        const auto symbols=slice(image.bytes,field<U64>(sh,24),field<U64>(sh,32));
        if (names.empty() || symbols.empty() || symbols.size()%24) continue;
        if (symbols.size()/24>budget) { table.mark_elf_names_limited(); continue; }
        budget-=symbols.size()/24;
        definitions(image,table,symbols,names,&sections,kind==11 && allocated(image.pe,sh).has_value());
    }
    if (table.has_go_section) table.read_go(image);
}
} // namespace

// An explicit version lookup requires the section and loader descriptions
// to agree on all four linked tables. Ordinary names keep their old index
// and ambiguity rules, and never pay this additional query cost.
std::optional<U32> elf_symbol_version(const Image &image,std::string_view qualified) {
    const auto cap=qualified.find('@');
    if (cap==qualified.npos || !cap) return {};
    const bool want_default=qualified.substr(cap).starts_with("@@");
    const auto name=qualified.substr(0,cap),version=qualified.substr(cap+(want_default ? 2 : 1));
    if (version.empty() || version.find('@')!=version.npos) return {};
    const auto file=image.bytes;
    const Sections sections(file);
    if (sections.rows.empty()) return {};
    constexpr U32 Versym=0x6fffffffu,Verdef=0x6ffffffdu;
    Bytes sym,vs,vd;
    U32 dynsym=0;
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto row=sections.row(i);
        if (field<U32>(row,4)!=11 || !allocated(image.pe,row)) continue;
        if (dynsym) return {};
        dynsym=i;
        sym=row;
    }
    if (!dynsym || field<U64>(sym,56)!=24) return {};
    const auto strings_index=field<U32>(sym,40);
    const auto str=sections.row(strings_index);
    const auto strings=sections.strings(strings_index);
    if (strings.empty() || strings.front()!=0 || !allocated(image.pe,str)) return {};
    for (U32 i=1;i<sections.rows.size()/64;++i) {
        const auto row=sections.row(i);
        const auto kind=field<U32>(row,4),link=field<U32>(row,40);
        if (kind==Versym && link==dynsym) {
            if (!vs.empty() || !allocated(image.pe,row)) return {};
            vs=row;
        } else if (kind==Verdef && link==strings_index) {
            if (!vd.empty() || !allocated(image.pe,row)) return {};
            vd=row;
        }
    }
    if (vs.empty() || vd.empty() || field<U64>(vs,56)!=2) return {};
    auto bytes=[&](Bytes row) {return slice(file,field<U64>(row,24),field<U64>(row,32));};
    const auto symbols=bytes(sym),indices=bytes(vs),defs=bytes(vd);
    const auto count=field<U32>(vd,44);
    constexpr U32 MaxVersions=512;
    if (symbols.empty() || symbols.size()%24 || symbols.size()/24>MaxSymbols ||
        indices.size()!=2*(symbols.size()/24) || defs.empty() || defs.size()>65536 ||
        !count || count>MaxVersions) return {};

    // The section links alone do not prove these are the loader's records.
    constexpr std::array<U64,8> tags{5,6,10,11,0x6ffffff0u,0x6ffffffcu,0x6ffffffdu,0};
    const std::array<U64,8> required{field<U64>(str,16),field<U64>(sym,16),strings.size(),24,
                                   field<U64>(vs,16),field<U64>(vd,16),count,0};
    const auto ph=slice(file,field<U64>(file,32),U64(field<U16>(file,56))*56);
    Bytes dynamics;
    for (std::size_t i=0;i<ph.size();i+=56) {
        const auto row=ph.subspan(i,56);
        if (field<U32>(row,0)!=2) continue;
        if (!dynamics.empty()) return {};
        dynamics=slice(file,field<U64>(row,8),field<U64>(row,32));
        const auto at=image.from_va(field<U64>(row,16));
        if (dynamics.empty() || dynamics.size()%16 || dynamics.size()/16>4096 || !at) return {};
        const auto mapped=image.at(*at);
        if (mapped.data()!=dynamics.data() || mapped.size()<dynamics.size()) return {};
    }
    unsigned found=0;
    for (;!dynamics.empty();dynamics=dynamics.subspan(16)) {
        const auto tag=field<U64>(dynamics,0);
        const auto it=std::find(tags.begin(),tags.end(),tag);
        if (it==tags.end()) continue;
        const auto i=static_cast<unsigned>(it-tags.begin()),bit=1u<<i;
        if ((found&bit) || field<U64>(dynamics,8)!=required[i]) return {};
        found|=bit;
        if (!tag) break;
    }
    if (found!=255) return {};

    std::array<U16,MaxVersions> ids;
    U16 wanted=0;
    U32 pos=0;
    for (U32 i=0;i<count;++i) {
        const auto row=slice(defs,pos,20);
        if (row.empty() || field<U16>(row,0)!=1) return {};
        const auto flags=field<U16>(row,2),id=field<U16>(row,4),aux_count=field<U16>(row,6);
        const auto aux=field<U32>(row,12),next=field<U32>(row,16);
        if (!id || id>=0x8000 || (flags&~7u) || bool(flags&1)!=bool(id==1) ||
            std::find(ids.begin(),ids.begin()+i,id)!=ids.begin()+i || !aux_count || aux_count>MaxVersions ||
            aux<20 || (aux&3) || (i+1<count ? next<20 || (next&3) || next>defs.size()-pos : next!=0)) return {};
        ids[i]=id;
        const auto extent=next ? next : defs.size()-pos;
        const auto record=slice(defs,pos,extent);
        U32 cursor=aux;
        for (U32 j=0;j<aux_count;++j) {
            const auto item=slice(record,cursor,8);
            if (item.empty()) return {};
            const auto text=string_at(strings,field<U32>(item,0));
            const auto step=field<U32>(item,4);
            if (text.empty() || (j+1<aux_count ? step<8 || (step&3) || step>extent-cursor : step!=0)) return {};
            if (!j) {
                U32 hash=0;
                for (unsigned char c:text) {
                    hash=(hash<<4)+c;
                    const auto high=hash&0xf0000000u;
                    hash=(hash^(high>>24))&~high;
                }
                if (hash!=field<U32>(row,8)) return {};
                if (id>1 && text==version) {
                    if (wanted) return {};
                    wanted=id;
                }
            }
            cursor+=step;
        }
        pos+=next;
    }
    if (!wanted) return {};
    std::sort(ids.begin(),ids.begin()+count);
    std::optional<U32> answer;
    bool default_seen=false;
    for (std::size_t i=1;i<symbols.size()/24;++i) {
        const auto row=symbols.subspan(i*24,24);
        if (string_at(strings,field<U32>(row,0))!=name) continue;
        const auto shndx=field<U16>(row,6);
        if (!shndx) continue;
        const auto raw=field<U16>(indices,i*2),id=static_cast<U16>(raw&0x7fffu);
        if (id<=1) continue;
        if (!std::binary_search(ids.begin(),ids.begin()+count,id)) return {};
        if (!(raw&0x8000u)) {
            if (default_seen) return {};
            default_seen=true;
        }
        if (id!=wanted || (want_default && (raw&0x8000u))) continue;
        const unsigned type=row[4]&15u,bind=row[4]>>4,visibility=row[5]&3u;
        if (shndx>=0xff00 || (type!=2 && type!=10) || (bind!=1 && bind!=2) ||
            (visibility!=0 && visibility!=3)) return {};
        const auto owner=sections.row(shndx);
        const auto base=allocated(image.pe,owner);
        const auto at=image.from_va(field<U64>(row,8));
        if (answer || !base || !at || !(field<U64>(owner,8)&4) || *at<*base ||
            *at-*base>=field<U64>(owner,32) || image.at(*at,true).empty()) return {};
        answer=at;
    }
    return answer;
}

// load_elf has already sorted these PT_LOAD mappings and rejected virtual
// overlaps. Check the entire interval in the unique candidate, including
// its file-backed end. No linear section walk per load or table lookup.
Bytes NativeSymbols::scalar_bytes(const Image &image,U32 rva,U64 n) {
    const auto &pe=image.pe;
    if (!n || n>pe.image_size || rva>pe.image_size-n) return {};
    const auto it=std::upper_bound(pe.sections.begin(),pe.sections.end(),rva,
                                   [](U32 at,const auto &s){return at<s.rva;});
    if (it==pe.sections.begin()) return {};
    const auto &s=*std::prev(it);
    const auto delta=rva-s.rva,limit=std::min(s.raw_size,s.vsize);
    if (s.characteristics!=0x40000000u || delta>=limit || n>limit-delta ||
        s.raw_offset>image.bytes.size() || delta>image.bytes.size()-s.raw_offset) return {};
    return slice(image.bytes,s.raw_offset+delta,n);
}

// A small, independent proof for read-only file values. The ordinary name
// and import readers can skip unrecognized records, so neither is evidence
// that a relocation cannot write here. Do not build either index for this.
bool NativeSymbols::scalar_layout(const Image &image) {
    const auto file=image.bytes;
    if (file.size()<64 || field<U16>(file,16)!=3 || image.pe.image_base) return false;
    U64 budget=scalar_limit-64; // Include the ELF and program headers.
    const auto phoff=field<U64>(file,32);
    auto ph=slice(file,phoff,U64(field<U16>(file,56))*56);
    if (ph.empty() || ph.size()>budget) return false;
    budget-=ph.size();
    // load_elf checked the file ranges, alignments and virtual ends. Also
    // require distinct virtual pages, disjoint file ranges and a single RW
    // mapping, so proving write confinement covers every accepted scalar.
    U64 rw=0,raw=0,size=0,last=0,last_raw=0,dyn=0,dyn_raw=0,dyn_size=0;
    const auto header_end=phoff+ph.size();
    for (;!ph.empty();ph=ph.subspan(56)) {
        const auto type=field<U32>(ph,0),flags=field<U32>(ph,4);
        const auto pos=field<U64>(ph,8),va=field<U64>(ph,16);
        const auto bytes=field<U64>(ph,32),extent=field<U64>(ph,40);
        if (type==1) { // PT_LOAD
            if (!bytes || flags<4 || flags>6 || ((pos^va)&4095) || pos<last_raw ||
                (va&~U64(4095))<last || (!last && (pos || va || flags!=4 || bytes<header_end))) return false;
            last=va+extent;
            last_raw=pos+bytes;
            if (flags==6) {
                if (size) return false;
                rw=va; raw=pos; size=bytes;
            }
        } else if (type==2) { // PT_DYNAMIC
            if (dyn_size || flags!=6 || (va&7) || !bytes || bytes%16 || bytes>budget || bytes!=extent)
                return false;
            dyn=va; dyn_raw=pos; dyn_size=bytes;
            budget-=bytes;
        } else if (type!=0 && type!=4 && type!=6 && type!=7 && (type<0x6474e550 || type>0x6474e553))
            return false;
    }
    const auto writable=[&](U64 at,U64 n) {
        return at>=rw && at-rw<=size && n<=size-(at-rw);
    };
    if (!dyn_size || !writable(dyn,dyn_size) || dyn_raw!=raw+(dyn-rw)) return false;
    auto dt=slice(file,dyn_raw,dyn_size);
    enum Tag { PltSize=2, Got=3, Rela=7, RelaSize=8, RelaEntry=9, PltType=20, JumpRel=23 };
    std::array<U64,30> values{};
    U32 seen=0;
    U64 relatives=0;
    for (;!dt.empty();dt=dt.subspan(16)) {
        const auto tag=field<U64>(dt,0),value=field<U64>(dt,8);
        if (!tag) break;
        if (tag==1 || tag==0x6ffffef5 || tag==0x6ffffff0 || (tag>=0x6ffffffc && tag<=0x6fffffff))
            continue; // NEEDED, GNU hash and version tables
        if (tag==0x6ffffff9) {
            if (!value || relatives) return false;
            relatives=value;
            continue;
        }
        // Reject REL, RELR, TEXTREL, DEBUG and all unknown encodings.
        if (!((tag>=2 && tag<=15) || tag==PltType || tag==JumpRel || (tag>=25 && tag<=29)) ||
            (seen&(1u<<tag))) return false;
        seen|=1u<<tag;
        values[tag]=value;
    }
    const auto got=values[Got],data=values[Rela],jump=values[JumpRel];
    const auto n=values[RelaSize],m=values[PltSize];
    const auto write=[&](U64 at,U64 width) {
        return !(at&7) && writable(at,width) && (at+width<=dyn || dyn+dyn_size<=at);
    };
    if (dt.empty() || values[RelaEntry]!=24 || values[PltType]!=Rela || !write(got,24) ||
        !n || !m || n%24 || m%24 || n>budget || m>budget-n || relatives>n/24) return false;
    const auto table=[&](U64 at,U64 length) -> Bytes {
        const auto rva=image.from_va(at);
        if (!rva || at<header_end || (at&7)) return {};
        return scalar_bytes(image,*rva,length);
    };
    auto rows=table(data,n),plt=table(jump,m);
    if (rows.empty() || plt.empty() || (data<jump+m && jump<data+n)) return false;
    const auto relocations=[&](Bytes entries,bool jumps) {
        for (U64 i=0;!entries.empty();entries=entries.subspan(24),++i) {
            const auto at=field<U64>(entries,0),info=field<U64>(entries,8);
            const auto type=static_cast<U32>(info);
            // Only 8-byte AMD64 writes: 64, GLOB_DAT, RELATIVE,
            // DTPMOD64 and PLT JUMP_SLOT. No COPY, TLSDESC or IRELATIVE.
            if (jumps ? type!=7 : (type!=1 && type!=6 && type!=8 && type!=16)) return false;
            if (!jumps && (i<relatives || type==8) && info!=8) return false;
            if (!write(at,8) || (at<got+24 && got<at+8)) return false;
        }
        return true;
    };
    return relocations(rows,false) && relocations(plt,true);
}

std::optional<std::pair<U32,U32>> merged_elf_range(
    const Image &image,U32 rva,std::optional<std::pair<U32,U32>> known) {
    const auto &index=*image.symbols->large_frames;
    if (known) {
        const auto next=index.after(known->first);
        if (next==index.count || index.start(next)>=known->second) {
            // A conflicting sized symbol and FDE invalidate both lengths.
            if (next && index.start(next-1)==known->first) {
                const auto frame=index.read(image,next-1);
                if (frame && frame->second!=known->second) return {};
            }
            return known;
        }
        // The old symbol spans another root. An independent FDE starting
        // at that later root may still own the requested address.
    }
    const auto next=index.after(rva);
    if (!next) return {};
    const auto frame=index.read(image,next-1);
    if (!frame || rva>=frame->second || (next<index.count && index.start(next)<frame->second)) return {};
    // Include the start itself. A symbol with no usable length may have
    // conflicting aliases, and cannot be silently replaced by this FDE.
    const auto &roots=image.symbols->entries();
    const auto it=std::lower_bound(roots.begin(),roots.end(),frame->first);
    if (it!=roots.end() && *it<frame->second) return {};
    return frame;
}

std::optional<ElfEhFrame> elf_eh_frame(const Image &image,U32 entry,U32 end) {
    if (!image.is_elf()) return {};
    const auto &table=image.symbols->load(image);
    if (const auto &index=table.large_frames) {
        const auto next=index->after(entry);
        if (!next || index->start(next-1)!=entry || (next<index->count && index->start(next)<end)) return {};
        ElfEhFrame result;
        if (index->read(image,next-1,&result) && result.lsda && result.end==end) return result;
        return {};
    }
    const auto &records=table.protected_frames;
    const auto it=std::lower_bound(records.begin(),records.end(),entry,
        [](const ElfEhFrame &row,U32 key){return row.begin<key;});
    if (it==records.end() || it->begin!=entry || it->end!=end ||
        (it+1!=records.end() && it[1].begin<end)) return {};
    return *it;
}

bool enumerate_elf_frames(const Image &image,U32 first,const std::function<bool(U32)> &emit) {
    const auto &index=*image.symbols->large_frames;
    for (U32 i=first ? index.after(first-1) : 0;i<index.count;++i) {
        if (const auto span=index.read(image,i);span && !emit(span->first)) return false;
    }
    return true;
}

std::optional<U32> next_elf_frame(const Image &image,U32 rva) {
    const auto &index=*image.symbols->large_frames;
    const auto next=index.after(rva);
    if (next<index.count)
        if (auto frame=index.read(image,next)) return frame->first;
    return {};
}

std::optional<PlainElfFrame> plain_elf_frame(const Image &image,U32 entry,U32 end,bool allow_language) {
    if (!image.is_elf()) return {};
    const auto &table=image.symbols->load(image);
    Bytes data;
    U32 frame=0;
    std::optional<U32> offset;
    if (!table.unindexed_fdes.empty()) {
        const auto &rows=table.unindexed_fdes;
        auto it=std::lower_bound(rows.begin(),rows.end(),std::pair{entry,U32{0}});
        if (it==rows.end() || it->first!=entry || (it+1!=rows.end() && it[1].first<end)) return {};
        data=table.unindexed_records;
        frame=table.unindexed_base;
        offset=it->second;
    } else {
        const auto index=frame_index(image,nullptr);
        if (!index || !index->count) return {};
        const auto i=entry ? index->after(entry-1) : 0;
        if (i==index->count || index->start(i)!=entry || (i && index->start(i-1)>=entry) ||
            (i+1<index->count && end>index->start(i+1))) return {};
        offset=index->offset(i);
        data=index->records;
        frame=index->frame;
    }
    if (!offset) return {};
    ElfEhFrame lang{};
    const auto range=frame_range(image,data,frame,*offset,allow_language ? &lang : nullptr);
    if (!range || range->first!=entry || range->second!=end) return {};
    // frame_range verified both physical records. Retain the distinction
    // between an ordinary call entry and additional initial unwind rules.
    const auto size=field<U32>(data,*offset);
    if (size<13 || size>4096) return {};
    const auto fde=data.subspan(*offset,4+size);
    const auto base=U64(*offset)+4-field<U32>(fde,4);
    const auto length=field<U32>(data,base);
    if (allow_language && lang.lsda) {
        // frame_range validated all three zPLR encodings and lengths.
        // CFI starts beyond the personality/LSDA prefix, not at zR's
        // hard-coded offset. Require the same initial CFA and saved RIP.
        const auto record=data.subspan(base,4+length);
        const auto cfi=record.subspan(18+record[17]);
        constexpr std::uint8_t standard[]{0x0c,7,8,0x90,1};
        if (cfi.size()<sizeof(standard) || !std::equal(std::begin(standard),std::end(standard),cfi.begin()) ||
            !std::all_of(cfi.begin()+sizeof(standard),cfi.end(),[](auto b){return !b;})) return {};
        const unsigned width=record[17+record[17]]==0x1b ? 4 : 8;
        return PlainElfFrame{fde.subspan(9+2*width+fde[8+2*width]),true};
    }
    if (length<18 || length>32 || fde[16]) return {};
    const auto cie=data.subspan(base+8,length-4);
    constexpr std::uint8_t initial[]{1,'z','R',0,1,0x78,16,1,0x1b,0x0c,7,8,0x90,1};
    if (!std::equal(std::begin(initial),std::end(initial),cie.begin())) return {};
    const bool standard=std::all_of(cie.begin()+sizeof(initial),cie.end(),[](auto b){return b==0;});
    return PlainElfFrame{fde.subspan(17),standard};
}

void elf_exit_slots(const Image &image,NoReturnImports &out) {
    dynamic_symbols(image,*image.symbols,&out);
}

std::span<const std::uint8_t> elf_unmapped_data(const Image &image,U32 rva) {
    if (!image.is_elf() || rva>UINT64_MAX-image.pe.image_base) return {};
    const auto va=image.pe.image_base+rva;
    const Sections sections(image.bytes);
    constexpr U64 alloc=2,exec=4,compressed=0x800;
    struct Extent {
        U64 start,length;
        bool contains(U64 at) const {return at>=start && at-start<length;}
        bool intersects(Extent other) const {
            return length && other.length && (start<=other.start ? contains(other.start) : other.contains(start));
        }
    };
    Bytes owner,bytes;
    Extent virtual_range{},file_range{};
    for (auto rows=sections.rows;!rows.empty();rows=rows.subspan(64)) {
        const auto flags=field<U64>(rows,8);
        if (!(flags&alloc)) continue;
        const Extent addresses{field<U64>(rows,16),field<U64>(rows,32)};
        if (!addresses.contains(va)) continue;
        if (!owner.empty() || field<U32>(rows,4)!=1 || (flags&(exec|compressed)) ||
            addresses.start<image.pe.image_base || addresses.length>UINT64_MAX-addresses.start ||
            addresses.start-image.pe.image_base+addresses.length>U64(UINT32_MAX)+1) return {};
        const Extent storage{field<U64>(rows,24),addresses.length};
        bytes=slice(image.bytes,storage.start,storage.length);
        if (bytes.empty()) return {};
        owner=rows.first(64);
        virtual_range=addresses;
        file_range=storage;
    }
    if (owner.empty()) return {};
    // Neither runtime memory (including zero-fill) nor any loader-backed
    // file bytes may alias the section. A section label cannot override a
    // segment mapping, even if the query starts outside the overlap.
    for (const auto &segment:image.pe.sections) {
        if (virtual_range.intersects({image.pe.image_base+segment.rva,segment.vsize}) ||
            file_range.intersects({segment.raw_offset,segment.raw_size})) return {};
    }
    for (auto rows=sections.rows;!rows.empty();rows=rows.subspan(64)) {
        if (rows.data()==owner.data() || !(field<U64>(rows,8)&alloc)) continue;
        const auto size=field<U64>(rows,32);
        if (virtual_range.intersects({field<U64>(rows,16),size}) ||
            (field<U32>(rows,4)!=8 && file_range.intersects({field<U64>(rows,24),size}))) return {};
    }
    return bytes.subspan(static_cast<std::size_t>(va-virtual_range.start));
}

std::unique_ptr<NativeSymbols> load_elf(Bytes file,PeInfo &layout) {
    auto fail=[&](const char *message) -> std::unique_ptr<NativeSymbols> {
        layout={};
        layout.error=message;
        return {};
    };
    if (file.size()<64 || !elf_magic(file) || file[4]!=2 || file[5]!=1 || file[6]!=1 ||
        field<U16>(file,18)!=62 || field<U32>(file,20)!=1 || field<U16>(file,52)!=64 ||
        (field<U16>(file,16)!=2 && field<U16>(file,16)!=3))
        return fail("expected a little-endian x86-64 ELF executable or shared object");
    const auto offset=field<U64>(file,32);
    const auto count=field<U16>(file,56);
    const auto headers=slice(file,offset,U64(count)*56);
    if (offset<64 || headers.empty() || field<U16>(file,54)!=56 || count==0xffff)
        return fail("invalid ELF program header table");

    // The image uses 32-bit relative addresses even for high preferred VAs.
    // File offsets retain all 64 bits and no segment is copied or zero-filled.
    U64 base=UINT64_MAX,end=0;
    for (U32 i=0;i<count;++i) {
        const auto ph=headers.subspan(i*56,56);
        if (field<U32>(ph,0)!=1) continue; // PT_LOAD
        const auto raw=field<U64>(ph,8),va=field<U64>(ph,16),size=field<U64>(ph,32);
        const auto capacity=field<U64>(ph,40),align=field<U64>(ph,48);
        if (size>capacity || (size && slice(file,raw,size).empty()) || capacity>UINT64_MAX-va ||
            (align>1 && (!std::has_single_bit(align) || ((va^raw)&(align-1)))))
            return fail("invalid ELF load segment");
        if (!capacity) continue;
        base=std::min(base,va);
        end=std::max(end,va+capacity);
    }
    if (base>=end || end-base>UINT32_MAX) return fail("ELF requires a nonempty image within 32-bit RVA space");
    layout.image_base=base;
    layout.image_size=static_cast<U32>(end-base);
    layout.machine=62;
    for (U32 i=0;i<count;++i) {
        const auto ph=headers.subspan(i*56,56);
        if (field<U32>(ph,0)!=1 || !field<U64>(ph,40)) continue;
        const auto flags=field<U32>(ph,4);
        auto &segment=layout.sections.emplace_back();
        segment.name="LOAD"+std::to_string(i);
        segment.rva=static_cast<U32>(field<U64>(ph,16)-base);
        segment.raw_offset=field<U64>(ph,8);
        segment.raw_size=static_cast<U32>(field<U64>(ph,32));
        segment.vsize=static_cast<U32>(field<U64>(ph,40));
        segment.characteristics=(flags&1 ? 0x20000000u : 0) | (flags&4 ? 0x40000000u : 0) |
                                (flags&2 ? 0x80000000u : 0);
    }
    std::sort(layout.sections.begin(),layout.sections.end(),[](const auto &a,const auto &b){return a.rva<b.rva;});
    for (std::size_t i=1;i<layout.sections.size();++i) {
        const auto &prior=layout.sections[i-1];
        if (prior.rva+prior.vsize>layout.sections[i].rva) return fail("overlapping ELF load segments");
    }
    auto symbols=std::make_unique<NativeSymbols>(NativeSymbols::Format::Elf,read_symbols,read_elf_slots);
    if (const auto entry=field<U64>(file,24)) {
        if (entry<base || entry>=end) return fail("ELF entry outside image");
        layout.entry_rva=static_cast<U32>(entry-base);
        symbols->has_entry=true;
    }
    named_sections(file,layout,*symbols);
    layout.valid=true;
    return symbols;
}
} // namespace dfa::native
