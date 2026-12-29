#include "native_macho.hpp"
#include "native_image.hpp"
#include "native_unwind.hpp"
#include <cstring>

namespace dfa::native {
namespace {
using Bytes=std::span<const std::uint8_t>;
using U32=std::uint32_t;
using U64=std::uint64_t;
constexpr U32 Segment64=0x19, Symtab=2, FunctionStarts=0x26, Main=0x80000028, UnixThread=5;
constexpr U32 Execute=0x20000000, Read=0x40000000, Write=0x80000000;
constexpr U32 MaxSymbols=1u<<20, MaxSections=1u<<18;

template<class T> T field(Bytes record,unsigned offset) {
    T value;
    std::memcpy(&value,record.data()+offset,sizeof(value));
    return value;
}
Bytes slice(Bytes file,U64 offset,U64 count) {
    if (offset>file.size() || count>file.size()-offset) return {};
    return file.subspan(static_cast<std::size_t>(offset),static_cast<std::size_t>(count));
}
std::string_view name16(Bytes record,unsigned offset) {
    const auto *s=reinterpret_cast<const char *>(record.data()+offset);
    const auto *end=static_cast<const char *>(std::memchr(s,0,16));
    return {s,end ? std::size_t(end-s) : 16};
}

template<class F> bool commands(Bytes file,F visit) {
    const auto length=field<U32>(file,20);
    if (length>file.size()-32) return false;
    auto rest=file.subspan(32,length);
    for (auto left=field<U32>(file,16);left;--left) {
        if (rest.size()<8) return false;
        const auto size=field<U32>(rest,4);
        if (size<8 || size>rest.size() || (size&7)) return false;
        if (!visit(field<U32>(rest,0),rest.first(size))) return false;
        rest=rest.subspan(size);
    }
    return rest.empty();
}

// LC_FUNCTION_STARTS contains deltas from __TEXT, not symbol sizes. An
// alignment gap or a literal pool before the next start is not function code.
void read_starts(const Image &image,NativeSymbols &table,Bytes data) {
    U32 rva=0;
    std::size_t index=0;
    U32 remaining=MaxSymbols;
    while (!data.empty()) {
        U64 delta=0;
        for (unsigned shift=0;;shift+=7) {
            if (data.empty() || shift>28) return;
            const auto byte=data.front();
            data=data.subspan(1);
            delta|=U64(byte&127)<<shift;
            if (!(byte&128)) break;
        }
        if (!delta || delta>=image.pe.image_size-rva) return;
        if (!remaining--) {
            table.mark_limited();
            return;
        }
        rva+=static_cast<U32>(delta);
        while (index<image.pe.sections.size()) {
            const auto &s=image.pe.sections[index];
            if (rva<s.rva) break;
            if (rva-s.rva<s.raw_size) {
                if (s.characteristics&Execute) table.add_function(rva,0,{});
                break;
            }
            ++index;
        }
    }
}

std::string_view symbol_name(Bytes row,Bytes strings) {
    const auto str=field<U32>(row,0);
    if (!str || str>=strings.size()) return {};
    const auto *name=reinterpret_cast<const char *>(strings.data()+str);
    const auto *end=static_cast<const char *>(std::memchr(name,0,std::min<std::size_t>(strings.size()-str,4096)));
    return end && end!=name ? std::string_view(name,end) : std::string_view{};
}

// Each lazy/non-lazy pointer section indexes LC_DYSYMTAB's indirect table.
// The on-disk pointer contents are not a resolved runtime address.
void read_indirect(const Image &image,NativeSymbols &table,Bytes symbols,Bytes strings,Bytes dyn) {
    if (dyn.empty() || symbols.empty() || strings.empty()) return;
    const auto first_undef=field<U32>(dyn,24),undef_count=field<U32>(dyn,28);
    if (first_undef>symbols.size()/16 || undef_count>symbols.size()/16-first_undef) return;
    const auto indirect=slice(image.bytes,field<U32>(dyn,56),U64(field<U32>(dyn,60))*4);
    if (indirect.empty()) return;
    std::size_t ordinal=0;
    U32 budget=MaxSymbols;
    commands(image.bytes,[&](U32 cmd,Bytes segment) {
        if (cmd!=Segment64) return true;
        const auto n=field<U32>(segment,64);
        for (U32 j=0;j<n;++j) {
            const auto section=segment.subspan(72+80*j,80);
            const auto &mapping=table.sections[ordinal++];
            const auto kind=field<U32>(section,64)&255;
            if (kind!=6 && kind!=7 && kind!=0x10) continue;
            const auto first=field<U32>(section,68),count=mapping.size/8;
            if (!count || mapping.size%8 || first>indirect.size()/4 || count>indirect.size()/4-first) continue;
            if (count>budget) {
                table.mark_limited();
                return false;
            }
            budget-=count;
            for (U32 i=0;i<count;++i) {
                const auto index=field<U32>(indirect.subspan(4ull*(first+i)),0);
                if (index>=symbols.size()/16) continue; // Includes LOCAL and ABS entries.
                if (undef_count && (index<first_undef || index-first_undef>=undef_count)) continue;
                const auto row=symbols.subspan(16ull*index,16);
                if ((row[4]&0xef)!=1 || row[5] || field<U64>(row,8)) continue;
                table.add_slot(mapping.rva+8*i,symbol_name(row,strings));
            }
        }
        return true;
    });
}

void read_macho_symbols(const Image &image,NativeSymbols &table) {
    Bytes symbols,strings,starts,dyn;
    commands(image.bytes,[&](U32 cmd,Bytes row) {
        if (cmd==Symtab && row.size()>=24) {
            symbols=slice(image.bytes,field<U32>(row,8),U64(field<U32>(row,12))*16);
            strings=slice(image.bytes,field<U32>(row,16),field<U32>(row,20));
        } else if (cmd==0xb && row.size()>=80)
            dyn=row;
        else if (cmd==FunctionStarts && row.size()>=16)
            starts=slice(image.bytes,field<U32>(row,8),field<U32>(row,12));
        return true;
    });
    read_starts(image,table,starts);
    read_macho_frames(image,table);
    if (symbols.size()/16>MaxSymbols) {
        // A partial name table cannot prove that a spelling is unique.
        table.mark_limited();
        return;
    }
    read_indirect(image,table,symbols,strings,dyn);
    for (;!symbols.empty();symbols=symbols.subspan(16)) {
        if ((symbols[4]&0xee)!=0x0e || !symbols[5] || symbols[5]>table.sections.size()) continue;
        const auto rva=image.from_va(field<U64>(symbols,8));
        const auto &s=table.sections[symbols[5]-1];
        if (!rva || *rva<s.rva || *rva-s.rva>=s.size) continue;
        const auto label=symbol_name(symbols,strings);
        if (label.empty()) continue;
        if (!image.at(*rva,true).empty() && ((symbols[4]&1) || starts.empty()))
            table.add_function(*rva,0,label);
        else table.add_name(*rva,label);
        if ((symbols[4]&0x11)==1) table.exported.emplace_back(label,*rva); // N_EXT, not N_PEXT
    }
}

// Split executable segments at their section boundaries. __TEXT also holds
// headers, strings and unwind tables that should never be decoded as code.
bool map_segment(Bytes cmd,PeInfo &layout,NativeSymbols &table) {
    const auto va=field<U64>(cmd,24),vm=field<U64>(cmd,32);
    const auto off=field<U64>(cmd,40),size=field<U64>(cmd,48);
    const auto prot=field<U32>(cmd,60),count=field<U32>(cmd,64);
    if (count>MaxSections-table.sections.size()) return false;
    const auto segment=name16(cmd,8);
    if (!size && !count && (!vm || segment=="__PAGEZERO")) return true;
    if (va<layout.image_base || va-layout.image_base>UINT32_MAX ||
        vm>UINT32_MAX-(va-layout.image_base) || vm>UINT64_MAX-va) return false;
    const auto start=static_cast<U32>(va-layout.image_base);
    layout.image_size=std::max(layout.image_size,start+static_cast<U32>(vm));
    const U32 attrs=((prot&1)?Read:0)|((prot&2)?Write:0);
    const auto append=[&](std::string_view name,U32 delta,U32 bytes,bool code) {
        if (bytes) layout.sections.push_back({std::string(name),start+delta,bytes,off+delta,bytes,
                                             attrs|(code ? Execute : 0)});
    };
    U32 previous=0;
    for (U32 n=0;n<count;++n) {
        const auto row=cmd.subspan(72+80*n,80);
        const auto addr=field<U64>(row,32),extent=field<U64>(row,40);
        const auto name=name16(row,0);
        const auto flags=field<U32>(row,64),kind=flags&255;
        if (addr<va || addr-va>vm || extent>vm-(addr-va)) return false;
        const auto delta=static_cast<U32>(addr-va),length=static_cast<U32>(extent);
        // Keep 1-based section ordinals stable even for zero-fill sections.
        const bool empty=!length || kind==1 || kind==0xc || kind==0x12;
        table.sections.push_back({name,start+delta,empty ? 0 : length});
        if (empty) continue;
        if (delta<previous || delta>size || length>size-delta || field<U32>(row,48)!=off+delta)
            return false;
        append(segment,previous,delta-previous,false);
        append(segment,delta,length,(prot&4) && ((flags&0x80000400u) || name=="__text" || kind==8));
        previous=delta+length;
    }
    append(segment,previous,static_cast<U32>(size)-previous,!count && (prot&4));
    return true;
}
} // namespace

std::unique_ptr<NativeSymbols> load_macho(Bytes file,PeInfo &layout) {
    auto fail=[&](const char *error) -> std::unique_ptr<NativeSymbols> {
        layout={};
        layout.error=error;
        return {};
    };
    if (file.size()<32 || !macho_magic(file) || field<U32>(file,4)!=0x01000007 ||
        (field<U32>(file,12)!=2 && field<U32>(file,12)!=6 && field<U32>(file,12)!=8))
        return fail("expected a thin x86-64 Mach-O executable, library or bundle");
    std::optional<U64> base,main_offset,thread_pc;
    bool symtab=false,dysymtab=false,function_starts=false;
    std::vector<Bytes> segments;
    if (!commands(file,[&](U32 cmd,Bytes row) {
        if (cmd==Segment64) {
            if (row.size()<72 || field<U32>(row,64)>(row.size()-72)/80) return false;
            const auto off=field<U64>(row,40),size=field<U64>(row,48);
            if (size>field<U64>(row,32) || (size && slice(file,off,size).empty())) return false;
            if (!off && size) {
                if (base || size<32+U64(field<U32>(file,20))) return false;
                base=field<U64>(row,24);
            }
            if (segments.size()>=MaxSections) return false;
            segments.push_back(row);
        } else if (cmd==Symtab || cmd==0xb || cmd==FunctionStarts) {
            bool &seen=cmd==Symtab ? symtab : cmd==0xb ? dysymtab : function_starts;
            if (seen) return false;
            seen=true;
        } else if (cmd==Main) {
            if (row.size()<24 || main_offset) return false;
            main_offset=field<U64>(row,8);
        } else if (cmd==UnixThread && row.size()>=184 && field<U32>(row,8)==4 && field<U32>(row,12)==42) {
            thread_pc=field<U64>(row,144);
        } else if ((cmd==0x21 || cmd==0x2c) && (row.size()<20 || field<U32>(row,16))) {
            return false;
        }
        return true;
    }) || !base) return fail("invalid or unsupported Mach-O load commands");
    auto symbols=std::make_unique<NativeSymbols>(NativeSymbols::Format::MachO,read_macho_symbols);
    layout.image_base=*base;
    layout.headers_size=32+field<U32>(file,20);
    for (const auto &cmd:segments)
        if (!map_segment(cmd,layout,*symbols)) return fail("invalid or unsupported Mach-O segment layout");
    std::sort(layout.sections.begin(),layout.sections.end(),[](const auto &a,const auto &b){return a.rva<b.rva;});
    U32 end=0;
    for (const auto &s:layout.sections) {
        if (s.rva<end) return fail("overlapping Mach-O segments");
        end=s.rva+s.raw_size;
        if (!(s.characteristics&Execute)) continue;
        if (main_offset) {
            if (*main_offset<s.raw_offset || *main_offset-s.raw_offset>=s.raw_size) continue;
            layout.entry_rva=s.rva+static_cast<U32>(*main_offset-s.raw_offset);
        } else if (thread_pc && *thread_pc>=*base+s.rva && *thread_pc-(*base+s.rva)<s.raw_size) {
            layout.entry_rva=static_cast<U32>(*thread_pc-*base);
        } else continue;
        if (symbols->has_entry) return fail("ambiguous Mach-O entry");
        symbols->has_entry=true;
    }
    if ((main_offset || thread_pc) && !symbols->has_entry)
        return fail("Mach-O entry outside executable sections");
    layout.valid=true;
    return symbols;
}
} // namespace dfa::native
