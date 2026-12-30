#include "go_metadata.hpp"
#include "native_elf_records.hpp"
#include "dfa/utf8.hpp"
#include <charconv>
#include <unordered_set>

namespace dfa::native {
namespace {
using elf_detail::Bytes;
using elf_detail::U32;
using elf_detail::U64;
using elf_detail::field;
using View=std::string_view;
using Budget=GoMetadataBudget;

constexpr View build_magic="\xff Go buildinf:";
constexpr View mod_start="\x30\x77\xaf\x0c\x92\x74\x08\x02\x41\xe1\xc1\x07\xe6\xd6\x18\xe6";
constexpr View mod_end{"\xf9\x32\x43\x31\x86\x18\x20\x72\x00\x82\x42\x10\x41\x16\xd8\xf2",16};
constexpr unsigned build_header_size=32,build_align=16;
constexpr U32 pcln_go118=0xfffffff0,pcln_go120=0xfffffff1;

View view(Bytes bytes) {
    return {reinterpret_cast<const char *>(bytes.data()),bytes.size()};
}

std::optional<U64> uvarint(Bytes &bytes) {
    U64 result=0;
    for (unsigned shift=0;shift<64 && !bytes.empty();shift+=7) {
        const auto byte=bytes.front();
        bytes=bytes.subspan(1);
        if ((shift && !byte) || (shift==63 && byte>1)) return {};
        result|=U64(byte&127)<<shift;
        if (!(byte&128)) return result;
    }
    return {};
}

std::optional<View> string(Bytes &bytes,U64 limit) {
    const auto len=uvarint(bytes);
    if (!len || *len>bytes.size() || *len>limit) return {};
    const auto n=static_cast<std::size_t>(*len);
    const auto result=view(bytes.first(n));
    bytes=bytes.subspan(n);
    return result;
}

bool printable(View text) {
    return valid_utf8(text) && std::ranges::none_of(text,[](unsigned char c){return c<32 || c==127;});
}

// Static only. Use the existing ELF loader view for pointer-bearing data.
std::optional<U32> pointer(const Image &image,U32 slot) {
    if (image.is_elf()) {
        const auto target=elf_loaded_pointer(image,slot);
        return target ? std::optional{target->target} : std::nullopt;
    }
    const auto bytes=image.at(slot);
    return bytes.size()>=8 ? image.from_va(field<U64>(bytes,0)) : std::nullopt;
}

std::optional<View> indirect_string(const Image &image,U32 slot,U64 limit) {
    const auto header=pointer(image,slot);
    if (!header) return {};
    const auto bytes=image.at(*header);
    if (bytes.size()<16) return {};
    const auto len=field<U64>(bytes,8);
    if (!len) return View{};
    if (len>limit) return {};
    const auto payload=pointer(image,*header);
    if (!payload) return {};
    const auto data=image.at(*payload);
    if (len>data.size()) return {};
    return view(data.first(static_cast<std::size_t>(len)));
}

void module_info(GoBuildInfo &info,View module,bool full) {
    if (module.empty()) return;
    if (module.size()<mod_start.size()+mod_end.size() ||
        !module.starts_with(mod_start) || !module.ends_with(mod_end)) {
        info.module_incomplete=true;
        return;
    }
    module.remove_prefix(mod_start.size());
    module.remove_suffix(mod_end.size());
    while (!module.empty()) {
        const auto nl=module.find('\n');
        if (nl==module.npos) {info.module_incomplete=true;break;}
        auto row=module.substr(0,nl);
        module.remove_prefix(nl+1);
        const auto sep=row.find('\t');
        const auto key=row.substr(0,sep);
        if (sep==row.npos) continue;
        row.remove_prefix(sep+1);
        if (key=="path" && row.size()<=Budget::name_bytes && printable(row)) info.path=row;
        if (key=="mod") {
            const auto tab=row.find('\t');
            const auto name=row.substr(0,tab);
            auto tail=tab==row.npos ? View{} : row.substr(tab+1);
            const auto version=tail.substr(0,tail.find('\t'));
            if (name.size()<=Budget::name_bytes && version.size()<=Budget::version_bytes &&
                printable(name) && printable(version)) {
                info.module=name;
                info.module_version=version;
            }
        }
        if (key=="dep" || key=="build") {
            auto &count=key=="dep" ? info.dependency_count : info.setting_count;
            auto &rows=key=="dep" ? info.dependencies : info.settings;
            ++count;
            if (full && rows.size()<Budget::visible_build_rows && row.size()<=Budget::name_bytes &&
                valid_utf8(row) && std::ranges::none_of(row,[](unsigned char c){return (c<32 && c!='\t') || c==127;}))
                rows.push_back(row);
        }
    }
}

std::optional<GoBuildInfo> decode_buildinfo(const Image &image,Bytes bytes,U32 rva,bool full) {
    const auto flag=bytes[15];
    if ((flag!=0 && flag!=2) || bytes[14]!=8) return {};
    std::optional<View> version,module;
    if (flag==2) {
        bytes=bytes.subspan(build_header_size);
        version=string(bytes,Budget::version_bytes);
        if (version) module=string(bytes,Budget::module_bytes);
    } else {
        version=indirect_string(image,rva+16,Budget::version_bytes);
        module=indirect_string(image,rva+24,Budget::module_bytes);
    }
    if (!version || !printable(*version)) return {};
    auto release=*version;
    if (release.starts_with("devel ")) release.remove_prefix(6);
    if (!release.starts_with("go1.")) return {};
    release.remove_prefix(4);
    GoBuildInfo info;
    const auto parsed=std::from_chars(release.data(),release.data()+release.size(),info.minor);
    if (parsed.ec!=std::errc{} || (parsed.ptr!=release.data()+release.size() &&
        *parsed.ptr!='.' && *parsed.ptr!='r' && *parsed.ptr!='b' && *parsed.ptr!='-' && *parsed.ptr!=' ')) return {};
    info.version=*version;
    info.rva=rva;
    if (module) module_info(info,*module,full);
    else info.module_incomplete=true;
    return info;
}

std::optional<GoBuildInfo> scan_buildinfo(const Image &image,U32 rva,U32 size,bool full) {
    auto bytes=image.at(rva);
    if (size>bytes.size()) return {};
    bytes=bytes.first(size);
    const auto bound=std::min<std::size_t>(bytes.size(),Budget::buildinfo_search_bytes);
    if (bound<build_header_size) return {};
    // Bound the search independently of the two length-prefixed payloads.
    for (std::size_t i=(build_align-rva%build_align)%build_align;i<=bound-build_header_size;i+=build_align) {
        if (bytes[i]!=0xff || !view(bytes.subspan(i,build_magic.size())).starts_with(build_magic)) continue;
        if (auto result=decode_buildinfo(image,bytes.subspan(i),rva+static_cast<U32>(i),full)) return result;
    }
    return {};
}

constexpr unsigned type_size=48,struct_size=80,uncommon_size=16,field_size=24;
constexpr unsigned kind_pointer=22,kind_struct=25,kind_mask=31;
constexpr auto uncommon=1u,extra_star=2u,named_type=4u,is_embedded=1u<<3;

struct ModuleLayout {
    unsigned types,typelinks;
};
std::optional<ModuleLayout> module_layout(unsigned minor,U32 pcln_magic) {
    // runtime/symtab.go in tagged Go 1.19–1.26. 1.20 added the
    // coverage counters, 1.26 added epclntab, and 1.27 removed typelinks.
    if (minor==19 && pcln_magic==pcln_go118) return ModuleLayout{280,336};
    if (minor>=20 && minor<=25 && pcln_magic==pcln_go120) return ModuleLayout{296,352};
    if (minor==26 && pcln_magic==pcln_go120) return ModuleLayout{296,360};
    return {};
}

struct Name {
    View text;
    bool embedded=false;
};
struct Type {
    U32 rva;
    U64 size;
    unsigned align,kind,flags;
    View name;
};

struct TypeRecords {
    const Image &image;
    U32 first,end;
    unsigned work=Budget::field_rows;
    bool scalar(U32 rva,U32 width) const {
        return !image.is_elf() || elf_unrelocated(image,rva,width);
    }
    Bytes at(U32 rva,unsigned width) const {
        if (rva<first || rva>=end || width>end-rva) return {};
        const auto bytes=image.at(rva);
        return bytes.size()>=width ? bytes.first(std::min<std::size_t>(end-rva,bytes.size())) : Bytes{};
    }
    Name name(U32 rva) const {
        auto bytes=at(rva,2);
        if (bytes.empty()) return {};
        const auto *start=bytes.data();
        const auto flags=bytes.front();
        if (flags&~15u) return {};
        bytes=bytes.subspan(1);
        const auto text=string(bytes,Budget::name_bytes);
        if (!text || text->empty() || !printable(*text)) return {};
        if ((flags&2) && !string(bytes,Budget::name_bytes)) return {};
        const auto width=static_cast<U32>(bytes.data()-start);
        if ((flags&4) && (bytes.size()<4 || !scalar(rva+width,4))) return {};
        if (!scalar(rva,width)) return {};
        return {*text,(flags&is_embedded)!=0};
    }
    std::optional<Type> type(U32 rva) const {
        const auto bytes=at(rva,type_size);
        if (bytes.empty() || (rva&7) || !scalar(rva,24) || !scalar(rva+40,8)) return {};
        const auto size=field<U64>(bytes,0),ptr_bytes=field<U64>(bytes,8);
        const unsigned flags=bytes[20],align=bytes[21],kind=bytes[23]&kind_mask;
        if (!align || align>8 || (align&(align-1)) || (size&(align-1)) ||
            ptr_bytes>size || !kind || kind>26) return {};
        const auto off=field<U32>(bytes,40);
        if (!off || off>=end-first) return {};
        auto text=name(first+off).text;
        if (flags&extra_star) {
            if (!text.starts_with('*')) return {};
            text.remove_prefix(1);
        }
        if (text.empty()) return {};
        return Type{rva,size,align,kind,flags,text};
    }
    std::optional<GoStructType> structure(const Type &parent) {
        const auto header=at(parent.rva,struct_size);
        if (header.empty() || !scalar(parent.rva+64,16)) return {};
        const auto count=field<U64>(header,64);
        if (count!=field<U64>(header,72)) return {};
        if (!count) return GoStructType{parent.rva,parent.size,parent.name,0,{}};
        if (count>work) {work=0;return {};}
        work-=static_cast<unsigned>(count);
        const auto start=pointer(image,parent.rva+56);
        const auto expected=U64(parent.rva)+struct_size+((parent.flags&uncommon) ? uncommon_size : 0);
        if (!start || *start!=expected || *start>=end || count>(end-*start)/field_size) return {};
        const auto rows=at(*start,static_cast<unsigned>(count*field_size));
        if (rows.empty()) return {};
        GoStructType result{parent.rva,parent.size,parent.name,static_cast<unsigned>(count),{}};
        U64 previous_end=0;
        for (unsigned i=0;i<count;++i) {
            const auto row=*start+i*field_size;
            const auto next=pointer(image,row),field_type=pointer(image,row+8);
            if (!next || !field_type || !scalar(row+16,8)) return {};
            const auto field_name=name(*next);
            const auto value=type(*field_type);
            // Go 1.19+ stores the byte offset directly. Embedding is in the name.
            const auto offset=field<U64>(rows,i*field_size+16);
            if (field_name.text.empty() || !value || offset<previous_end || offset>parent.size ||
                value->size>parent.size-offset || offset%value->align || value->align>parent.align) return {};
            previous_end=offset+value->size;
            if (result.fields.size()<Budget::visible_fields)
                result.fields.push_back({row,offset,field_name.text,value->name,field_name.embedded});
        }
        return result;
    }
};

} // namespace

bool go_inline_buildinfo_header(Bytes bytes) {
    return bytes.size()>=16 && bytes[14]==8 && bytes[15]==2 && view(bytes.first(14))==build_magic;
}

std::optional<GoBuildInfo> read_go_buildinfo(const Image &image,bool full) {
    if (image.dump) return {};
    if (image.is_elf()) {
        const NativeSymbols::Section *section=nullptr;
        for (const auto &s:image.symbols->sections) {
            if (s.name!=".go.buildinfo") continue;
            if (section) return {};
            section=&s;
        }
        if (section) return scan_buildinfo(image,section->rva,section->size,full);
    }
    for (const auto &s:image.pe.sections) {
        if ((s.characteristics&0xe0000000u)!=0xc0000000u || !s.raw_size ||
            (!image.is_elf() && s.name!=".data")) continue;
        return scan_buildinfo(image,s.rva,std::min(s.file_bytes(image.bytes.size()),s.virtual_bytes()),full);
    }
    return {};
}

GoTypePreview read_go_types(const Image &image,const GoBuildInfo &build) {
    if (build.minor<19 || build.minor>26) return {"unsupported Go type layout"};
    const bool elf=image.is_elf();
    auto *symbols=elf ? image.symbols.get() : image.coff.get();
    if (!symbols || !symbols->has_go_section || !symbols->load(image).go_module)
        return {"Go module map unavailable"};
    const auto &module=*symbols->go_module;
    const auto layout=module_layout(build.minor,module.pcln_magic);
    if (!layout) return {"Go version and PC tables disagree"};
    if (module.size<layout->typelinks+24) return {"truncated Go module map"};
    const auto bytes=image.at(module.rva);
    const auto start=pointer(image,module.rva+layout->types);
    // etypes and the slice pointer must agree with the same module map.
    const auto stop=pointer(image,module.rva+layout->types+8);
    const auto links=pointer(image,module.rva+layout->typelinks);
    const auto count=field<U64>(bytes,layout->typelinks+8);
    if (count!=field<U64>(bytes,layout->typelinks+16) ||
        (elf && !elf_unrelocated(image,module.rva+layout->typelinks+8,16))) return {"invalid Go type links"};
    if (!count) return {};
    if (!start || !stop || !links || *start>=*stop || (*start&7) || (*links&3))
        return {"invalid Go type links"};
    const auto stored=[&](U32 rva,U32 size,std::string_view section) {
        if (image.at(rva).size()<size) return false;
        if (image.readonly_section(rva,size) || (elf && elf_relro(image,rva,size))) return true;
        // Internal-linker PIE can leave a data.rel.ro suffix writable
        // after page rounding. This view reports initial file metadata.
        return elf && std::ranges::any_of(symbols->sections,[&](const auto &s){
            return s.name==section && rva>=s.rva && rva-s.rva<s.size && size<=s.size-(rva-s.rva);
        });
    };
    const auto data=image.at(*links);
    if (count>UINT32_MAX/4 || count>data.size()/4) return {"unmapped Go type metadata"};
    const auto link_bytes=static_cast<U32>(count*4);
    if (!stored(*links,link_bytes,".data.rel.ro.typelink") ||
        !stored(*start,*stop-*start,".data.rel.ro") || (elf && !elf_unrelocated(image,*links,link_bytes)))
        return {"unmapped Go type metadata"};
    GoTypePreview result;
    result.link_count=count;
    TypeRecords types{image,*start,*stop};
    std::unordered_set<U32> seen;
    const auto n=std::min<U64>(count,Budget::type_links);
    bool invalid=false;
    for (unsigned i=0;i<n && types.work;++i) {
        const auto off=field<U32>(data,i*4);
        if (off>=*stop-*start) {invalid=true;continue;}
        auto type=types.type(*start+off);
        if (type && type->kind==kind_pointer) {
            if (type->size!=8 || type->align!=8 || types.at(type->rva,type_size+8).size()<type_size+8) {
                invalid=true;
                continue;
            }
            const auto elem=pointer(image,type->rva+type_size);
            type=elem ? types.type(*elem) : std::nullopt;
        }
        if (!type) {invalid=true;continue;}
        if (type->kind!=kind_struct || !(type->flags&named_type) || !seen.insert(type->rva).second) continue;
        if (auto row=types.structure(*type)) {
            ++result.structs;
            // Keep application records visible even when runtime types sort first.
            if (type->name.starts_with("main.") && result.types.size()==Budget::visible_types &&
                !result.types.back().name.starts_with("main.")) result.types.pop_back();
            if (result.types.size()<Budget::visible_types) {
                if (type->name.starts_with("main.")) {
                    const auto at=std::ranges::find_if(result.types,[](const auto &item){
                        return !item.name.starts_with("main.");
                    });
                    result.types.insert(at,std::move(*row));
                } else result.types.push_back(std::move(*row));
            }
        } else if (types.work) invalid=true;
    }
    if (count>n || !types.work) result.status="Go type scan budget exhausted";
    else if (invalid) result.status="incomplete Go type descriptors";
    return result;
}
} // namespace dfa::native
