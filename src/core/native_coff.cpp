#include "native_image.hpp"
#include <cstring>

namespace dfa::native {
namespace {
using Bytes=std::span<const std::uint8_t>;
using U32=std::uint32_t;

// IMAGE_FILE_HEADER is already verified by read_pe_layout. The external
// COFF records are unrelated to either the export directory or .pdata.
template<class T> T field(Bytes data,std::size_t offset) {
    T n;
    std::memcpy(&n,data.data()+offset,sizeof(n));
    return n;
}
struct Rows { Bytes symbols,tail; };
Rows rows(Bytes data,const PeInfo &layout) {
    if (!layout.valid || !layout.pe64 || layout.machine!=0x8664 || !layout.overlay_offset ||
        layout.sections.size()>256) return {};
    const auto header=data.subspan(field<U32>(data,0x3c),24);
    const auto offset=field<U32>(header,12),count=field<U32>(header,16);
    if (!count || count>(1u<<20) || offset<layout.overlay_offset || offset>data.size()) return {};
    const auto tail=data.subspan(offset);
    if (tail.size()<4 || count>(tail.size()-4)/18) return {};
    return {tail.first(count*18),tail.subspan(count*18)};
}

std::string_view spelling(Bytes symbol,Bytes strings,std::size_t &long_names) {
    std::string_view name;
    if (field<U32>(symbol,0)) {
        const auto raw=symbol.first(8);
        const auto end=std::find(raw.begin(),raw.end(),0);
        if (std::any_of(end,raw.end(),[](auto c){return c!=0;})) return {};
        name={reinterpret_cast<const char *>(raw.data()),static_cast<std::size_t>(end-raw.begin())};
    } else {
        const auto at=field<U32>(symbol,4);
        if (at<4 || at>=strings.size()) return {};
        const auto *start=reinterpret_cast<const char *>(strings.data()+at);
        const auto first=std::min<std::size_t>(257,strings.size()-at);
        const auto *end=static_cast<const char *>(std::memchr(start,0,first));
        if (!end) {
            const auto count=std::min({long_names,std::size_t{4096}-first,strings.size()-at-first});
            if (!count) return {};
            end=static_cast<const char *>(std::memchr(start+first,0,count));
            long_names-=end ? static_cast<std::size_t>(end-(start+first))+1 : count;
        }
        if (!end) return {};
        name={start,end};
    }
    constexpr std::string_view alphabet="_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ?$";
    if (name.empty() || alphabet.find(name.front())==alphabet.npos ||
        name.find_first_not_of("_abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ?$@.0123456789")!=name.npos) return {};
    return name;
}

bool function(Bytes record) {
    // IMAGE_SYM_DTYPE_FUNCTION with external or static storage. Untyped
    // labels, weak aliases, debug records and undefined symbols stay out.
    return field<std::uint16_t>(record,14)==0x20 && (record[16]==2 || record[16]==3) && record[17]<=1;
}

void read_names(const Image &image,NativeSymbols &table) {
    const auto [symbols,tail]=rows(image.bytes,image.pe);
    if (symbols.empty()) return;
    const auto size=field<U32>(tail,0);
    if (size<4 || size>tail.size()) return;
    const auto strings=tail.first(size);
    // Check the entire auxiliary chain before publishing even one name.
    // No symbol-sized allocation occurs for an oversized candidate set.
    U32 count=0;
    for (auto data=symbols;!data.empty();) {
        const auto stride=18u*(1+data[17]);
        if (stride>data.size() || (function(data) && ++count>(1u<<17))) return;
        data=data.subspan(stride);
    }
    std::size_t long_names=1u<<20;
    for (auto data=symbols;!data.empty();data=data.subspan(18u*(1+data[17]))) {
        const bool code=function(data);
        // CRT range sentinels are ordinary static/external zero data
        // symbols with short, exact COFF spellings and no aux records.
        const bool sentinel=!code && !data[17] && (data[16]==2 || data[16]==3) &&
            !field<std::uint16_t>(data,14) && data[0]=='_' && data[1]=='_' && data[2]=='x' &&
            pe_crt_sentinel(spelling(data,strings,long_names));
        if (!code && !sentinel) continue;
        const auto index=field<std::int16_t>(data,12);
        if (index<=0 || static_cast<std::size_t>(index)>image.pe.sections.size()) continue;
        const auto &section=image.pe.sections[index-1];
        if (code ? (section.characteristics&0x20000020u)!=0x20000020u :
                   (section.characteristics&0x20000040u)!=0x40u) continue;
        const auto value=field<U32>(data,8);
        if (value>=section.raw_size || (section.vsize && value>=section.vsize) ||
            section.rva>=image.pe.image_size || value>=image.pe.image_size-section.rva) continue;
        const auto rva=section.rva+value;
        const auto mapped=image.at(rva,code);
        if (mapped.empty() || static_cast<std::size_t>(mapped.data()-image.bytes.data())!=
                              std::uint64_t(section.raw_offset)+value) continue;
        const auto name=spelling(data,strings,long_names);
        if (sentinel) {
            if (!(rva%8) && mapped.size()>=8 && !field<std::uint64_t>(mapped,0)) {
                auto &rows=table.coff_crt_sentinels;
                const auto existing=std::ranges::find(rows,name,&NativeSymbols::NamedAddress::first);
                if (existing==rows.end()) rows.emplace_back(name,rva);
                else if (existing->second!=rva) existing->second=UINT32_MAX;
            }
        } else if (name.empty()) table.ambiguous_name(rva);
        else table.add_name(rva,name);
    }
}

bool entry(const Image &image,U32 rva) {
    const auto owner=image.runtime_piece(rva);
    return !owner || owner->entry==rva;
}
} // namespace

std::unique_ptr<NativeSymbols> load_coff(Bytes data,const PeInfo &layout) {
    // Do not fault in the symbol records or strings for address-only reads.
    const bool go=NativeSymbols::pe_go_header(data,layout);
    if (!go && rows(data,layout).symbols.empty()) return {};
    auto result=std::make_unique<NativeSymbols>(NativeSymbols::Format::Coff,
        [](const Image &image,NativeSymbols &table) {
            read_names(image,table);
            if (table.has_go_section) table.read_go(image);
        });
    result->has_go_section=go;
    return result;
}

std::optional<U32> Image::coff_rva(std::string_view name) const {
    if (!coff || name.empty() || name.size()>256) return {};
    const auto rva=coff->load(*this).resolve(name);
    return rva && entry(*this,*rva) ? rva : std::nullopt;
}

std::string Image::coff_label(U32 target,std::size_t limit) const {
    if (!coff || !export_aliases(target).empty()) return {};
    const auto name=coff->load(*this).label(target);
    if (name.empty() || name.size()>std::min<std::size_t>(limit,256) || !entry(*this,target)) return {};
    return (resolve(name)==target ? "" : "sym:")+std::string(name);
}
} // namespace dfa::native
