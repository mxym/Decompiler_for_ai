#include "native_image.hpp"
#include <cstring>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using U64=std::uint64_t;
using Bytes=std::span<const std::uint8_t>;
using Section=NativeSymbols::Section;
constexpr U32 Go118=0xfffffff0, Go120=0xfffffff1;

template<class T> T field(Bytes data,std::size_t at) {
    T value;
    std::memcpy(&value,data.data()+at,sizeof(value));
    return value;
}

struct Table {
    Bytes header,strings,pcs,functions;
    U32 count=0,width=0;
    U32 start(U32 i) const { return field<U32>(functions,8*i); }
    U32 offset(U32 i) const { return field<U32>(functions,8*i+4); }

    bool setup(Bytes data,NativeSymbols &symbols) {
        if (data.size()<72 || field<U32>(data,4)!=0x08010000) return false;
        const auto version=field<U32>(data,0);
        if (version!=Go118 && version!=Go120) return false;
        width=version==Go118 ? 40 : 44;
        const auto total=field<U64>(data,8);
        if (total>(1u<<18)) { symbols.mark_limited(); return false; }
        count=static_cast<U32>(total);
        const auto names=field<U64>(data,32),cutab=field<U64>(data,40),files=field<U64>(data,48);
        const auto prog=field<U64>(data,56),func=field<U64>(data,64);
        if (!count || names<72 || names>=cutab || cutab>files || files>prog || prog>=func ||
            func>=data.size() || (func&3) || 8*count+4>data.size()-func) return false;
        header=data.first(72);
        strings=data.subspan(names,cutab-names);
        pcs=data.subspan(prog,func-prog);
        functions=data.subspan(func);
        if (pcs.front() || offset(0)<8*count+4) return false;
        // Verify every function index entry against the corresponding
        // _func record and both of its variable-length tails.
        for (U32 i=0;i<count;++i) {
            const auto at=offset(i);
            const auto end=i+1<count ? offset(i+1) : static_cast<U32>(functions.size());
            if (start(i)>=start(i+1) || (at&3) || at>end || end>functions.size() || end-at<width) return false;
            const auto fn=functions.subspan(at,end-at);
            const auto extra=U64(field<U32>(fn,28))+fn[width-1];
            if (field<U32>(fn,0)!=start(i) || extra>(fn.size()-width)/4) return false;
        }
        return true;
    }

    std::string_view name(U32 i) const {
        const auto pos=field<U32>(functions,offset(i)+4);
        if (pos>=strings.size() || (pos && strings[pos-1])) return {};
        const auto *p=reinterpret_cast<const char *>(strings.data()+pos);
        const auto *end=static_cast<const char *>(std::memchr(p,0,std::min<std::size_t>(4096,strings.size()-pos)));
        return end ? std::string_view(p,end) : std::string_view{};
    }

    // A module may share .text with C code. In newer versions pcHeader
    // no longer stores textStart. Require the module's pointers to all
    // five subtables, its function count and both PC limits to agree.
    std::optional<U32> text(const Image &image,const Section &code,const Section &pcln,Bytes modules) const {
        const auto va=image.pe.image_base+pcln.rva;
        std::optional<U32> found;
        for (;modules.size()>=192;modules=modules.subspan(8)) {
            if (field<U64>(modules,0)!=va) continue;
            bool match=true;
            for (unsigned i=0;i<5;++i)
                if (field<U64>(modules,8+24*i)!=va+field<U64>(header,32+8*i)) match=false;
            if (!match || field<U64>(modules,128)!=field<U64>(modules,104) ||
                field<U64>(modules,136)!=count+1 || field<U64>(modules,144)!=count+1) continue;
            const auto base=field<U64>(modules,176),end=field<U64>(modules,184);
            const auto pc=field<U64>(header,24);
            const auto rva=image.from_va(base);
            if (found || !rva || (pc && pc!=base) || *rva<code.rva || end<=base ||
                end>image.pe.image_base+code.rva+code.size || start(count)>end-base ||
                field<U64>(modules,160)!=base+start(0) || field<U64>(modules,168)!=base+start(count)) return {};
            found=rva;
        }
        return found;
    }
};

bool varint(Bytes &data,U32 &value) {
    value=0;
    for (unsigned shift=0;shift<=28 && !data.empty();shift+=7) {
        const auto byte=data.front();
        data=data.subspan(1);
        if ((shift==28 && byte>15) || (shift && !byte)) return false;
        value|=U32(byte&127)<<shift;
        if (!(byte&128)) return true;
    }
    return false;
}

// The compiler closes each PC-value program with a final PC delta and
// a zero marker. The next entry bounds the scan but does not give a size.
U32 extent(Bytes programs,U32 at,U32 limit,U32 &budget) {
    if (!at || at>=programs.size() || programs[at-1]) return 0;
    auto data=programs.subspan(at);
    U32 length=0;
    while (budget) {
        --budget;
        U32 value,step;
        if (!varint(data,value)) return 0;
        if (!value && length) return length;
        if (!varint(data,step) || !step || step>limit-length) return 0;
        length+=step;
    }
    return 0;
}
} // namespace

bool NativeSymbols::go_name(std::string_view name) {
    constexpr std::string_view plain="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_";
    if (name.empty() || name.size()>256 || name.front()=='/' || name.back()=='.' ||
        name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_./-()*")!=name.npos)
        return false;
    // Permit an explicit pointer receiver, never arbitrary punctuation
    // in a call expression. Generic placeholders are not unique names.
    if (const auto pos=name.find_first_of("()*");pos!=name.npos) {
        const auto end=name.find(").",pos);
        if (!pos || name[pos-1]!='.' || !name.substr(pos).starts_with("(*") ||
            end==name.npos || end<=pos+2 || name.substr(pos+2,end-pos-2).find_first_not_of(plain)!=name.npos ||
            name.find_first_of("()*",end+1)!=name.npos) return false;
    }
    const auto part=name.substr(name.rfind('/')+1);
    return !part.empty() && part.front()!='.' && part.find('.')!=part.npos;
}

void NativeSymbols::read_go(const Image &image) {
    const Section *code=nullptr,*pcln=nullptr,*module=nullptr,*data=nullptr;
    for (const auto &section:sections) {
        const auto name=section.name;
        auto **slot=name==".text" ? &code :
            (name==".gopclntab" || name==".data.rel.ro.gopclntab") ? &pcln :
            name==".go.module" ? &module : name==".noptrdata" ? &data : nullptr;
        if (!slot) continue;
        if (*slot) return;
        *slot=&section;
    }
    if (!module) module=data;
    if (!code || !pcln || !module || (module->rva&7) ||
        image.at(code->rva,true).size()<code->size ||
        !image.at(pcln->rva,true).empty() || !image.at(module->rva,true).empty()) return;
    if (module->size>(4u<<20) || pcln->size>(128u<<20)) { mark_limited(); return; }
    const auto directory=image.at(pcln->rva),metadata=image.at(module->rva);
    if (directory.size()<pcln->size || metadata.size()<module->size) return;
    Table table;
    if (!table.setup(directory.first(pcln->size),*this)) return;
    const auto base=table.text(image,*code,*pcln,metadata.first(module->size));
    if (!base) return;

    // Validate all ranges before publishing names. A budget cut must
    // never make a repeated spelling appear unique.
    std::vector<U32> lengths(table.count);
    U32 budget=1u<<23;
    for (U32 i=0;i<table.count;++i) {
        const auto fn=table.functions.subspan(table.offset(i));
        const auto stack=field<U32>(fn,16),file=field<U32>(fn,20),line=field<U32>(fn,24);
        if (!stack || !file || !line || (stack==file && stack==line)) continue;
        const auto limit=table.start(i+1)-table.start(i);
        const auto n=extent(table.pcs,stack,limit,budget);
        if (n && n==extent(table.pcs,file,limit,budget) && n==extent(table.pcs,line,limit,budget) &&
            !table.name(i).empty()) lengths[i]=n;
        if (!budget) { mark_limited(); return; }
    }
    // Prefer full ELF spellings, including any ABI suffix. Go runtime
    // names may be shared between an ordinary body and its ABI0 wrapper.
    std::vector<U32> named;
    for (const auto &row:names) named.push_back(row.second);
    std::sort(named.begin(),named.end());
    for (U32 i=0;i<table.count;++i) {
        if (!lengths[i]) continue;
        const auto rva=*base+table.start(i);
        const auto name=table.name(i);
        const bool label=go_name(name) && !std::binary_search(named.begin(),named.end(),rva);
        add_function(rva,lengths[i],label ? name : std::string_view{});
        go_ranges.emplace_back(rva,rva+lengths[i]);
    }
}

bool NativeSymbols::go_code(U32 rva) const {
    const auto range=function(rva);
    return range && std::binary_search(go_ranges.begin(),go_ranges.end(),*range);
}
} // namespace dfa::native
