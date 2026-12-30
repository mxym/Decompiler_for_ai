#include "lifecycle_roots.hpp"
#include "native_image.hpp"
#include "native_xref_request.hpp"
#include <cstring>
#include <tuple>

namespace dfa::native {
namespace {
using Source=LifecycleSource;
using Bytes=std::span<const std::uint8_t>;
constexpr struct { std::string_view begin,end; Source source; } crt_ranges[]={
    {"__xi_a","__xi_z",Source::PeCrtXi},{"__xc_a","__xc_z",Source::PeCrtXc},
    {"__xp_a","__xp_z",Source::PeCrtXp},{"__xt_a","__xt_z",Source::PeCrtXt}
};

std::uint64_t address(const std::uint8_t *bytes) {
    std::uint64_t value;
    std::memcpy(&value,bytes,sizeof(value));
    return value;
}

class PeRoots {
public:
    const Image &image;
    LifecycleRoots &out;

    bool tls() const {
        const auto &dir=image.xref_dirs.tls;
        if (!dir.rva && !dir.size) return true;
        const auto header=image.at(dir.rva);
        if (dir.size<40 || header.size()<40) return false;
        const auto va=address(header.data()+24);
        if (!va) return true;
        const auto slot=image.from_va(va);
        return slot && *slot && table(*slot,image.at(*slot),Source::PeTls,true);
    }

    bool crt() const {
        constexpr std::pair<std::string_view,Source> prefixes[]={
            {".CRT$XI",Source::PeCrtXi},{".CRT$XC",Source::PeCrtXc},
            {".CRT$XP",Source::PeCrtXp},{".CRT$XT",Source::PeCrtXt}
        };
        bool complete=true;
        bool merged=false;
        for (const auto &section:image.pe.sections) {
            merged|=section.name==".CRT";
            for (const auto &[prefix,source]:prefixes) {
                if (!section.name.starts_with(prefix)) continue;
                const auto size=section.vsize ? section.vsize : section.raw_size;
                const auto view=image.at(section.rva);
                if ((section.characteristics&0x20000000u) || view.size()<size ||
                    !table(section.rva,view.first(size),source)) complete=false;
            }
        }
        // Linkers can merge contributions into .CRT or .rdata. Only
        // matching COFF sentinels inside the same data span establish a range.
        if (!image.coff) return complete && !merged;
        const auto &sentinels=image.coff->load(image).coff_crt_sentinels;
        const auto find=[&](std::string_view name) -> std::optional<std::uint32_t> {
            const auto it=std::ranges::find(sentinels,name,&NativeSymbols::NamedAddress::first);
            if (it==sentinels.end()) return {};
            if (it->second!=UINT32_MAX) return it->second;
            complete=false;
            return {};
        };
        for (const auto &[begin,end,source]:crt_ranges) {
            const auto first=find(begin),last=find(end);
            if (!first && !last) continue;
            if (!first || !last || *last<=*first || *first%8 || *last%8 ||
                !image.at(*first,true).empty()) { complete=false; continue; }
            const auto size=*last-*first;
            const auto view=image.at(*first);
            if (view.size()<std::uint64_t(size)+8 || address(view.data()) ||
                address(view.data()+size) || !table(*first,view.first(size),source)) complete=false;
        }
        return complete && (!merged || !sentinels.empty());
    }

private:
    // An 8 MiB callback table is larger than normal platform metadata.
    // Report an incomplete scan if that many 8-byte slots are insufficient.
    static constexpr std::size_t max_slots=(8u<<20)/8;

    bool table(std::uint32_t first,Bytes bytes,Source source,bool terminated=false) const {
        if (first%8) return false;
        bool complete=terminated || (!(bytes.size()%8) && bytes.size()/8<=max_slots);
        const auto count=std::min(bytes.size()/8,max_slots);
        for (std::size_t i=0;i<count;++i) {
            if (!(i&255)) xref::Request::check();
            const auto va=address(bytes.data()+8*i);
            if (!va) {
                if (terminated) return complete;
                continue;
            }
            const auto target=image.from_va(va);
            if (!target || image.at(*target,true).empty()) { complete=false; continue; }
            out.entries.push_back({*target,source,static_cast<std::uint32_t>(first+8*i)});
        }
        return !terminated && complete;
    }
};

LifecycleRoots collect(const Image &image) {
    if (!image.pe.valid || image.is_macho()) return {};
    LifecycleRoots result;
    if (image.is_elf()) {
        result=elf_lifecycle_roots(image);
        const auto &symbols=image.symbols->load(image);
        for (auto rva:symbols.elf_ifuncs) result.entries.push_back({rva,Source::ElfIfunc,{}});
        result.complete&=!symbols.elf_names_limited();
    } else {
        const PeRoots reader{image,result};
        result.tls_complete=reader.tls();
        result.crt_complete=reader.crt();
        result.complete=result.crt_complete && result.tls_complete;
    }
    const auto key=[](const LifecycleRoot &r){return std::tuple{r.rva,r.source,r.slot};};
    std::ranges::sort(result.entries,{},key);
    const auto duplicates=std::ranges::unique(result.entries,[&](const auto &a,const auto &b){return key(a)==key(b);});
    result.entries.erase(duplicates.begin(),duplicates.end());
    return result;
}
} // namespace

bool pe_crt_sentinel(std::string_view name) {
    return std::ranges::any_of(crt_ranges,[name](const auto &range){return name==range.begin || name==range.end;});
}

std::string_view lifecycle_source_name(LifecycleSource source) {
    switch (source) {
    case Source::PeTls: return "pe.tls_callback";
    case Source::PeCrtXi: return "pe.crt_xi";
    case Source::PeCrtXc: return "pe.crt_xc";
    case Source::PeCrtXp: return "pe.crt_xp";
    case Source::PeCrtXt: return "pe.crt_xt";
    case Source::ElfIfunc: return "elf.ifunc";
    case Source::ElfIrelative: return "elf.irelative";
    case Source::ElfPreinitArray: return "elf.preinit_array";
    case Source::ElfInit: return "elf.init";
    case Source::ElfInitArray: return "elf.init_array";
    case Source::ElfFini: return "elf.fini";
    case Source::ElfFiniArray: return "elf.fini_array";
    }
    return {};
}

const LifecycleRoots &lifecycle_roots(const Image &image) {
    std::call_once(image.lifecycle_once,[&]{image.lifecycle=collect(image);});
    return image.lifecycle;
}
} // namespace dfa::native
