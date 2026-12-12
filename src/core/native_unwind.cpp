#include "native_unwind.hpp"
#include "native_image.hpp"
#include <cstring>

namespace dfa::native {
namespace {
using Bytes=std::span<const std::uint8_t>;
using U16=std::uint16_t;
using U32=std::uint32_t;
using U64=std::uint64_t;
template<class T> T field(Bytes record,std::size_t offset) {
    T value;
    std::memcpy(&value,record.data()+offset,sizeof(value));
    return value;
}
Bytes rows(Bytes section,U32 offset,U32 count,unsigned stride) {
    if (offset>section.size() || count>(section.size()-offset)/stride) return {};
    return section.subspan(offset,std::size_t(count)*stride);
}

// GNU and Clang C++ often give a cleanup its own sized FDE. A zPLR CIE
// names the personality indirectly and supplies the LSDA and PC encodings.
// Validate both PC-relative references without chasing the pointer or
// treating exception handlers as normal control-flow edges.
bool elf_augmentation(const Image &image,Bytes cie,Bytes fde,std::int64_t pc,U32 back) {
    if (!image.is_elf() || cie.size()<25 || fde.size()<21 ||
        std::memcmp(cie.data()+8,"\x01zPLR\0\x01\x78\x10\x07\x9b",11) ||
        cie[23]!=0x1b || cie[24]!=0x1b || fde[16]!=4) return false;
    const auto base=pc+4-back;
    const auto mapped=[&](std::int64_t at,std::int32_t displacement,unsigned width) {
        const auto target=at+displacement;
        return displacement && target>=0 && target<image.pe.image_size &&
               (target+width<=base || target>=pc+std::int64_t(fde.size())) &&
               image.at(static_cast<U32>(target)).size()>=width;
    };
    return mapped(base+19,field<std::int32_t>(cie,19),8) && mapped(pc+17,field<std::int32_t>(fde,17),4);
}
} // namespace

void add_indexed_frame(const Image &image,NativeSymbols &table,Bytes records,U32 frame,U32 offset,U32 start) {
    if (offset>records.size() || records.size()-offset<17) return;
    const auto record=records.subspan(offset);
    const auto length=field<U32>(record,0),back=field<U32>(record,4);
    if (length<13 || length>record.size()-4 || back<21 || back>offset+4) return;
    const auto cie=records.subspan(offset+4-back,back-4);
    const auto cie_length=field<U32>(cie,0);
    // DWARF32 CIE v1, factors 1/-8, RIP return address. For zR the
    // FDE has an empty augmentation. zPLR uses an additional LSDA.
    if (cie_length<13 || cie_length>cie.size()-4 || field<U32>(cie,4)!=0) return;
    const auto pc=std::int64_t(frame)+offset;
    const auto displacement=std::int64_t(start)-pc-8;
    const bool simple=!std::memcmp(cie.data()+8,"\x01zR\0\x01\x78\x10\x01",8);
    U64 size;
    if (simple && cie[16]==0x10) {
        if (length<21 || record[24] || field<std::int64_t>(record,8)!=displacement) return;
        size=field<U64>(record,16);
    } else {
        if (simple) {
            if (cie[16]!=0x1b || record[16]) return;
        } else if (!elf_augmentation(image,cie.first(std::size_t(cie_length)+4),
                                     record.first(std::size_t(length)+4),pc,back)) return;
        if (field<std::int32_t>(record,8)!=displacement) return;
        const auto span=field<std::int32_t>(record,12);
        if (span<=0) return;
        size=static_cast<U32>(span);
    }
    if (size && size<=image.at(start,true).size()) table.add_function(start,static_cast<U32>(size),{});
}

// Compact unwind pages can merge functions that share the same stack
// layout. Only an explicit DWARF reference can corroborate a sized FDE.
void read_macho_frames(const Image &image,NativeSymbols &table) {
    Bytes info,records;
    U32 frame=0;
    for (const auto &section:table.sections) {
        if (section.name!="__unwind_info" && section.name!="__eh_frame") continue;
        const auto bytes=image.at(section.rva);
        if (!section.size || section.size>bytes.size()) return;
        auto &target=section.name=="__unwind_info" ? info : records;
        if (!target.empty()) return;
        target=bytes.first(section.size);
        if (section.name=="__eh_frame") frame=section.rva;
    }
    if (records.empty() || info.size()<28 || field<U32>(info,0)!=1) return;
    const auto common_count=field<U32>(info,8);
    const auto common=rows(info,field<U32>(info,4),common_count,4);
    const auto index=rows(info,field<U32>(info,20),field<U32>(info,24),12);
    if (common_count>256 || (common_count && common.empty()) || index.size()<24 ||
        field<U32>(index,index.size()-8)) return;
    U32 budget=1u<<20;
    if (index.size()/12>budget) { table.mark_limited(); return; }
    for (std::size_t pos=0;pos+12<index.size();pos+=12) {
        const auto base=field<U32>(index,pos),end=field<U32>(index,pos+12);
        const auto page_at=field<U32>(index,pos+4);
        if (base>=end || page_at<28 || page_at>info.size() || info.size()-page_at<8) return;
        const auto page=info.subspan(page_at,std::min<std::size_t>(4096,info.size()-page_at));
        const auto kind=field<U32>(page,0),offset=U32(field<U16>(page,4)),count=U32(field<U16>(page,6));
        if (kind!=2 && kind!=3) continue;
        const auto stride=kind==2 ? 8u : 4u;
        const auto entries=rows(page,offset,count,stride);
        if (entries.empty() || offset<(kind==2 ? 8u : 12u)) continue;
        Bytes local;
        if (kind==3) {
            const auto n=field<U16>(page,10);
            local=rows(page,field<U16>(page,8),n,4);
            if (common_count+n>256 || (n && local.empty())) continue;
        }
        if (count>budget) { table.mark_limited(); return; }
        budget-=count;
        U32 previous=0;
        for (U32 i=0;i<count;++i) {
            const auto word=field<U32>(entries,stride*i);
            const auto pc=kind==2 ? word : U64(base)+(word&0xffffff);
            if ((i ? pc<=previous : pc!=base) || pc>=end) break;
            previous=static_cast<U32>(pc);
            U32 encoding;
            if (kind==2) encoding=field<U32>(entries,stride*i+4);
            else {
                const auto id=word>>24;
                if (id<common_count) encoding=field<U32>(common,4*id);
                else if (id-common_count<local.size()/4) encoding=field<U32>(local,4*(id-common_count));
                else continue;
            }
            // UNWIND_X86_64_MODE_DWARF, without personality/LSDA or
            // a continuation flag. The low 24 bits name the FDE.
            if ((encoding&0xff000000)==0x04000000)
                add_indexed_frame(image,table,records,frame,encoding&0xffffff,previous);
        }
    }
}
} // namespace dfa::native
