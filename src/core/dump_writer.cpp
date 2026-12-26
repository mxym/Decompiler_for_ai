#include "dfa/minidump.hpp"
#include "dfa/path_utf8.hpp"
#include "exclusive_file.hpp"
#include <algorithm>
#include <cstring>
#include <stdexcept>
#ifdef _WIN32
#include <psapi.h>
#endif

namespace dfa {
namespace {
using U32=std::uint32_t;
using U64=std::uint64_t;

// A ModuleListStream with a single basename, followed by a Memory64ListStream.
// The selected memory runs follow in increasing RVA order without hole padding.
std::vector<std::uint8_t> make_directory(const DumpModule &module,std::size_t source_size) {
    const auto name=path_from_utf8(module.name).filename().u16string();
    if (name.size()>1024 || !module.size || module.base>UINT64_MAX-module.size ||
        module.ranges.empty() || module.ranges.size()>1048576)
        throw std::runtime_error("invalid or empty snapshot module");
    const U32 count=static_cast<U32>(module.ranges.size());
    constexpr U32 module_at=32+2*12, name_at=module_at+4+108;
    const auto name_bytes=static_cast<U32>(name.size()*2);
    const U32 memory_at=(name_at+4+name_bytes+2+7)&~7u;
    const U32 memory_size=16+16*count;
    std::vector<std::uint8_t> bytes(memory_at+memory_size);
    auto put=[&](U32 pos,auto value) { std::memcpy(bytes.data()+pos,&value,sizeof(value)); };
    put(0,0x504d444du);
    put(4,0xa793u);
    put(8,2u);
    put(12,32u);
    put(32,4u);
    put(36,name_at-module_at);
    put(40,module_at);
    put(44,9u);
    put(48,memory_size);
    put(52,memory_at);
    put(module_at,1u);
    put(module_at+4,module.base);
    put(module_at+12,module.size);
    put(module_at+24,name_at);
    put(name_at,name_bytes);
    std::memcpy(bytes.data()+name_at+4,name.data(),name_bytes);
    put(memory_at,U64(count));
    put(memory_at+8,U64(bytes.size()));
    U32 previous=0;
    for (U32 i=0;i<count;++i) {
        const auto &r=module.ranges[i];
        if (!r.size || r.rva<previous || r.rva>module.size || r.size>module.size-r.rva ||
            r.offset>source_size || r.size>source_size-r.offset)
            throw std::runtime_error("invalid snapshot range");
        previous=r.rva+r.size;
        put(memory_at+16+16*i,module.base+r.rva);
        put(memory_at+24+16*i,U64(r.size));
    }
    return bytes;
}
} // namespace

void write_dump_module(const std::filesystem::path &path,std::span<const std::uint8_t> data,const DumpModule &module) {
    const auto directory=make_directory(module,data.size());
    auto *file=create_exclusive_file(path);
    if (!file) throw std::runtime_error("cannot create snapshot file (use a new path)");
    bool ok=std::fwrite(directory.data(),1,directory.size(),file)==directory.size();
    for (const auto &r:module.ranges) {
        if (!ok) break;
        ok=std::fwrite(data.data()+r.offset,1,r.size,file)==r.size;
    }
    if (std::fclose(file)!=0 || !ok) {
        std::error_code ignored;
        std::filesystem::remove(path,ignored);
        throw std::runtime_error("could not write the complete snapshot");
    }
}

#ifdef _WIN32
void capture_current_image(const std::filesystem::path &path) {
    const auto self=GetModuleHandleW(nullptr);
    MODULEINFO info{};
    if (!self || !GetModuleInformation(GetCurrentProcess(),self,&info,sizeof(info)) || !info.SizeOfImage)
        throw std::runtime_error("cannot identify current executable");
    std::wstring name(32768,L'\0');
    const auto n=GetModuleFileNameW(self,name.data(),static_cast<DWORD>(name.size()));
    if (!n || n>=name.size()) throw std::runtime_error("cannot get current executable name");
    name.resize(n);
    DumpModule module;
    module.base=reinterpret_cast<std::uintptr_t>(info.lpBaseOfDll);
    module.size=info.SizeOfImage;
    module.name=path_utf8(std::filesystem::path(name).filename());
    const auto *data=static_cast<const std::uint8_t *>(info.lpBaseOfDll);
    constexpr DWORD readable=PAGE_READONLY|PAGE_READWRITE|PAGE_WRITECOPY|
        PAGE_EXECUTE_READ|PAGE_EXECUTE_READWRITE|PAGE_EXECUTE_WRITECOPY;
    for (U32 pos=0;pos<module.size;) {
        MEMORY_BASIC_INFORMATION region{};
        if (!VirtualQuery(data+pos,&region,sizeof(region)) || !region.RegionSize ||
            region.BaseAddress!=data+pos || region.AllocationBase!=info.lpBaseOfDll)
            throw std::runtime_error("current executable mapping changed");
        const auto size=static_cast<U32>(std::min<std::size_t>(region.RegionSize,module.size-pos));
        if (region.State==MEM_COMMIT && region.Type==MEM_IMAGE &&
            (region.Protect&readable) && !(region.Protect&PAGE_GUARD)) {
            auto &runs=module.ranges;
            if (!runs.empty() && runs.back().rva+runs.back().size==pos) runs.back().size+=size;
            else runs.push_back({pos,size,pos});
        }
        pos+=size;
    }
    write_dump_module(path,{data,module.size},module);
}
#endif
} // namespace dfa
