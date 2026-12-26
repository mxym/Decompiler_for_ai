// The test process deliberately changes a zero-initialized global before capture.
#include "dfa/minidump.hpp"
#include "dfa/mapped_file.hpp"
#include <array>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <windows.h>

namespace {
std::array<char,512> caption;
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    const auto path=std::filesystem::absolute(argv[1]);
    if (std::filesystem::exists(path)) return 3;
    std::snprintf(caption.data(),caption.size(),"April ledger %d",argc+125);
    dfa::capture_current_image(path);
    bool captured=false;
    {
        dfa::MappedFile file(path);
        if (!file.valid()) return 4;
        const auto m=dfa::read_dump_module(file.bytes());
        const auto pe=dfa::read_dump_layout(file.bytes(),m);
        const auto base=reinterpret_cast<std::uintptr_t>(GetModuleHandleW(nullptr));
        const auto place=reinterpret_cast<std::uintptr_t>(caption.data())-base;
        if (!pe.valid || m.base!=base || m.total!=1 || place>=m.size) return 5;
        // Change the live value. The stored bytes must reflect the earlier state.
        caption[0]='?';
        constexpr char expected[]="April ledger 127";
        for (const auto &s:pe.sections) {
            if (place<s.rva || place-s.rva+sizeof(expected)>s.raw_size) continue;
            const auto source=file.bytes().data()+s.raw_offset+(place-s.rva);
            captured=std::memcmp(source,expected,sizeof(expected))==0;
        }
    }
    if (!std::filesystem::remove(path) || !captured) return 6;
    std::cout << "[PASS] current executable snapshot\n";
    return 0;
}
