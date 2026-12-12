#pragma once
#include <cstdint>
#include <span>
#include <string>
#include <vector>

namespace dfa {
struct PeSection {
    std::string name;
    std::uint32_t rva = 0, vsize = 0;
    std::uint64_t raw_offset = 0;
    std::uint32_t raw_size = 0, characteristics = 0;
};
struct PeDirectoryInfo {
    bool present = false;
    std::uint32_t rva = 0, size = 0;
};
struct PeXrefDirectories { PeDirectoryInfo exports, tls, load_config, iat, delay_imports, relocations; };
struct PeInfo {
    bool valid = false, pe64 = false;
    std::uint16_t machine = 0, subsystem = 0;
    std::uint32_t entry_rva = 0, image_size = 0, headers_size = 0;
    std::uint64_t image_base = 0, overlay_offset = 0, overlay_size = 0;
    std::vector<PeSection> sections;
    PeDirectoryInfo exception;
    std::string error;
};
PeInfo read_pe_layout(std::span<const std::uint8_t> data, PeDirectoryInfo *imports = nullptr,
                      PeXrefDirectories *xref = nullptr);
} // namespace dfa
