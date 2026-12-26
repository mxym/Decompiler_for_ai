#pragma once
#include "dfa/pe.hpp"
#include <filesystem>

namespace dfa {
struct DumpRange {
    std::uint32_t rva, size;
    std::uint64_t offset;
};
struct DumpModule {
    std::string name;
    std::uint64_t base = 0, captured = 0;
    std::uint32_t size = 0, index = 0, total = 0;
    std::vector<DumpRange> ranges;
};
inline bool minidump_file(std::span<const std::uint8_t> data) {
    return data.size() >= 4 && data[0]=='M' && data[1]=='D' && data[2]=='M' && data[3]=='P';
}
// Select by basename or load address. With no selector use the first
// recorded image. Range offsets always refer to the original dump file.
DumpModule read_dump_module(std::span<const std::uint8_t> data, std::string_view selector = {});
PeInfo read_dump_layout(std::span<const std::uint8_t> data, const DumpModule &module,
                        PeDirectoryInfo *imports = nullptr, PeXrefDirectories *xref = nullptr);
// Write only the selected module and its captured ranges. The destination
// is created exclusively. These two-stream snapshots carry no thread data.
void write_dump_module(const std::filesystem::path &path,std::span<const std::uint8_t> data,const DumpModule &module);
#ifdef _WIN32
// Opt-in diagnostic hook for the calling executable at a safe point.
void capture_current_image(const std::filesystem::path &path);
#endif
} // namespace dfa
