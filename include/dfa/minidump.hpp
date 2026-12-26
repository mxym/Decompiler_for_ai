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
    // Only for adjacent RVAs stored in disjoint file ranges. Index by
    // range so a long fragmented run takes linear time across all pages.
    std::vector<std::uint32_t> continued_to;
};
inline bool minidump_file(std::span<const std::uint8_t> data) {
    return data.size() >= 4 && data[0]=='M' && data[1]=='D' && data[2]=='M' && data[3]=='P';
}
struct DumpModulePage {
    std::uint32_t total = 0;
    std::vector<DumpModule> entries;
};
// Read just the module table. Skipped entries and memory payloads are not examined.
DumpModulePage dump_module_page(std::span<const std::uint8_t> data,std::uint32_t skip,std::uint32_t limit);
// An explicit module wins. A one-shot query can also identify the module
// by the VA of its first operand. The returned view borrows its arguments.
std::string_view dump_query_selector(std::span<const std::uint8_t> data,std::string_view module,
                                     std::string_view location);
// Select by basename, load address or va:ADDRESS. With no selector use the first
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
