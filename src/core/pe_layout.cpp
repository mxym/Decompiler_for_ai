#include "dfa/pe.hpp"
#include <algorithm>
#include <array>
#include <cstring>

namespace dfa {
namespace {
template<class T> T word(const std::uint8_t *p) {
    T out;
    std::memcpy(&out, p, sizeof(out));
    return out;
}
}
PeInfo read_pe_layout(std::span<const std::uint8_t> data, PeDirectoryInfo *imports, PeXrefDirectories *xref) {
    PeInfo pe;
    if (data.size() < 64 || data[0] != 'M' || data[1] != 'Z') { pe.error = "invalid DOS header"; return pe; }
    const std::size_t at = word<std::uint32_t>(data.data() + 0x3c);
    if (at > data.size() || data.size() - at < 24 || std::memcmp(data.data() + at, "PE\0\0", 4)) {
        pe.error = "invalid PE header";
        return pe;
    }
    const auto *coff = data.data() + at;
    pe.machine = word<std::uint16_t>(coff + 4);
    const auto sections = word<std::uint16_t>(coff + 6), optional_size = word<std::uint16_t>(coff + 20);
    const auto opt = at + 24;
    if (optional_size < 2 || optional_size > data.size() - opt) { pe.error = "truncated optional header"; return pe; }
    const auto *h = data.data() + opt;
    const auto magic = word<std::uint16_t>(h);
    pe.pe64 = magic == 0x20b;
    const unsigned dir_offset = pe.pe64 ? 112 : 96;
    if ((!pe.pe64 && magic != 0x10b) || optional_size < dir_offset) { pe.error = "invalid optional header"; return pe; }
    pe.entry_rva = word<std::uint32_t>(h + 16);
    pe.subsystem = word<std::uint16_t>(h + 68);
    pe.image_base = pe.pe64 ? word<std::uint64_t>(h + 24) : word<std::uint32_t>(h + 28);
    pe.image_size = word<std::uint32_t>(h + 56);
    pe.headers_size = word<std::uint32_t>(h + 60);
    const auto first = opt + optional_size;
    if (sections > (data.size() - first) / 40) { pe.error = "truncated section table"; return pe; }
    std::uint64_t raw_end = pe.headers_size;
    pe.sections.reserve(sections);
    for (unsigned i = 0; i < sections; ++i) {
        const auto *s = data.data() + first + i * 40;
        const auto *name = reinterpret_cast<const char *>(s);
        auto &sec = pe.sections.emplace_back();
        sec.name.assign(name, std::find(name, name + 8, '\0'));
        sec.vsize = word<std::uint32_t>(s + 8);
        sec.rva = word<std::uint32_t>(s + 12);
        sec.raw_size = word<std::uint32_t>(s + 16);
        sec.raw_offset = word<std::uint32_t>(s + 20);
        sec.characteristics = word<std::uint32_t>(s + 36);
        raw_end = std::max(raw_end, std::uint64_t(sec.raw_offset) + sec.raw_size);
    }
    if (raw_end < data.size()) { pe.overlay_offset = raw_end; pe.overlay_size = data.size() - raw_end; }
    const auto count = std::min<std::uint32_t>(word<std::uint32_t>(h + dir_offset - 4), (optional_size - dir_offset) / 8);
    auto dir = [&](unsigned i) -> PeDirectoryInfo {
        if (i >= count) return {};
        const auto *p = h + dir_offset + i * 8;
        const auto rva = word<std::uint32_t>(p), size = word<std::uint32_t>(p + 4);
        return {rva != 0 && size != 0, rva, size};
    };
    pe.exception = dir(3);
    if (imports) *imports = dir(1);
    if (xref) *xref = {dir(0), dir(9), dir(10), dir(12), dir(13), dir(5)};
    pe.valid = true;
    return pe;
}
} // namespace dfa
