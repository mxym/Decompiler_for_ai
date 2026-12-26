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
        // A missing raw pointer cannot map the DOS header at a nonzero RVA.
        // Preserve the virtual range for e.g. references into zero-fill data.
        if (sec.rva && sec.raw_size && !sec.raw_offset) {
            sec.missing_raw_pointer = true;
            if (!sec.vsize) sec.vsize = sec.raw_size;
            sec.raw_size = 0;
        }
        if (sec.raw_size) raw_end = std::max(raw_end, sec.raw_offset + sec.raw_size);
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
    pe.debug = dir(6);
    if (imports) *imports = dir(1);
    if (xref) *xref = {dir(0), dir(9), dir(10), dir(12), dir(13), dir(5)};
    pe.valid = true;
    return pe;
}
std::string pe_section_label(const PeSection &section) {
    auto name = section.name;
    for (auto &c : name) if (static_cast<unsigned char>(c) < 32 || static_cast<unsigned char>(c) > 126) c = '?';
    return name.empty() ? "<unnamed>" : name;
}

std::optional<PeCodeView> read_pe_codeview(std::span<const std::uint8_t> data, const PeInfo &pe) {
    using Bytes = std::span<const std::uint8_t>;
    const auto &debug = pe.debug;
    if (!pe.valid || !debug.present || debug.size % 28 || debug.size > 28 * 1024) return {};
    auto part = [&](std::uint64_t offset, std::uint32_t size) -> Bytes {
        if (offset > data.size() || size > data.size() - offset) return {};
        return data.subspan(static_cast<std::size_t>(offset), size);
    };
    auto mapped = [&](std::uint32_t rva, std::uint32_t size) -> Bytes {
        if (rva >= pe.image_size || size > pe.image_size - rva) return {};
        for (const auto &sec : pe.sections) {
            if (rva < sec.rva) continue;
            const auto length = sec.vsize ? std::min(sec.raw_size, sec.vsize) : sec.raw_size;
            const auto delta = rva - sec.rva;
            if (delta >= length) continue;
            if (size > length - delta) return {};
            return part(sec.raw_offset + delta, size);
        }
        return {};
    };
    const auto dir = mapped(debug.rva, debug.size);
    std::optional<PeCodeView> result;
    for (std::size_t i = 0; i < dir.size(); i += 28) {
        const auto *p = dir.data() + i;
        if (word<std::uint32_t>(p + 12) != 2) continue;
        const auto size = word<std::uint32_t>(p + 16);
        if (size < 25 || size > 65536) continue;
        const auto rva = word<std::uint32_t>(p + 20), offset = word<std::uint32_t>(p + 24);
        const bool dump = !pe.sections.empty() && pe.sections.front().dump_section;
        if (dump && !rva) continue;
        const auto cv = rva ? mapped(rva, size) : part(offset, size);
        if (cv.empty()) return {};
        if (std::memcmp(cv.data(), "RSDS", 4)) continue;
        if (!dump && offset && cv.data() != part(offset, size).data()) return {};
        const auto guid = cv.subspan(4, 16);
        const auto age = word<std::uint32_t>(cv.data() + 20);
        const auto path = cv.subspan(24);
        const auto end = std::find(path.begin(), path.end(), 0);
        if (result || !age || end == path.end() ||
            std::all_of(guid.begin(), guid.end(), [](auto x){ return !x; })) return {};
        result = PeCodeView{guid, age, {reinterpret_cast<const char *>(path.data()),
                                       static_cast<std::size_t>(end - path.begin())}};
    }
    return result;
}
} // namespace dfa
