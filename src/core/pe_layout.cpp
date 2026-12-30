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
    pe.file_image_end = std::max<std::uint64_t>(raw_end,first+40ull*sections);
    const auto security = dir(4);
    pe.certificate = {security.rva,security.size};
    pe.exception = dir(3);
    pe.debug = dir(6);
    pe.self_contained = !pe.debug.present && !word<std::uint32_t>(coff+12) &&
                        !word<std::uint32_t>(coff+16) && raw_end<=data.size() &&
                        pe.headers_size>=first+40u*sections;
    if (imports) *imports = dir(1);
    if (xref) *xref = {dir(0), dir(9), dir(10), dir(12), dir(13), dir(5)};
    pe.valid = true;
    return pe;
}
PeFileTail read_pe_file_tail(std::span<const std::uint8_t> data, const PeInfo &pe) {
    using Status = PeCertificateStatus;
    PeFileTail tail;
    const auto image_end = pe.file_image_end;
    if (image_end < data.size()) tail.overlay[0] = {image_end,data.size()-image_end};
    const auto [offset,size] = pe.certificate;
    if (!offset && !size) return tail;
    if (!offset || !size) tail.certificate = Status::Malformed;
    else if (offset > data.size() || size > data.size()-offset) tail.certificate = Status::OutOfBounds;
    else if (offset < image_end) tail.certificate = Status::OverlapsImage;
    else {
        constexpr std::uint64_t alignment = 8, record_header = 8;
        if (offset%alignment || size%alignment) {
            tail.certificate = Status::Malformed;
            return tail;
        }
        std::size_t entries = 0;
        for (std::uint64_t pos = 0; pos < size;) {
            if (entries == PeFileTailBudget::certificate_entries) {
                tail.certificate = Status::Budget;
                return tail;
            }
            // WIN_CERTIFICATE.dwLength includes its fixed header. Records
            // advance to the next 8-byte boundary inside the declared table.
            const auto length = word<std::uint32_t>(data.data()+offset+pos);
            const auto stride = (std::uint64_t(length)+alignment-1)&~(alignment-1);
            if (length < record_header || stride > size-pos) {
                tail.certificate = Status::Malformed;
                return tail;
            }
            pos += stride;
            ++entries;
        }
        tail.certificate = Status::Unverified;
        tail.certificate_entries = entries;
        tail.overlay[0] = {image_end,offset-image_end};
        tail.overlay[1] = {offset+size,data.size()-offset-size};
    }
    return tail;
}

std::string pe_section_label(const PeSection &section) {
    auto name = section.name;
    for (auto &c : name) if (static_cast<unsigned char>(c) < 32 || static_cast<unsigned char>(c) > 126) c = '?';
    return name.empty() ? "<unnamed>" : name;
}

PeCodeViews read_pe_codeviews(std::span<const std::uint8_t> data, const PeInfo &pe) {
    using Bytes = std::span<const std::uint8_t>;
    using U32 = std::uint32_t;
    using U64 = std::uint64_t;
    PeCodeViews result;
    const auto &debug = pe.debug;
    if (!pe.valid || !debug.present) return result;
    const bool dump = !pe.sections.empty() && pe.sections.front().dump_section;
    const auto part = [&](U64 offset, U32 size) -> Bytes {
        if (offset > data.size() || size > data.size() - offset) return {};
        return data.subspan(static_cast<std::size_t>(offset), size);
    };

    // Require a unique, contiguous, file-backed RVA mapping. The prefix
    // maximum prevents a long earlier alias from hiding behind a short
    // section. Binary search avoids a section walk per debug record.
    struct Area {
        U32 start;
        U64 end, prior;
        const PeSection *section;
    };
    std::vector<Area> areas;
    areas.reserve(pe.sections.size()+1);
    if (!dump && pe.headers_size) areas.push_back({0, pe.headers_size, 0, nullptr});
    for (const auto &sec : pe.sections) {
        if (sec.virtual_bytes()) areas.push_back({sec.rva, U64(sec.rva)+sec.virtual_bytes(), 0, &sec});
    }
    std::ranges::sort(areas, {}, &Area::start);
    U64 prior = 0;
    for (auto &area : areas) {
        area.prior = prior;
        prior = std::max(prior, area.end);
    }
    const auto mapped = [&](U32 rva, U32 size) -> Bytes {
        if (rva >= pe.image_size || size > pe.image_size - rva) return {};
        const auto after = std::ranges::upper_bound(areas, rva, {}, &Area::start);
        if (after == areas.begin() || (after != areas.end() && after->start < rva+size)) return {};
        const auto &area = after[-1];
        if (area.prior > rva || area.end < rva+size) return {};
        const auto *s = area.section;
        if (!s) return part(rva, size);
        const auto delta = rva - s->rva;
        if (delta > s->raw_size || size > s->raw_size - delta) return {};
        return part(s->raw_offset + delta, size);
    };

    // A damaged sibling should not hide well-formed RSDS metadata. Bound
    // work on malformed directories and make any incomplete scan visible.
    constexpr U32 stride = 28, max_entries = 65536;
    const auto n = std::min(max_entries, debug.size/stride);
    result.incomplete = n*stride != debug.size;
    const auto dir = mapped(debug.rva, n*stride);
    if (dir.empty()) result.incomplete = true;
    for (std::size_t i = 0; i < dir.size(); i += stride) {
        const auto *p = dir.data() + i;
        if (word<U32>(p + 12) != 2) continue;
        const auto size = word<U32>(p + 16);
        const auto rva = word<U32>(p + 20), offset = word<U32>(p + 24);
        if (size < 4 || size > 65536 || (!rva && (dump || !offset))) {
            result.incomplete = true;
            continue;
        }
        const auto cv = rva ? mapped(rva, size) : part(offset, size);
        if (cv.empty() || (!dump && offset && cv.data() != part(offset, size).data())) {
            result.incomplete = true;
            continue;
        }
        if (std::memcmp(cv.data(), "RSDS", 4)) continue;
        if (size < 25) {
            result.incomplete = true;
            continue;
        }
        const auto guid = cv.subspan(4, 16);
        const auto age = word<U32>(cv.data() + 20);
        const auto path = cv.subspan(24);
        const auto end = std::find(path.begin(), path.end(), 0);
        if (!age || end == path.end() || std::ranges::all_of(guid, [](auto x){ return !x; })) {
            result.incomplete = true;
            continue;
        }
        result.entries.push_back({guid, age, {reinterpret_cast<const char *>(path.data()),
                                              static_cast<std::size_t>(end - path.begin())}});
    }
    return result;
}

std::optional<PeCodeView> read_pe_codeview(std::span<const std::uint8_t> data, const PeInfo &pe) {
    const auto views = read_pe_codeviews(data, pe);
    if (views.incomplete || views.entries.empty()) return {};
    const auto &first = views.entries.front();
    for (const auto &entry : views.entries) {
        if (entry.age != first.age || !std::ranges::equal(entry.guid, first.guid) ||
            entry.path != first.path) return {};
    }
    return first;
}
} // namespace dfa
