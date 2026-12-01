#include "native_image.hpp"
#include "dfa/zip_name.hpp"
#include <cstring>

namespace dfa::native {
const PeSection *Image::readonly_section(std::uint32_t rva, std::size_t size, bool allow_code) const {
    if (!size || size > pe.image_size || rva > pe.image_size - size) return nullptr;
    const auto end = std::uint64_t(rva) + size;
    const PeSection *found = nullptr;
    for (const auto &s : pe.sections) {
        const auto virtual_size = s.vsize ? s.vsize : s.raw_size;
        if (rva >= std::uint64_t(s.rva) + virtual_size || end <= s.rva) continue;
        if (found || rva < s.rva || end - s.rva > std::min(s.raw_size, virtual_size) ||
            std::uint64_t(s.raw_offset) + (end - s.rva) > bytes.size() ||
            !(s.characteristics & 0x40000000u) || (s.characteristics & 0x80000000u) ||
            (!allow_code && (s.characteristics & 0x20000000u))) return nullptr;
        found = &s;
    }
    return found;
}

namespace {
bool printable(unsigned c) { return c == '\t' || c == '\n' || c == '\r' || (c >= 32 && c != 127); }
}

std::optional<std::uint32_t> Image::string_start(std::uint32_t hit, bool wide) const {
    const unsigned unit = wide ? 2 : 1;
    const auto *section = readonly_section(hit, unit);
    if (!section) return {};
    const auto bytes = at(section->rva);
    const auto pos = hit - section->rva;
    if (pos >= bytes.size() || bytes.size() - pos < unit) return {};
    const auto character = [&](std::size_t n) -> unsigned {
        return wide ? bytes[n] | (unsigned(bytes[n+1]) << 8) : bytes[n];
    };
    auto begin = pos;
    while (begin >= unit && pos - begin < 4096 && printable(character(begin-unit))) begin -= unit;
    if (pos-begin >= 4096 || (begin >= unit && character(begin-unit))) return {};
    auto end = std::size_t(pos);
    while (bytes.size()-end >= unit && end-begin < 4096 && printable(character(end))) end += unit;
    if (end == pos || end-begin >= 4096 || bytes.size()-end < unit || character(end) != 0 ||
        !readonly_section(section->rva+begin, end-begin+unit)) return {};
    if (!wide) {
        const std::string_view text(reinterpret_cast<const char *>(bytes.data()+begin), end-begin);
        if (!zip_detail::valid_utf8(text) || (bytes[pos] & 0xc0) == 0x80) return {};
    } else {
        for (std::size_t i = begin; i < end; i += 2) {
            const auto c = character(i);
            if (c < 0xd800 || c > 0xdfff) continue;
            if (c >= 0xdc00 || i+2 >= end || i+2 == pos) return {};
            const auto low = character(i+2);
            if (low < 0xdc00 || low > 0xdfff) return {};
            i += 2;
        }
    }
    return section->rva+begin;
}

std::string Image::literal(std::uint32_t rva) const {
    if (!readonly_section(rva, 1)) return {};
    const auto bytes = at(rva);
    const auto bound = std::min<std::size_t>(bytes.size(), 97);
    std::size_t n = 0;
    while (n < bound && printable(bytes[n])) ++n;
    if (n < 2 || n == bound || bytes[n] || !readonly_section(rva, n+1)) return {};
    const std::string_view text(reinterpret_cast<const char *>(bytes.data()), n);
    if (!zip_detail::valid_utf8(text) || text.find("*/") != text.npos) return {};
    std::string result = "\"";
    for (const char c : text) {
        switch (c) {
        case '\\': result += "\\\\"; break;
        case '"': result += "\\\""; break;
        case '\n': result += "\\n"; break;
        case '\r': result += "\\r"; break;
        case '\t': result += "\\t"; break;
        default: result += c;
        }
    }
    return result + '"';
}
} // namespace dfa::native
