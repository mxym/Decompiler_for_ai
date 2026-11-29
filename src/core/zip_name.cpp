#include "dfa/zip_name.hpp"
#include "dfa/path_utf8.hpp"
#include <cctype>
#define MINIZ_NO_ZLIB_APIS
#include "miniz.h"
#include <optional>

namespace dfa::zip_detail {
namespace {
unsigned le16(const std::uint8_t* p) {
    return p[0] | (unsigned(p[1]) << 8);
}

bool header_fields(std::span<const std::uint8_t> archive, std::uint64_t offset, unsigned fixed_size,
                   unsigned length_offset, std::string_view& name, std::span<const std::uint8_t>& extra) {
    if (offset > archive.size() || fixed_size > archive.size() - offset) return false;
    const auto header = archive.subspan(static_cast<std::size_t>(offset));
    const auto name_size = le16(header.data() + length_offset);
    const auto extra_size = le16(header.data() + length_offset + 2);
    if (name_size + extra_size > header.size() - fixed_size) return false;
    name = {reinterpret_cast<const char*>(header.data() + fixed_size), name_size};
    extra = header.subspan(fixed_size + name_size, extra_size);
    return true;
}
}

static std::string lower_ascii(std::string_view s) {
    std::string out;
    out.reserve(s.size());
    for (const unsigned char c : s) out.push_back(static_cast<char>(std::tolower(c)));
    return out;
}

std::string path_collision_key(std::string_view name) {
#ifdef _WIN32
    if (std::none_of(name.begin(), name.end(), [](unsigned char c) { return c >= 128; })) {
        std::string folded(name);
        for (auto& c : folded) if (c >= 'a' && c <= 'z') c = static_cast<char>(c - 'a' + 'A');
        return folded;
    }
    const auto wide = path_from_utf8(name).native();
    const auto n = LCMapStringEx(LOCALE_NAME_INVARIANT, LCMAP_UPPERCASE, wide.data(),
                                 static_cast<int>(wide.size()), nullptr, 0, nullptr, nullptr, 0);
    if (n > 0) {
        std::wstring folded(n, L'\0');
        if (LCMapStringEx(LOCALE_NAME_INVARIANT, LCMAP_UPPERCASE, wide.data(), static_cast<int>(wide.size()),
                          folded.data(), n, nullptr, nullptr, 0) == n)
            return path_utf8(std::filesystem::path(folded));
    }
#endif
    return lower_ascii(name);
}

static bool windows_reserved_component(std::string_view component) {
    auto low = lower_ascii(component);
    const auto dot = low.find('.');
    auto base = low.substr(0, dot);
    while (!base.empty() && base.back() == ' ') base.pop_back();
    if (base == "con" || base == "prn" || base == "aux" || base == "nul" ||
        base == "conin$" || base == "conout$") return true;
    if (base.size() == 4 && (base.starts_with("com") || base.starts_with("lpt")) &&
        base[3] >= '1' && base[3] <= '9') return true;
    if (base.starts_with("com") || base.starts_with("lpt")) {
        const auto suffix = base.substr(3);
        return suffix == "\xc2\xb9" || suffix == "\xc2\xb2" || suffix == "\xc2\xb3";
    }
    return false;
}

bool safe_relative_name(std::string_view raw, bool directory, std::uint64_t max_bytes, std::string& normalized) {
    normalized.clear();
    if (raw.empty() || raw.size() > max_bytes || raw.front() == '/' || raw.front() == '\\') return false;
    std::string tmp;
    tmp.reserve(raw.size());
    for (const unsigned char c : raw) {
        if (c < 0x20 || c == 0x7f || std::string_view(":*?\"<>|").find(char(c)) != std::string_view::npos) return false;
        tmp.push_back(c == '\\' ? '/' : static_cast<char>(c));
    }
    while (directory && !tmp.empty() && tmp.back() == '/') tmp.pop_back();
    if (tmp.empty()) return directory;
    std::size_t start = 0, components = 0;
    while (start <= tmp.size()) {
        const auto slash = tmp.find('/', start);
        const auto end = slash == std::string::npos ? tmp.size() : slash;
        const auto part = std::string_view(tmp).substr(start, end - start);
        if (++components > 64 || part.empty() || part == "." || part == ".." || part.back() == '.' || part.back() == ' ' ||
            windows_reserved_component(part)) return false;
        if (!normalized.empty()) normalized += '/';
        normalized.append(part);
        if (slash == std::string::npos) break;
        start = slash + 1;
    }
    return !normalized.empty();
}

bool decode_member_name(std::string& name, std::uint16_t flags, std::span<const std::uint8_t> central_extra,
                        std::span<const std::uint8_t> local_extra) {
    if ((flags & (1u << 11)) || (central_extra.empty() && local_extra.empty())) return decode_name(name, flags);
    std::optional<std::uint32_t> name_crc;
    std::string_view unicode;
    bool conflict = false;
    for (auto extra : {central_extra, local_extra}) {
        while (extra.size() >= 4) {
            const auto tag = le16(extra.data()), length = le16(extra.data() + 2);
            if (length > extra.size() - 4) break;
            const auto field = extra.subspan(4, length);
            extra = extra.subspan(4 + length);
            // PKWARE APPNOTE 4.6.9 binds the UTF-8 name to the original filename bytes.
            if (tag != 0x7075 || length <= 5 || field[0] != 1) continue;
            if (!name_crc) name_crc = static_cast<std::uint32_t>(mz_crc32(0, reinterpret_cast<const mz_uint8*>(name.data()), name.size()));
            const auto expected = le16(field.data() + 1) | (std::uint32_t(le16(field.data() + 3)) << 16);
            if (*name_crc != expected) continue;
            const std::string_view candidate(reinterpret_cast<const char*>(field.data() + 5), length - 5);
            if (candidate.starts_with("\xef\xbb\xbf") || candidate.find('\0') != candidate.npos || !valid_utf8(candidate)) continue;
            if (!unicode.empty() && unicode != candidate) conflict = true;
            unicode = candidate;
        }
    }
    if (conflict || unicode.empty()) return decode_name(name, flags);
    name.assign(unicode);
    return true;
}

bool read_member_name(std::span<const std::uint8_t> archive, std::uint64_t central_offset,
                      std::uint64_t local_offset, std::uint16_t flags, std::string& name) {
    std::string_view central_name, local_name;
    std::span<const std::uint8_t> central_extra, local_extra;
    if (!header_fields(archive, central_offset, 46, 28, central_name, central_extra) ||
        !header_fields(archive, local_offset, 30, 26, local_name, local_extra) || central_name != local_name)
        return false;
    name.assign(central_name);
    return decode_member_name(name, flags, central_extra, local_extra);
}
}
