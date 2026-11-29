#pragma once
#include <algorithm>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <utility>

namespace dfa::zip_detail {
std::string path_collision_key(std::string_view name);
bool safe_relative_name(std::string_view raw, bool directory, std::uint64_t max_bytes, std::string& normalized);
bool read_member_name(std::span<const std::uint8_t> archive, std::uint64_t central_offset,
                      std::uint64_t local_offset, std::uint16_t flags, std::string& name);
bool decode_member_name(std::string& name, std::uint16_t flags, std::span<const std::uint8_t> central_extra,
                        std::span<const std::uint8_t> local_extra);
inline void append_utf8_cp(std::string &out, std::uint32_t cp) {
    if (cp <= 0x7f)
        out.push_back(static_cast<char>(cp));
    else if (cp <= 0x7ff) {
        out.push_back(static_cast<char>(0xc0 | (cp >> 6)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
    } else if (cp <= 0xffff) {
        out.push_back(static_cast<char>(0xe0 | (cp >> 12)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3f)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
    } else {
        out.push_back(static_cast<char>(0xf0 | (cp >> 18)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3f)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3f)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3f)));
    }
}

inline bool valid_utf8(std::string_view s) {
    for (std::size_t i = 0; i < s.size();) {
        const auto c = static_cast<std::uint8_t>(s[i]);
        if (c < 0x80) {
            ++i;
            continue;
        }
        unsigned n = 0;
        std::uint32_t cp = 0, min = 0;
        if ((c & 0xe0u) == 0xc0u) {
            n = 2;
            cp = c & 0x1fu;
            min = 0x80;
        } else if ((c & 0xf0u) == 0xe0u) {
            n = 3;
            cp = c & 0x0fu;
            min = 0x800;
        } else if ((c & 0xf8u) == 0xf0u) {
            n = 4;
            cp = c & 0x07u;
            min = 0x10000;
        } else
            return false;
        if (i + n > s.size()) return false;
        for (unsigned z = 1; z < n; ++z) {
            const auto q = static_cast<std::uint8_t>(s[i + z]);
            if ((q & 0xc0u) != 0x80u) return false;
            cp = (cp << 6) | (q & 0x3fu);
        }
        if (cp < min || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) return false;
        i += n;
    }
    return true;
}

// The ZIP language flag selects UTF-8. Unflagged legacy names use CP437.
inline bool decode_name(std::string &name, std::uint16_t flags) {
    if (std::none_of(name.begin(), name.end(), [](unsigned char c) { return c >= 128; })) return true;
    if (flags & (1u << 11)) return valid_utf8(name);
    static constexpr std::uint16_t cp437[] = {
        0x00c7, 0x00fc, 0x00e9, 0x00e2, 0x00e4, 0x00e0, 0x00e5, 0x00e7, 0x00ea, 0x00eb, 0x00e8, 0x00ef, 0x00ee,
        0x00ec, 0x00c4, 0x00c5, 0x00c9, 0x00e6, 0x00c6, 0x00f4, 0x00f6, 0x00f2, 0x00fb, 0x00f9, 0x00ff, 0x00d6,
        0x00dc, 0x00a2, 0x00a3, 0x00a5, 0x20a7, 0x0192, 0x00e1, 0x00ed, 0x00f3, 0x00fa, 0x00f1, 0x00d1, 0x00aa,
        0x00ba, 0x00bf, 0x2310, 0x00ac, 0x00bd, 0x00bc, 0x00a1, 0x00ab, 0x00bb, 0x2591, 0x2592, 0x2593, 0x2502,
        0x2524, 0x2561, 0x2562, 0x2556, 0x2555, 0x2563, 0x2551, 0x2557, 0x255d, 0x255c, 0x255b, 0x2510, 0x2514,
        0x2534, 0x252c, 0x251c, 0x2500, 0x253c, 0x255e, 0x255f, 0x255a, 0x2554, 0x2569, 0x2566, 0x2560, 0x2550,
        0x256c, 0x2567, 0x2568, 0x2564, 0x2565, 0x2559, 0x2558, 0x2552, 0x2553, 0x256b, 0x256a, 0x2518, 0x250c,
        0x2588, 0x2584, 0x258c, 0x2590, 0x2580, 0x03b1, 0x00df, 0x0393, 0x03c0, 0x03a3, 0x03c3, 0x00b5, 0x03c4,
        0x03a6, 0x0398, 0x03a9, 0x03b4, 0x221e, 0x03c6, 0x03b5, 0x2229, 0x2261, 0x00b1, 0x2265, 0x2264, 0x2320,
        0x2321, 0x00f7, 0x2248, 0x00b0, 0x2219, 0x00b7, 0x221a, 0x207f, 0x00b2, 0x25a0, 0x00a0,
    };
    std::string text;
    text.reserve(name.size());
    for (const unsigned char c : name)
        append_utf8_cp(text, c < 128 ? c : cp437[c - 128]);
    name = std::move(text);
    return true;
}
} // namespace dfa::zip_detail
