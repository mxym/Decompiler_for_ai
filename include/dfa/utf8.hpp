#pragma once
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>

namespace dfa {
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
} // namespace dfa
