#include "dfa/zip_directory.hpp"
#include <algorithm>

namespace dfa::zip_detail {
namespace {
std::uint32_t u16(const std::uint8_t *p) { return p[0] | (std::uint32_t(p[1]) << 8); }
std::uint32_t u32(const std::uint8_t *p) { return u16(p) | (u16(p + 2) << 16); }
}

std::optional<std::size_t> end_record_offset(std::span<const std::uint8_t> data) {
    if (data.size() < end_record_size) return {};
    const auto last = data.size() - end_record_size;
    const auto first = last - std::min<std::size_t>(last, UINT16_MAX);
    std::optional<std::size_t> fallback, empty;
    for (auto pos = last;; --pos) {
        const auto *p = data.data() + pos;
        if (*p == 'P' && u32(p) == 0x06054b50 && u16(p + 20) == last - pos) {
            if (!fallback) fallback = pos;
            const auto entries = u16(p + 10), size = u32(p + 12), offset = u32(p + 16);
            if (pos >= 20 && u32(p - 20) == 0x07064b50) return pos; // ZIP64 locator
            if (entries && size >= 46 && size <= pos && offset <= pos - size &&
                u32(data.data() + pos - size) == 0x02014b50) return pos;
            // A comment can end with a whole empty end record. Prefer a
            // preceding directory with entries, retaining genuine empty ZIPs.
            if (!entries && !u16(p + 8) && !size && !offset) {
                if (!pos) return pos;
                empty = pos;
            }
        }
        if (pos == first) break;
    }
    return empty ? empty : fallback;
}

std::size_t reader_size(std::span<const std::uint8_t> data) {
    // miniz searches backwards for a signature without checking comment
    // length. Give it the validated end record and keep comment bytes out of
    // that search. Offsets, payloads, and the original file identity stay intact.
    const auto end = end_record_offset(data);
    return end ? *end + end_record_size : data.size();
}
} // namespace dfa::zip_detail
