#include "native_xref_sources.hpp"
#include "native_image.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_step.hpp"
#include "miniz.h"
#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <numeric>

namespace dfa::native::xref {
namespace {
constexpr unsigned group = 256, header = 12, linear_targets = 1u << 14;
using View = std::span<const std::uint8_t>;

std::uint64_t direct_reference(const std::uint8_t *p, std::uint32_t ip, std::uint32_t image_size) {
    const auto rex = unsigned((p[0] & 0xf0) == 0x40);
    const auto op = p[rex];
    Step step;
    if ((op == 0x8d || op == 0x8b || op == 0x89) && (p[rex + 1] & 0xc7) == 5)
        step = Step::make(rex + 6, op == 0x8d ? Address : Memory, detail::signed32(p + rex + 2));
    else
        step = common_step(std::span<const std::uint8_t, 15>(p, 15));
    if (step.kind > Memory) return UINT64_MAX;
    const auto target = std::int64_t(ip) + step.length + step.displacement;
    if (target < 0 || target >= image_size) return UINT64_MAX;
    return (std::uint64_t(target) << 3) | step.kind;
}

std::uint32_t checksum(std::span<const std::uint64_t> records) {
    return static_cast<std::uint32_t>(mz_crc32(0, reinterpret_cast<const unsigned char *>(records.data()),
                                               records.size_bytes()));
}

// Group by the high part of a source offset. The unary high bits describe
// the number of sources in each bin. Low bits within a bin can stay in any
// order because the input instruction supplies the target at lookup time.
std::size_t encode_offsets(std::span<const std::uint64_t> records, unsigned scale, unsigned common,
                           std::uint32_t low, std::uint32_t high, std::span<std::uint8_t> out,
                           std::uint32_t &format) {
    const unsigned n = static_cast<unsigned>(records.size());
    const auto max_value = (high - low) / scale;
    const auto bits = std::bit_width(max_value / n);
    const auto high_bin = max_value >> bits;
    const auto high_bytes = 8 * ((n + high_bin + 63) / 64);
    const auto low_bytes = 4 * ((n * bits + 31) / 32);
    const auto payload = header + high_bytes + low_bytes;
    if (payload >= out.size()) return 0;
    std::array<unsigned, group> counts{}, values;
    std::array<std::uint8_t, group> remainders;
    unsigned patches = 0;
    for (unsigned i = 0; i < n; ++i) {
        const auto offset = static_cast<std::uint32_t>(records[i] >> 3) - low;
        const auto value = scale == 1 ? offset : offset / scale;
        const auto remainder = offset - value * scale;
        patches += remainder != common;
        values[i] = value;
        remainders[i] = static_cast<std::uint8_t>(remainder);
        ++counts[value >> bits];
    }
    if (patches >= n || payload + 2 * patches >= out.size()) return 0;
    std::array<std::uint64_t, 8> highs{};
    unsigned pos = 0;
    for (unsigned bin = 0; bin <= high_bin; ++bin) {
        const auto end = pos + counts[bin];
        counts[bin] = pos;
        for (; pos < end; ++pos) {
            const auto bit = bin + pos;
            highs[bit / 64] |= UINT64_C(1) << (bit % 64);
        }
    }
    std::memcpy(out.data() + header, highs.data(), high_bytes);
    std::array<std::uint32_t, group> lows;
    std::array<std::uint8_t, group> residues;
    const auto mask = (1u << bits) - 1;
    for (unsigned i = 0; i < n; ++i) {
        const auto at = counts[values[i] >> bits]++;
        lows[at] = values[i] & mask;
        residues[at] = remainders[i];
    }
    auto *words = out.data() + header + high_bytes;
    auto *exceptions = out.data() + payload;
    std::uint64_t word = 0;
    unsigned used = 0;
    for (unsigned i = 0; i < n; ++i) {
        word |= std::uint64_t(lows[i]) << used;
        used += bits;
        if (used >= 32) {
            const auto part = static_cast<std::uint32_t>(word);
            std::memcpy(words, &part, 4);
            words += 4;
            word >>= 32;
            used -= 32;
        }
        if (residues[i] != common) {
            *exceptions++ = static_cast<std::uint8_t>(i);
            *exceptions++ = residues[i];
        }
    }
    if (used) {
        const auto part = static_cast<std::uint32_t>(word);
        std::memcpy(words, &part, 4);
    }
    std::memcpy(out.data(), &low, 4);
    out[4] = static_cast<std::uint8_t>(scale - 1);
    out[5] = static_cast<std::uint8_t>(common);
    out[6] = static_cast<std::uint8_t>(patches);
    out[7] = static_cast<std::uint8_t>(high_bin);
    format = source_set_flag | (bits << 9) | n;
    return payload + 2 * patches;
}
} // namespace

std::size_t pack_source_set(std::span<const std::uint64_t> records, std::span<std::uint8_t> out, std::uint32_t &format) {
    if (records.size() < 32 || records.size() > group || out.size() <= header) return 0;
    std::uint32_t low = UINT32_MAX, high = 0;
    const auto first = records.front() >> 35, step = (records[1] >> 35) - first;
    bool linear = step != 0;
    for (std::size_t i = 0; i < records.size(); ++i) {
        const auto v = records[i];
        const auto ip = static_cast<std::uint32_t>(v >> 3);
        linear &= (v >> 35) == first + i * step;
        low = std::min(low, ip);
        high = std::max(high, ip);
    }
    std::size_t size = 0;
    for (unsigned start : {0u, 8u}) {
        const auto anchor = static_cast<std::uint32_t>(records[start] >> 3);
        unsigned scale = 0;
        for (unsigned i = start + 1; i < start + 8 && scale != 1; ++i) {
            const auto ip = static_cast<std::uint32_t>(records[i] >> 3);
            scale = std::gcd(scale, std::max(ip, anchor) - std::min(ip, anchor));
        }
        if (scale > 1 && scale <= 256)
            size = encode_offsets(records, scale, (anchor - low) % scale, low, high, out, format);
        if (size) break;
    }
    if (!size) size = encode_offsets(records, 1, 0, low, high, out, format);
    if (!size) return 0;
    if (linear) format |= linear_targets;
    const auto crc = checksum(records);
    std::memcpy(out.data() + 8, &crc, 4);
    return size;
}

unsigned unpack_source_set(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t format,
                           View bytes, std::span<std::uint64_t> records) {
    const auto n = format & 511u, bits = (format >> 9) & 31u;
    const bool linear = (format & linear_targets) != 0;
    if (!(format & source_set_flag) || (format & ~(source_set_flag | 0x7fffu)) || n < 32 || n > group ||
        n > records.size() || bytes.size() < header || first > last || (first >> 16) != (last >> 16)) return 0;
    const auto step = (last - first) / (n - 1);
    if (linear && (!step || (last - first) % (n - 1))) return 0;
    const auto low = load_word<std::uint32_t>(bytes.data());
    const auto scale = unsigned(bytes[4]) + 1, common = unsigned(bytes[5]), patches = unsigned(bytes[6]);
    const auto high_bin = unsigned(bytes[7]);
    const auto high_bytes = 8 * ((n + high_bin + 63) / 64), low_bytes = 4 * ((n * bits + 31) / 32);
    if (high_bin >= n || common >= scale || patches >= n || bytes.size() != header + high_bytes + low_bytes + 2 * patches)
        return 0;
    const auto code = image.at(low, true);
    if (code.size() < 15) return 0;
    const auto mask = (1u << bits) - 1;
    const auto *words = bytes.data() + header + high_bytes;
    auto exceptions = bytes.last(2 * patches);
    std::uint64_t word = 0;
    unsigned used = 0, i = 0;
    std::array<std::uint64_t, 4> occupied{};
    for (unsigned j = 0; j < high_bytes; j += 8) {
        auto ones = load_word<std::uint64_t>(bytes.data() + header + j);
        while (ones) {
            if (i >= n) return 0;
            const auto bin = 8 * j + std::countr_zero(ones) - i;
            ones &= ones - 1;
            if (bin > high_bin) return 0;
            if (used < bits) {
                word |= std::uint64_t(load_word<std::uint32_t>(words)) << used;
                words += 4;
                used += 32;
            }
            const auto value = (std::uint64_t(bin) << bits) | (word & mask);
            word >>= bits;
            used -= bits;
            unsigned remainder = common;
            if (!exceptions.empty() && exceptions.front() == i) {
                remainder = exceptions[1];
                if (remainder >= scale || remainder == common) return 0;
                exceptions = exceptions.subspan(2);
            }
            const auto offset = value * scale + remainder;
            if (offset > code.size() - 15 || offset > UINT32_MAX - low) return 0;
            const auto source = low + static_cast<std::uint32_t>(offset);
            const auto ref = direct_reference(code.data() + offset, source, image.pe.image_size);
            const auto target = ref >> 3;
            if (target < first || target > last) return 0;
            auto slot = i;
            if (linear) {
                const auto delta = static_cast<std::uint32_t>(target) - first;
                slot = delta / step;
                const auto bit = UINT64_C(1) << (slot % 64);
                if (delta != slot * step || (occupied[slot / 64] & bit)) return 0;
                occupied[slot / 64] |= bit;
            }
            records[slot] = ((target & 0xffffu) << 35) | (std::uint64_t(source) << 3) | (ref & 7);
            ++i;
        }
    }
    if (i != n || word || !exceptions.empty()) return 0;
    records = records.first(n);
    if (!linear) std::sort(records.begin(), records.end());
    if ((records.front() >> 35) != (first & 0xffffu) || (records.back() >> 35) != (last & 0xffffu) ||
        checksum(records) != load_word<std::uint32_t>(bytes.data() + 8)) return 0;
    return n;
}
} // namespace dfa::native::xref
