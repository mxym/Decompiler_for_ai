#include "native_xref_replay.hpp"
#include "native_xref_request.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_indirect.hpp"
#include <algorithm>
#include <cstring>

namespace dfa::native {
// Recover only direct operand references in these source bytes. Reachability
// and register-resolved transfers come from the original global traversal.
// A source interval can contain data or unreachable code. The caller checks
// the entire sorted record set against that traversal before using it.
namespace {
using namespace xref;
std::uint32_t read32(const std::uint8_t *p) { return load_word<std::uint32_t>(p); }

template<class Add, class Overflow>
unsigned walk_source_span(const Image &image, std::uint32_t first, std::uint32_t last, Add add_edge, Overflow overflow) {
    ZydisDecoder decoder;
    ZydisDecoderInit(&decoder, ZYDIS_MACHINE_MODE_LONG_64, ZYDIS_STACK_WIDTH_64);
    bool direct = false;
    auto add = [&](std::uint32_t target, std::uint32_t ip, Kind kind) {
        add_edge(target, ip, kind, direct);
    };
    auto relative = [&](std::uint32_t ip, unsigned size, std::int64_t disp, Kind kind) {
        const auto dest = std::int64_t(ip) + size + disp;
        if (dest >= 0 && dest < image.pe.image_size) add(static_cast<std::uint32_t>(dest), ip, kind);
    };
    auto bytes = image.at(first, true);
    auto ip = first;
    unsigned steps = 0;
    while (!bytes.empty()) {
        ++steps;
        if (!(steps&4095)) Request::check();
        direct = true;
        // Independent RIP-relative operands in regular runs can be read four
        // at a time. Check every opcode and ModR/M before assuming a length.
        if (bytes.size() >= 28 && last - ip >= 21) {
            const auto *p = bytes.data();
            constexpr auto mask = UINT32_C(0x00c7fff0);
            const auto form = read32(p) & mask;
            if ((form == 0x058d40 || form == 0x058b40 || form == 0x058940) &&
                !(((read32(p + 7) ^ form) | (read32(p + 14) ^ form) | (read32(p + 21) ^ form)) & mask)) {
                const auto kind = form == 0x058d40 ? Address : Memory;
                for (unsigned off = 0; off < 28; off += 7)
                    relative(ip + off, 7, detail::signed32(p + off + 3), kind);
                if (overflow()) return 0;
                if (last - ip < 28) return last - ip == 21 ? steps : 0;
                ip += 28;
                bytes = bytes.subspan(28);
                if (bytes.empty()) bytes = image.at(ip, true);
                continue;
            }
        }
        const auto step = bytes.size() >= 15 ? common_step(bytes.first<15>()) : Step{};
        unsigned length = step.length;
        direct = length != 0;
        if (length) {
            if (step.kind != Linear && step.kind != Return) relative(ip, length, step.displacement, step.kind);
        } else if (const auto transfer = near_transfer(bytes); transfer.length) {
            length = transfer.length;
            if (transfer.reg < 0) relative(ip, length, detail::signed32(bytes.data() + length - 4), Memory);
        } else {
            length = decode_step(image, decoder, bytes, ip, relative, add).length;
        }
        if (!length || overflow()) return 0;
        if (ip == last) return steps;
        if (length > last - ip) return 0;
        ip += length;
        bytes = bytes.subspan(length);
        if (bytes.empty()) bytes = image.at(ip, true);
    }
    return 0;
}
} // namespace

unsigned xref::scan_source_span(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t region,
                                std::uint32_t count, Bucket &records) {
    auto add = [&](std::uint32_t target, std::uint32_t ip, Kind kind, bool) {
        if ((target >> bucket_shift) == region)
            records.push_back((std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(ip) << 3) | kind);
    };
    return walk_source_span(image, first, last, add, [&] { return records.size() > count; });
}

namespace {
constexpr unsigned replay_pages = 1u << (source_tile_shift - bucket_shift);
// Rows are ordered by destination region and reference kind. Each row
// points to one source list per 64 KiB page. Literal lists carry the
// target as well for operands that require the full instruction decoder.
constexpr unsigned replay_row_size = 4 * (2 + replay_pages);
void write_word(std::uint8_t *p, std::uint32_t value) { std::memcpy(p, &value, 4); }
constexpr auto delta_codes = [] {
    std::array<std::array<std::uint8_t, 4096>, 16> table{};
    for (unsigned stride = 1; stride < table.size(); ++stride) {
        table[stride].fill(255);
        for (unsigned i = 0; i < 255; ++i) table[stride][stride * i] = static_cast<std::uint8_t>(i);
    }
    return table;
}();
}

void xref::SourceReplay::include(std::uint32_t first, std::uint32_t last) {
    if (first > last || (first >> source_tile_shift) != (last >> source_tile_shift)) return;
    auto &tile = tiles_[first >> source_tile_shift];
    tile.first = std::min(tile.first, first);
    tile.last = std::max(tile.last, last);
}

bool xref::SourceReplay::build(const Image &image, Tile &tile, std::uint64_t &work) {
    struct Group {
        unsigned key;
        bool literal = false;
        std::array<unsigned, replay_pages> counts{};
        std::vector<std::uint32_t> cells;
    };
    std::vector<Group> groups;
    if (group_lookup_.empty()) group_lookup_.resize(8u << (32 - bucket_shift));
    const auto generation = ((tile.first >> source_tile_shift) + 1) << 16;
    const auto mapped = image.at(tile.first, true).size();
    bool full = false;
    unsigned sample = 0, prior = tile.first, stride = 1;
    std::array<unsigned, 16> strides{};
    auto add = [&](std::uint32_t target, std::uint32_t ip, Kind kind, bool direct) {
        if (sample < 128) {
            const auto gap = ip - prior;
            if (gap && gap < strides.size()) {
                ++strides[gap];
                if (strides[gap] > strides[stride]) stride = gap;
            }
            prior = ip;
            ++sample;
        }
        const auto key = ((target >> bucket_shift) << 3) | kind;
        auto &slot = group_lookup_[key];
        if ((slot & ~0xffffu) != generation) {
            if (groups.size() == 65536) { full = true; return; }
            slot = generation | static_cast<unsigned>(groups.size());
            groups.emplace_back().key = key;
        }
        auto &g = groups[slot & 0xffff];
        g.literal |= !direct || std::uint64_t(ip - tile.first) + 15 > mapped;
        ++g.counts[(ip >> bucket_shift) & (replay_pages - 1)];
        g.cells.push_back((target << 16) | (ip & bucket_mask));
    };
    const auto steps = walk_source_span(image, tile.first, tile.last, add, [&] { return full; });
    const auto extent = std::uint64_t(tile.last) - tile.first + 1;
    work += steps ? steps : extent;
    if (!steps) return false;
    std::size_t size = 4 + groups.size() * replay_row_size;
    for (const auto &g : groups) size += g.cells.size() * (g.literal ? 4 : 2);
    if (size > 2 * extent + 4096) return false;
    std::sort(groups.begin(), groups.end(), [](const Group &a, const Group &b) { return a.key < b.key; });
    std::vector<std::uint8_t> data(size);
    write_word(data.data(), static_cast<unsigned>(groups.size()));
    auto *row = data.data() + 4;
    unsigned pos = static_cast<unsigned>(4 + groups.size() * replay_row_size);
    for (const auto &g : groups) {
        const auto start = pos;
        write_word(row + 4, pos);
        // Sources are already in traversal order. A byte represents a gap
        // on the observed instruction grid. An escape carries the exact RVA
        // within the page for outliers and changes in instruction width.
        bool packed = !g.literal;
        if (packed) {
            const auto limit = pos + 2 * g.cells.size();
            unsigned i = 0;
            for (unsigned page = 0; page < replay_pages && packed; ++page) {
                unsigned prev = 0;
                const auto end = i + g.counts[page];
                for (; i < end; ++i) {
                    const auto low = static_cast<std::uint16_t>(g.cells[i]);
                    const auto gap = low - prev;
                    const auto value = gap < 4096 ? delta_codes[stride][gap] : 255;
                    if (pos + (value == 255 ? 3u : 1u) > limit) { packed = false; break; }
                    data[pos++] = static_cast<std::uint8_t>(value);
                    if (value == 255) { std::memcpy(data.data() + pos, &low, 2); pos += 2; }
                    prev = low;
                }
                write_word(row + 8 + page * 4, pos);
            }
        }
        write_word(row, (g.key << 8) | (packed ? (stride << 2) | 2 : unsigned(g.literal)));
        if (packed) { row += replay_row_size; continue; }
        pos = start;
        const auto width = g.literal ? 4u : 2u;
        auto *out = data.data() + pos;
        for (unsigned page = 0; page < replay_pages; ++page) {
            pos += g.counts[page] * width;
            write_word(row + 8 + 4 * page, pos);
        }
        if (g.literal) std::memcpy(out, g.cells.data(), g.cells.size() * 4);
        else {
            for (const auto cell : g.cells) {
                const auto source = static_cast<std::uint16_t>(cell);
                std::memcpy(out, &source, 2);
                out += 2;
            }
        }
        row += replay_row_size;
    }
    data.resize(pos);
    if (data.size() <= memory_limit_ - resident_ && data.capacity() - data.size() > data.size() / 8)
        data.shrink_to_fit();
    if (data.capacity() > memory_limit_ - resident_) {
        spill_failed_ = !tile.mapping.store(data);
        return !spill_failed_;
    }
    resident_ += data.capacity();
    tile.memory = std::move(data);
    return true;
}

bool xref::SourceReplay::collect(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t region,
                                 std::uint32_t count, Bucket &records, std::uint64_t &work) {
    auto &tile = tiles_[first >> source_tile_shift];
    if (first > last || first < tile.first || last > tile.last || records.size() > count) return false;
    if (!tile.attempted) {
        // Disjoint short requests can be cheaper to walk individually for
        // the whole session. Build once their combined spans imply overlap.
        const auto requested = last - first + 1;
        if (tile.scanned_bytes + requested <= tile.last - tile.first + 1) {
            tile.scanned_bytes += requested;
            return false;
        }
        tile.attempted = true;
        if (spill_failed_ || !build(image, tile, work)) return false;
    }
    const auto data = tile.bytes();
    if (data.empty()) return false;
    const auto n = read32(data.data());
    auto row = [&](unsigned i) { return data.data() + 4 + i * replay_row_size; };
    unsigned lo = 0, hi = n;
    while (lo < hi) {
        const auto mid = lo + (hi - lo) / 2;
        if ((read32(row(mid)) >> 11) < region) lo = mid + 1;
        else hi = mid;
    }
    const auto code = image.at(tile.first, true);
    const auto first_page = first >> bucket_shift, last_page = last >> bucket_shift;
    for (; lo < n; ++lo) {
        const auto *r = row(lo);
        const auto key = read32(r);
        if ((key >> 11) != region) break;
        const auto kind = (key >> 8) & 7;
        const bool literal = key & 1;
        const bool packed = key & 2;
        const auto stride = (key >> 2) & 15;
        for (auto page = first_page; page <= last_page; ++page) {
            const auto *range = r + 4 + 4 * (page & (replay_pages - 1));
            const auto end = read32(range + 4);
            unsigned low = 0;
            for (auto pos = read32(range); pos < end;) {
                unsigned target = 0;
                if (packed) {
                    const auto gap = data[pos++];
                    if (gap != 255) low += gap * stride;
                    else { low = load_word<std::uint16_t>(data.data() + pos); pos += 2; }
                } else {
                    low = load_word<std::uint16_t>(data.data() + pos);
                    if (literal) target = load_word<std::uint16_t>(data.data() + pos + 2);
                    pos += literal ? 4 : 2;
                }
                const auto ip = (page << bucket_shift) | low;
                if (ip < first || ip > last) continue;
                if (!literal) {
                    if (std::uint64_t(ip - tile.first) + 15 > code.size()) return false;
                    const auto step = common_step(std::span<const std::uint8_t, 15>(code.data() + (ip - tile.first), 15));
                    const auto dest = std::int64_t(ip) + step.length + step.displacement;
                    if (step.kind != kind || dest < 0 || (std::uint64_t(dest) >> bucket_shift) != region) return false;
                    target = static_cast<unsigned>(dest) & bucket_mask;
                }
                if (records.size() == count) return false;
                records.push_back((std::uint64_t(target) << 35) | (std::uint64_t(ip) << 3) | kind);
            }
        }
    }
    return true;
}
} // namespace dfa::native
