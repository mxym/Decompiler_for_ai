#include "native_xref_index.hpp"
#include "native_xref_request.hpp"
#include "native_cache.hpp"
#include "native_xref_sources.hpp"
#include "native_xref_replay.hpp"
#include "native_xref_step.hpp"
#include "dfa/sha256.hpp"
#include "miniz.h"
#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <numeric>
#include <utility>

namespace dfa::native::xref {
namespace {
constexpr std::array labels{"call", "jump", "branch", "address", "memory", "indirect-call", "indirect-jump", "via-iat"};
static_assert(labels.size()==Linear && Linear==8);
std::uint32_t read32(const std::uint8_t *p) {
    std::uint32_t value;
    std::memcpy(&value, p, sizeof(value));
    return value;
}

void describe(NativeAnswer &result, const Stats &s, Detail detail) {
    result.partial_xref = s.stop != Complete || s.issues || s.stops || !s.table_rows || s.rows < s.table_rows ||
                          s.unresolved_calls || s.unresolved_jumps;
    if (detail==Detail::Silent) return;
    result.scope = "reachable code only";
    if (detail==Detail::Full)
        result.scope += "; " + std::to_string(s.instructions) + " instructions; " + std::to_string(s.edges) + " refs";
    const bool symbols=s.issues & SymbolRoots;
    if (!symbols && (detail==Detail::Full || s.rows<s.table_rows))
        result.scope += "; .pdata rows " + std::to_string(s.rows) + "/" + std::to_string(s.table_rows);
    if (detail==Detail::Full) {
        if (s.exports) result.scope += (symbols ? "; function roots=" : "; exports=") + std::to_string(s.exports);
        if (s.tls) result.scope += (symbols ? "; ELF array roots=" : "; TLS callbacks=") + std::to_string(s.tls);
        if (s.guard) result.scope += (symbols ? "; ELF landing pads=" : "; CFG targets=") + std::to_string(s.guard);
    }
    if (symbols) {
        if (!s.exports) result.scope += "; no function symbols";
    } else if (!s.table_rows) result.scope += "; no .pdata roots";
    if (s.unresolved_calls) result.scope += "; unresolved calls=" + std::to_string(s.unresolved_calls);
    if (s.unresolved_jumps) result.scope += "; unresolved jumps=" + std::to_string(s.unresolved_jumps);
    if (s.stops) result.scope += "; decode stops=" + std::to_string(s.stops);
    if (s.stop == BitmapIO) result.scope += "; partial: temporary bitmap I/O failed";
    if (s.stop == EdgeIO) result.scope += "; partial: temporary reference I/O failed";
    if (s.stop == PredecessorIO) result.scope += "; indirect targets partial: temporary predecessor I/O failed";
    if (s.rows < s.table_rows && s.stop == Complete)
        result.scope += "; partial: truncated .pdata";
    if (s.issues & BadEntry) result.scope += "; invalid entry";
    if (s.issues & BadPdata) result.scope += "; invalid .pdata (rows counted as examined)";
    if (s.issues & BadExports) result.scope += "; incomplete exports";
    if (s.issues & BadTls) result.scope += "; incomplete TLS";
    if (s.issues & BadCrt) result.scope += "; incomplete CRT callback tables";
    if (s.issues & BadGuard) result.scope += "; incomplete CFG";
    if (s.issues & UnmappedFlow) result.scope += "; unmapped control flow";
    if (s.issues & BadRelocations) result.scope += "; incomplete code relocations";
    if (s.issues & BadElfLoader) result.scope += "; incomplete ELF loader metadata";
    if (s.issues & BadElfLandings) result.scope += "; incomplete ELF landing pads";
}

// Each block can be read on its own. Within a bucket the target delta is at
// most 65535, leaving room to encode its kind in the low bits of a varint.
constexpr std::string_view magic = "ARXREF08";
// Ordinary global indexes end with a format tag, exact body size and
// CRC32 over every preceding byte. Unsealed indexes are cache misses.
constexpr std::string_view index_seal = "DFAXCRC1";
constexpr std::size_t index_seal_size = 16;
bool run_signature(const std::uint8_t *p) {
    return !std::memcmp(p, magic.data(), 7) && p[7] >= '5' && p[7] <= '9';
}
constexpr std::size_t index_header_size = 60, slot = 16, group = 256;
constexpr std::uint32_t shared_source_flag = 1u << 24;
using Bytes = std::vector<std::uint8_t>;
void put32(std::uint8_t *out, std::uint32_t n) {
    for (unsigned i = 0; i < 4; ++i)
        out[i] = static_cast<std::uint8_t>(n >> (8 * i));
}
void varint(std::uint8_t *&out, std::uint32_t n) {
    while (n >= 128) {
        *out++ = static_cast<std::uint8_t>(n | 128);
        n >>= 7;
    }
    *out++ = static_cast<std::uint8_t>(n);
}
bool take(std::span<const std::uint8_t> data, std::size_t &pos, std::uint32_t &value) {
    value = 0;
    for (unsigned shift = 0; shift <= 28 && pos < data.size(); shift += 7) {
        const auto byte = data[pos++];
        if (shift == 28 && byte > 15)
            return false;
        value |= std::uint32_t(byte & 127) << shift;
        if (byte < 128)
            return true;
    }
    return false;
}
constexpr std::uint64_t source_mask = (UINT64_C(1) << 35) - 1;
template<std::size_t Digits>
void radix(Bucket &bucket, Bucket &scratch, std::array<std::array<std::uint32_t, 256>, Digits> &counts,
           unsigned first_bit) {
    scratch.resize(bucket.size());
    auto *src = bucket.data(), *dst = scratch.data();
    for (unsigned digit = 0; digit < Digits; ++digit) {
        Request::check();
        auto &bins = counts[digit];
        const auto shift = first_bit + digit * 8;
        if (bins[(src[0] >> shift) & 255] == bucket.size()) continue;
        std::uint32_t prefix = 0;
        for (auto &n : bins) {
            const auto count = n;
            n = prefix;
            prefix += count;
        }
        for (std::size_t i = 0; i < bucket.size(); ++i) {
            const auto v = src[i];
            dst[bins[(v >> shift) & 255]++] = v;
        }
        std::swap(src, dst);
    }
    if (src != bucket.data()) std::copy_n(src, bucket.size(), bucket.data());
}

void sort_bucket(Bucket &bucket, Bucket &scratch) {
    if (bucket.size() < 768) {
        std::sort(bucket.begin(), bucket.end());
        return;
    }
    if (std::is_sorted(bucket.begin(), bucket.end())) return;
    if (std::is_sorted(bucket.begin(), bucket.end(), [](auto a, auto b) {
            return (a & source_mask) < (b & source_mask);
        })) {
        // A stable sort by the two target bytes preserves the already sorted
        // source and kind, even when target addresses are fully scattered.
        std::array<std::array<std::uint32_t, 256>, 2> counts{};
        for (const auto v : bucket) {
            ++counts[0][(v >> 35) & 255];
            ++counts[1][(v >> 43) & 255];
        }
        radix(bucket, scratch, counts, 35);
        return;
    }
    constexpr std::size_t max_radix_records = (16u << 20) / sizeof(std::uint64_t);
    if (bucket.size() > max_radix_records) {
        if (Request::token().stop_possible()) {
            unsigned poll=0;
            std::sort(bucket.begin(),bucket.end(),[&](auto a,auto b) {
                if (!(++poll&65535)) Request::check();
                return a<b;
            });
        } else std::sort(bucket.begin(), bucket.end());
        return;
    }
    std::array<std::array<std::uint32_t, 256>, 7> counts{};
    for (const auto v : bucket)
        for (unsigned digit = 0; digit < counts.size(); ++digit)
            ++counts[digit][(v >> (digit * 8)) & 255];
    radix(bucket, scratch, counts, 0);
}
// Generated stubs often have equally spaced source and target addresses.
// Verify the entire block before storing the first source and its stride.
constexpr std::uint32_t stride_flag = UINT32_C(1) << 31;
constexpr std::uint32_t nibble_flag = UINT32_C(1) << 30;

// Nearby instructions often reference nearby data with varying spacing.
// One byte per pair of distances beats even two single-byte varints.
bool pack_nibbles(std::span<const std::uint64_t> records, std::uint8_t *out) {
    if (records.size() < 16) return false;
    const auto first = records.front();
    const auto kind = first & 7;
    auto source = static_cast<std::uint32_t>(first >> 3);
    auto target = first >> 35;
    const auto last_source = static_cast<std::uint32_t>(records.back() >> 3);
    const auto maximum = 15 * (records.size() - 1);
    if ((records.back() >> 35) - target > maximum || last_source < source ||
        last_source - source > maximum || (records.back() & 7) != kind) return false;
    put32(out, source);
    out += 4;
    for (const auto record : records.subspan(1)) {
        const auto next_target = record >> 35;
        const auto next_source = static_cast<std::uint32_t>(record >> 3);
        const auto dt = next_target - target;
        const auto ds = next_source - source;
        if (dt > 15 || ds > 15 || next_source < source || (record & 7) != kind) return false;
        *out++ = static_cast<std::uint8_t>((dt << 4) | ds);
        source = next_source;
        target = next_target;
    }
    return true;
}
// Relative references to distant data can have interleaved sources while
// their source-minus-target displacements stay close to one another.
constexpr std::uint32_t bias_flag = UINT32_C(1) << 29;
bool pack_bias(std::span<const std::uint64_t> records, std::uint8_t *out) {
    if (records.size() < 16) return false;
    const auto first = records.front(), last = records.back();
    const auto kind = first & 7;
    auto target = static_cast<std::uint32_t>(first >> 35);
    if ((last >> 35) - target > 15 * (records.size() - 1) || (last & 7) != kind) return false;
    const auto source = static_cast<std::uint32_t>(first >> 3);
    const auto bias = source - target;
    put32(out, source);
    auto *distances = out + 4;
    auto *targets = distances + records.size() - 1;
    for (std::size_t i = 1; i < records.size(); ++i) {
        const auto v = records[i];
        const auto next = static_cast<std::uint32_t>(v >> 35);
        const auto delta = next - target;
        const auto distance = static_cast<std::uint32_t>(v >> 3) - next - bias;
        // An unsigned range check implements [-128, 127] modulo 2^32.
        if (delta > 15 || distance + 128 > 255 || (v & 7) != kind) return false;
        distances[i - 1] = static_cast<std::uint8_t>(distance);
        if (i & 1) targets[(i - 1) / 2] = static_cast<std::uint8_t>(delta);
        else targets[(i - 1) / 2] |= static_cast<std::uint8_t>(delta << 4);
        target = next;
    }
    return true;
}
bool strided(std::span<const std::uint64_t> records) {
    if (records.size() < 16) return false;
    const auto first = records.front(), delta = records[1] - first;
    if (records[1] <= first || (delta & 7)) return false;
    const auto source = static_cast<std::uint32_t>(first >> 3);
    const auto source_step = static_cast<std::uint32_t>(records[1] >> 3) - source;
    const auto steps = records.size() - 1;
    if (std::uint64_t(source_step) * steps + source > UINT32_MAX ||
        records.back() - first != delta * steps) return false;
    for (std::size_t i = 2; i < steps; ++i)
        if (records[i] != first + delta * i) return false;
    return true;
}

constexpr std::uint32_t offset_flag = UINT32_C(1) << 28;
constexpr std::uint32_t packed_offset_flag = UINT32_C(1) << 27;
constexpr std::uint32_t patched_offset_flag = UINT32_C(1) << 26;
constexpr std::uint32_t linear_targets = UINT32_C(1) << 21;

unsigned varint_bytes(std::uint32_t value) {
    return (std::bit_width(value | 1u) + 6) / 7;
}

// A source interval may have a common instruction stride even when sorting
// by target has permuted all its sources. Prove the proposed stride as each
// quotient is written. A late outlier leaves the byte-aligned codec available.
template<class AcceptRemainder>
bool write_packed_offsets(std::span<const std::uint64_t> records, std::uint32_t low, std::uint32_t scale,
                          unsigned bits, std::uint8_t *out, AcceptRemainder accept) {
    std::uint64_t word = 0;
    unsigned used = 0;
    for (unsigned i = 0; i < records.size(); ++i) {
        const auto offset = static_cast<std::uint32_t>(records[i] >> 3) - low;
        const auto value = scale == 1 ? offset : offset / scale;
        if (!accept(i, offset - value * scale)) return false;
        word |= std::uint64_t(value) << used;
        used += bits;
        if (used >= 32) {
            put32(out, static_cast<std::uint32_t>(word));
            out += 4;
            word >>= 32;
            used -= 32;
        }
    }
    if (used) put32(out, static_cast<std::uint32_t>(word));
    return true;
}

// Mixed instruction widths can leave a few source RVAs off the common grid.
// Store the exact remainder for those positions if it beats the plain frame.
std::size_t pack_patched_offsets(std::span<const std::uint64_t> records, std::uint32_t low, std::uint32_t high,
                                 std::size_t limit, std::uint8_t *out, std::uint32_t &format) {
    for (unsigned start : {0u, 8u}) {
        const auto anchor = static_cast<std::uint32_t>(records[start] >> 3);
        std::uint32_t scale = 0;
        for (unsigned i = start + 1; i < start + 8 && scale != 1; ++i) {
            const auto source = static_cast<std::uint32_t>(records[i] >> 3);
            scale = std::gcd(scale, std::max(source, anchor) - std::min(source, anchor));
        }
        if (scale < 2 || scale > 256) continue;
        const auto bits = std::bit_width(((high - low) / scale) | 1u);
        const auto frame = 8 + 4 * ((records.size() * bits + 31) / 32);
        if (frame + 2 >= limit) continue;
        const auto common = (anchor - low) % scale;
        auto pos = frame + 2;
        const bool fits = write_packed_offsets(records, low, scale, bits, out + 8, [&](unsigned i, unsigned remainder) {
            if (remainder == common) return true;
            if (pos + 2 >= limit) return false;
            out[pos++] = static_cast<std::uint8_t>(i);
            out[pos++] = static_cast<std::uint8_t>(remainder);
            return true;
        });
        if (!fits) continue;
        put32(out + 4, scale);
        format = packed_offset_flag | ((bits - 1) << 9);
        if (pos == frame + 2) return frame;
        format |= patched_offset_flag;
        out[frame] = static_cast<std::uint8_t>(common);
        out[frame + 1] = static_cast<std::uint8_t>((pos - frame - 2) / 2);
        return pos;
    }
    return 0;
}

// Sorting by a distant data address can permute an entire region of source
// RVAs. Store their offsets from a common base, with independent target gaps.
std::size_t pack_offsets(std::span<const std::uint64_t> records, std::uint32_t base,
                         std::uint8_t *out, std::uint32_t &format) {
    const auto n = records.size();
    const auto kind = static_cast<unsigned>(records.front() & 7);
    const auto first = static_cast<std::uint32_t>(records.front() >> 35);
    const auto last = static_cast<std::uint32_t>(records.back() >> 35);
    if (n < 16 || (records.back() & 7) != kind || last - first < n - 1) return 0;
    const auto step = static_cast<std::uint32_t>(records[1] >> 35) - first;
    std::uint32_t low = UINT32_MAX, high = 0, prev = first;
    bool linear = true;
    std::size_t gaps = 0, legacy_min = n;
    for (std::size_t i = 0; i < n; ++i) {
        const auto record = records[i];
        const auto target = static_cast<std::uint32_t>(record >> 35);
        const auto source = static_cast<std::uint32_t>(record >> 3);
        const auto delta = target - prev;
        if ((record & 7) != kind || (i && !delta)) return 0;
        if (i) {
            linear &= delta == step;
            gaps += varint_bytes(delta);
        }
        low = std::min(low, source);
        high = std::max(high, source);
        const auto distance = source - (base + target);
        legacy_min += varint_bytes((distance << 1) ^ (0u - (distance >> 31)));
        prev = target;
    }
    const auto width = (std::bit_width((high - low) | 1u) + 7) / 8;
    // Each store is four bytes. Narrow fields overlap the next field, with
    // one full final word so every read fits even at the end of a mapped run.
    const auto byte_frame = 8 + (n - 1) * width;
    const auto gap_size = linear ? 0 : gaps;
    std::uint32_t scale = high - low;
    for (std::size_t i = 0; i < 8 && scale > 1; ++i)
        scale = std::gcd(scale, static_cast<std::uint32_t>(records[i] >> 3) - low);
    scale = std::max(scale, 1u);
    std::size_t frame = byte_frame;
    auto frame_format = offset_flag | ((width - 1) << 19);
    for (;;) {
        const auto bits = std::bit_width(((high - low) / scale) | 1u);
        const auto packed_frame = 8 + 4 * ((n * bits + 31) / 32);
        if (scale == 1 && legacy_min > gap_size) {
            const auto limit = std::min({byte_frame, packed_frame, legacy_min - gap_size});
            if (auto bytes = pack_patched_offsets(records, low, high, limit, out, frame_format)) {
                frame = bytes;
                break;
            }
        }
        if (packed_frame >= byte_frame || packed_frame + gap_size >= legacy_min) break;
        if (write_packed_offsets(records, low, scale, bits, out + 8, [](unsigned, unsigned remainder) { return !remainder; })) {
            put32(out + 4, scale);
            frame_format = packed_offset_flag | ((bits - 1) << 9);
            frame = packed_frame;
            break;
        }
        scale = 1; // Recalculate the size without a stride after an outlier.
    }
    if (frame == byte_frame) {
        if (frame + gap_size >= legacy_min) return 0;
        auto *source_out = out + 4;
        for (const auto record : records) {
            put32(source_out, static_cast<std::uint32_t>(record >> 3) - low);
            source_out += width;
        }
    }
    put32(out, low);
    if (!linear) {
        auto *gap_out = out + frame;
        prev = first;
        for (const auto record : records.subspan(1)) {
            const auto target = static_cast<std::uint32_t>(record >> 35);
            varint(gap_out, target - prev);
            prev = target;
        }
    }
    format = frame_format | (linear ? linear_targets : 0) | (kind << 16) | static_cast<std::uint32_t>(n);
    return frame + gap_size;
}

void write_header(std::uint8_t *out, std::string_view signature, const Stats &s, std::uint32_t refs,
                  std::uint32_t groups) {
    std::memcpy(out, signature.data(), signature.size());
    const std::array<std::uint32_t, 13> fields{s.instructions, s.stops, s.stop, refs, s.rows, s.table_rows, groups,
        s.unresolved_calls, s.unresolved_jumps, s.issues, s.exports, s.tls, s.guard};
    for (std::size_t i = 0; i < fields.size(); ++i) put32(out + 8 + i * 4, fields[i]);
}

void add_plan(std::uint32_t id, const Bucket &records, Bytes &rows, Bytes &pool, std::size_t earlier = 0);
struct RunPlans {
    std::span<const std::uint8_t> literal;
    Bytes &rows, &pool;
    std::size_t earlier;
};
Bytes encode(std::vector<Bucket> &buckets, const Stats &s, std::uint32_t count, std::size_t previous_bytes,
             std::uint32_t first_bucket = 0, RunPlans *plans = nullptr) {
    std::size_t groups = 0;
    for (const auto &bucket : buckets) groups += (bucket.size() + group - 1) / group;
    const auto directory = index_header_size + groups * slot;
    Bytes out;
    if (previous_bytes) {
        // Adjacent parts often have similar density. A little spare room
        // avoids relocating a multi-megabyte buffer for a handful of bytes.
        const auto estimate = std::uint64_t(previous_bytes) * count / run_edges;
        out.reserve(std::max(directory, static_cast<std::size_t>(estimate + estimate / 64)));
    } else out.reserve(directory + std::size_t(count) * 4);
    out.resize(directory);
    write_header(out.data(), magic, s, count, static_cast<std::uint32_t>(groups));
    std::size_t written = 0;
    Bucket scratch;
    // Three bytes for the tagged 16-bit target delta, five for the source.
    std::array<std::uint8_t, group * 8> encoded;
    std::size_t row = index_header_size;
    for (std::size_t id = 0; id < buckets.size(); ++id) {
        if (!(id&255)) Request::check();
        auto &bucket = buckets[id];
        if (bucket.empty()) continue;
        // A whole target range may already be a single arithmetic progression.
        // One proof covers sorting and every full or partial group in that range.
        const bool regular_bucket = strided(bucket);
        if (!regular_bucket) sort_bucket(bucket, scratch);
        const auto base = static_cast<std::uint32_t>((first_bucket + id) << bucket_shift);
        bool uses_image = false;
        auto target_of = [base](std::uint64_t v) { return base | static_cast<std::uint32_t>(v >> 35); };
        for (std::size_t i = 0; i < bucket.size(); i += group) {
            if (!(i&65535)) Request::check();
            const auto end = std::min(i + group, bucket.size());
            const auto start = written;
            auto target = target_of(bucket[i]);
            put32(out.data() + row, target);
            std::uint32_t source = 0;
            auto *write = encoded.data();
            std::uint32_t format = 0;
            const auto records = std::span<const std::uint64_t>(bucket).subspan(i, end - i);
            if (records.size() >= 16 && (regular_bucket || strided(records))) {
                const auto first_source = static_cast<std::uint32_t>(bucket[i] >> 3);
                put32(write, first_source);
                put32(write + 4, static_cast<std::uint32_t>(bucket[i + 1] >> 3) - first_source);
                write += 8;
                format = stride_flag | (static_cast<std::uint32_t>(bucket[i] & 7) << 16) |
                         static_cast<std::uint32_t>(end - i);
                target = target_of(bucket[end - 1]);
            } else if (pack_nibbles(records, write)) {
                write += 4 + records.size() - 1;
                format = nibble_flag | (static_cast<std::uint32_t>(bucket[i] & 7) << 16) |
                         static_cast<std::uint32_t>(records.size());
                target = target_of(records.back());
            } else if (pack_bias(records, write)) {
                write += 4 + records.size() - 1 + records.size() / 2;
                format = bias_flag | (static_cast<std::uint32_t>(records.front() & 7) << 16) |
                         static_cast<std::uint32_t>(records.size());
                target = target_of(records.back());
            } else if (const auto bytes = plans && !plans->literal[id] ?
                       pack_source_set(records, std::span(encoded).first(2 * records.size()), format) : 0; bytes) {
                out[7] = '9';
                uses_image = true;
                write += bytes;
                target = target_of(records.back());
            } else if (const auto bytes = pack_offsets(records, base, write, format); bytes) {
                write += bytes;
                target = target_of(records.back());
            } else {
                for (std::size_t j = i; j < end; ++j) {
                    const auto record = bucket[j];
                    const auto next = target_of(record);
                    const auto from = static_cast<std::uint32_t>(record >> 3);
                    const auto dt = next - target;
                    varint(write, (dt << 3) | static_cast<std::uint32_t>(record & 7));
                    if (j == i || dt) {
                        // Zigzag the signed distance within the 32-bit RVA space.
                        const auto delta = from - next;
                        varint(write, (delta << 1) ^ (0u - (delta >> 31)));
                    } else {
                        varint(write, from - source);
                    }
                    target = next;
                    source = from;
                }
            }
            const auto n = static_cast<std::size_t>(write - encoded.data());
            out.insert(out.end(), encoded.data(), write);
            written += n;
            put32(out.data() + row + 4, target);
            put32(out.data() + row + 8, static_cast<std::uint32_t>(start));
            put32(out.data() + row + 12, format ? format : static_cast<std::uint32_t>(n));
            row += slot;
        }
        if (uses_image) add_plan(base >> bucket_shift, bucket, plans->rows, plans->pool, plans->earlier);
        Bucket().swap(bucket);
    }
    return out;
}


constexpr std::string_view set_magic = "ARXSET01";
constexpr std::size_t set_header_size = index_header_size + 4;
constexpr std::string_view directory_magic = "DFAXDIR2", old_directory_magic = "DFAXDIR1", region_magic = "DFAXREG1";
constexpr std::size_t bitmap_size = (UINT64_C(1) << (32 - bucket_shift)) / 8;
constexpr std::size_t directory_size = set_header_size + bitmap_size + 64;
constexpr std::size_t plan_table = set_header_size + bitmap_size, plan_row = 20 + 64;
constexpr std::size_t directory_limit = xref_file_limit / 16;
constexpr std::uint32_t plan_record_limit = run_edges / 8;
constexpr std::uint64_t scan_byte_limit = 64u << 20;
constexpr std::size_t region_header_size = set_header_size + 4;
struct BadIndex {};

unsigned unpack_offsets(std::uint32_t format, std::uint32_t first, std::uint32_t last,
                        std::span<const std::uint8_t> data, std::array<std::uint64_t, group> &keys) {
    const bool packed = (format & packed_offset_flag) != 0;
    const auto allowed = packed ? (packed_offset_flag | patched_offset_flag | linear_targets | 0x73fffu) : (offset_flag | 0x3fffffu);
    const auto count = format & (packed ? 0x1ffu : 0xffffu), kind = (format >> 16) & 7;
    const auto width = packed ? 1 + ((format >> 9) & 31) : 8 * (1 + ((format >> 19) & 3));
    const bool linear = (format & linear_targets) != 0;
    if ((format & ~allowed) || count < 16 || count > group || kind >= labels.size() ||
        last - first < count - 1 || (linear && (last - first) % (count - 1))) throw BadIndex{};
    std::size_t pos = 8 + (packed ? 4 * ((count * width + 31) / 32) : (count - 1) * (width / 8));
    if (pos > data.size()) throw BadIndex{};
    const auto low = read32(data.data()), mask = UINT32_MAX >> (32 - width);
    const auto scale = packed ? read32(data.data() + 4) : 1;
    if (!scale) throw BadIndex{};
    unsigned common = 0;
    std::span<const std::uint8_t> patches;
    if (format & patched_offset_flag) {
        if (scale < 2 || scale > 256 || data.size() - pos < 2) throw BadIndex{};
        common = data[pos++];
        const auto n = data[pos++];
        if (common >= scale || !n || n >= count || n * 2u > data.size() - pos) throw BadIndex{};
        patches = data.subspan(pos, n * 2u);
        pos += patches.size();
    }
    const auto *in = data.data() + (packed ? 8 : 4);
    std::uint64_t word = 0;
    unsigned used = 0;
    auto target = first;
    const auto step = (last - first) / (count - 1);
    for (unsigned i = 0; i < count; ++i) {
        if (i) {
            auto delta = step;
            if (!linear && (!take(data, pos, delta) || !delta || delta > last - target)) throw BadIndex{};
            target += delta;
        }
        std::uint32_t value;
        if (packed) {
            if (used < width) {
                word |= std::uint64_t(read32(in)) << used;
                in += 4;
                used += 32;
            }
            value = static_cast<std::uint32_t>(word) & mask;
            word >>= width;
            used -= width;
        } else {
            value = read32(in) & mask;
            in += width / 8;
        }
        auto remainder = common;
        if (!patches.empty() && patches[0] == i) {
            remainder = patches[1];
            if (remainder >= scale || remainder == common) throw BadIndex{};
            patches = patches.subspan(2);
        }
        const auto offset = std::uint64_t(value) * scale + remainder;
        if (offset > UINT32_MAX - low) throw BadIndex{};
        keys[i] = (std::uint64_t(target & bucket_mask) << 35) | ((low + offset) << 3) | kind;
    }
    if (target != last || pos != data.size() || word || !patches.empty()) throw BadIndex{};
    return count;
}

Stats read_stats(const std::uint8_t *p) {
    const auto stop = read32(p + 16);
    if (stop != Complete && stop != BitmapIO && stop != EdgeIO && stop != PredecessorIO) throw BadIndex{};
    return {read32(p + 8), read32(p + 12), read32(p + 20), read32(p + 24), read32(p + 28),
            static_cast<Stop>(stop), read32(p + 36), read32(p + 40), read32(p + 44),
            read32(p + 48), read32(p + 52), read32(p + 56)};
}

struct Block {
    std::array<std::uint64_t, group> keys{};
    std::uint64_t base = 0, stride = 0;
    unsigned count = 0;
    bool regular = false;

    std::uint64_t at(unsigned i) const { return regular ? base + i * stride : keys[i]; }
    unsigned lower(std::uint64_t value) const {
        if (!regular) return static_cast<unsigned>(std::lower_bound(keys.begin(), keys.begin() + count, value) - keys.begin());
        if (value <= base) return 0;
        if (value > at(count - 1)) return count;
        return static_cast<unsigned>(1 + (value - 1 - base) / stride);
    }
    void read(const std::uint8_t *row, std::span<const std::uint8_t> payload, const Image *image, std::uint32_t ordinal = 0) {
        const auto first = read32(row), last = read32(row + 4), off = read32(row + 8), format = read32(row + 12);
        if (off > payload.size() || last < first || (first >> bucket_shift) != (last >> bucket_shift))
            throw BadIndex{};
        const auto block = payload.subspan(off);
        const auto tag = [](std::uint32_t target, std::uint32_t source, unsigned kind) {
            return (std::uint64_t(target & bucket_mask) << 35) | (std::uint64_t(source) << 3) | kind;
        };
        regular = (format & stride_flag) != 0;
        if (format & source_set_flag) {
            if (!image) throw BadIndex{};
            if (format & shared_source_flag) {
                if (block.size() != 12) throw BadIndex{};
                const auto back = read32(block.data());
                if (!back || back > ordinal) throw BadIndex{};
                const auto *original = row - std::size_t(back) * slot;
                const auto start = read32(original + 8), end = read32(original + slot + 8);
                if (read32(original + 12) != (format ^ shared_source_flag) || start > end || end > off ||
                    end - start < 12 || end - start > group * 8) throw BadIndex{};
                std::array<std::uint8_t, group * 8> frame;
                std::memcpy(frame.data(), payload.data() + start, end - start);
                std::memcpy(frame.data(), block.data() + 4, 4);
                std::memcpy(frame.data() + 8, block.data() + 8, 4);
                count = unpack_source_set(*image, first, last, format ^ shared_source_flag,
                                          std::span(frame).first(end - start), keys);
            } else count = unpack_source_set(*image, first, last, format, block, keys);
            if (!count) throw BadIndex{};
            return;
        }
        if (regular || (format & nibble_flag)) {
            count = format & 0xffff;
            const auto kind = (format & ~(regular ? stride_flag : nibble_flag)) >> 16;
            if (count < 16 || count > group || kind >= labels.size()) throw BadIndex{};
            if (regular) {
                if (block.size() < 8 || (last - first) % (count - 1)) throw BadIndex{};
                const auto source = read32(block.data()), step = read32(block.data() + 4);
                if (std::uint64_t(step) * (count - 1) + source > UINT32_MAX) throw BadIndex{};
                base = tag(first, source, kind);
                stride = (std::uint64_t((last - first) / (count - 1)) << 35) | (std::uint64_t(step) << 3);
                return;
            }
            if (block.size() < count + 3) throw BadIndex{};
            auto source = read32(block.data()), target = first;
            keys[0] = tag(target, source, kind);
            for (unsigned i = 1; i < count; ++i) {
                const unsigned delta = block[3 + i], dt = delta >> 4, ds = delta & 15;
                if (dt > last - target || ds > UINT32_MAX - source) throw BadIndex{};
                target += dt;
                source += ds;
                keys[i] = tag(target, source, kind);
            }
            if (target != last) throw BadIndex{};
            return;
        }
        if (format & bias_flag) {
            count = format & 0xffff;
            const auto kind = (format & ~bias_flag) >> 16;
            if (count < 16 || count > group || kind >= labels.size() || block.size() < 3 + count + count / 2)
                throw BadIndex{};
            auto target = first;
            const auto source = read32(block.data()), bias = source - target;
            keys[0] = tag(target, source, kind);
            const auto *distances = block.data() + 4, *targets = distances + count - 1;
            for (unsigned i = 1; i < count; ++i) {
                const unsigned packed = targets[(i - 1) / 2];
                const auto dt = (i & 1) ? (packed & 15) : (packed >> 4);
                if (dt > last - target) throw BadIndex{};
                target += dt;
                const auto distance = std::int32_t(distances[i - 1] ^ 128) - 128;
                keys[i] = tag(target, target + bias + static_cast<std::uint32_t>(distance), kind);
                if (keys[i] < keys[i - 1]) throw BadIndex{};
            }
            if (target != last) throw BadIndex{};
            return;
        }
        if (format & (offset_flag | packed_offset_flag)) {
            count = unpack_offsets(format, first, last, block, keys);
            return;
        }
        if (!format || format > group * 8 || format > block.size()) throw BadIndex{};
        const auto bytes = block.first(format);
        std::uint32_t target = first, source = 0;
        count = 0;
        for (std::size_t pos = 0; pos < bytes.size();) {
            std::uint32_t token, ds;
            if (count == group || !take(bytes, pos, token) || !take(bytes, pos, ds)) throw BadIndex{};
            const auto dt = token >> 3, kind = token & 7;
            if (kind >= labels.size() || dt > last - target || (!count && dt)) throw BadIndex{};
            target += dt;
            if (!count || dt) source = target + ((ds >> 1) ^ (0u - (ds & 1)));
            else {
                if (ds > UINT32_MAX - source) throw BadIndex{};
                source += ds;
            }
            const auto key = tag(target, source, kind);
            if (count && key < keys[count - 1]) throw BadIndex{};
            keys[count++] = key;
        }
        if (target != last) throw BadIndex{};
    }
};

// Within a run all interior groups for a single target have exactly 256 rows.
// Only the two boundary groups need decoding to count matches or jump to a rank.
class Hits {
public:
    std::uint64_t first_key = 0, last_key = 0;
    std::uint32_t count = 0;
    std::uint32_t gap_end = 0;

    void open(std::span<const std::uint8_t> data, std::uint32_t wanted, const Image *image) {
        if (data.size() < index_header_size || !run_signature(data.data())) throw BadIndex{};
        image_ = data[7] == '9' ? image : nullptr;
        const auto groups = read32(data.data() + 32);
        if (groups > (data.size() - index_header_size) / slot) throw BadIndex{};
        groups_ = groups;
        rows_ = data.data() + index_header_size;
        payload_ = data.subspan(index_header_size + groups * slot);
        if (!groups || wanted > read32(row(groups - 1) + 4)) {
            gap_end=UINT32_MAX;
            return;
        }
        if (wanted < read32(rows_)) {
            gap_end=read32(rows_);
            return;
        }
        std::uint32_t lo = 0, hi = groups;
        while (lo < hi) {
            const auto mid = lo + (hi - lo) / 2;
            if (read32(row(mid) + 4) < wanted) lo = mid + 1;
            else hi = mid;
        }
        if (lo == groups) return;
        if (read32(row(lo)) > wanted) {
            gap_end=read32(row(lo));
            return;
        }
        first_row_ = lo;
        auto end_row = lo;
        if (lo + 1 < groups && read32(row(lo + 1)) <= wanted) {
            hi = groups - 1;
            while (lo < hi) {
                const auto mid = lo + (hi - lo + 1) / 2;
                if (read32(row(mid)) <= wanted) lo = mid;
                else hi = mid - 1;
            }
            end_row = lo;
        }
        wanted_ = std::uint64_t(wanted & bucket_mask) << 35;
        load(first_row_);
        begin_ = block_.lower(wanted_);
        if (begin_ == block_.count) return;
        if ((block_.at(begin_) & ~source_mask) != wanted_) {
            gap_end=(wanted & ~bucket_mask) | static_cast<std::uint32_t>(block_.at(begin_) >> 35);
            return;
        }
        first_key = block_.at(begin_) & source_mask;
        if (first_row_ != end_row && block_.count != group) throw BadIndex{};
        load(end_row);
        const auto end = block_.lower(wanted_ + source_mask + 1);
        if (!end || (block_.at(end - 1) & ~source_mask) != wanted_) throw BadIndex{};
        last_key = block_.at(end - 1) & source_mask;
        const auto extent = std::uint64_t(end_row - first_row_) * group + end - begin_;
        if (extent > run_edges || last_key < first_key) throw BadIndex{};
        count = static_cast<std::uint32_t>(extent);
    }
    std::uint64_t at(std::uint32_t i) {
        const auto ordinal = begin_ + i;
        load(first_row_ + ordinal / group);
        const auto offset = static_cast<unsigned>(ordinal % group);
        if (offset >= block_.count) throw BadIndex{};
        const auto key = block_.at(offset);
        if ((key & ~source_mask) != wanted_) throw BadIndex{};
        return key & source_mask;
    }
    std::uint32_t below(std::uint64_t key, std::uint32_t lo, std::uint32_t hi) {
        if (key <= first_key) return lo;
        if (key > last_key) return hi;
        while (lo < hi) {
            const auto mid = lo + (hi - lo) / 2;
            if (at(mid) < key) lo = mid + 1;
            else hi = mid;
        }
        return lo;
    }

private:
    const std::uint8_t *rows_ = nullptr;
    const Image *image_ = nullptr;
    std::span<const std::uint8_t> payload_;
    std::uint64_t wanted_ = 0;
    std::uint32_t groups_ = 0, first_row_ = 0, cached_ = UINT32_MAX, begin_ = 0;
    Block block_;
    const std::uint8_t *row(std::size_t i) const { return rows_ + i * slot; }
    void load(std::uint32_t i) {
        if (i != cached_) {
            if (i >= groups_) throw BadIndex{};
            const auto end = i + 1 < groups_ ? read32(row(i + 1) + 8) : payload_.size();
            if (end > payload_.size()) throw BadIndex{};
            block_.read(row(i), payload_.first(end), image_, i);
            cached_ = i;
        }
    }
};

void emit(NativeAnswer &out, std::uint64_t key) {
    out.lines.push_back({static_cast<std::uint32_t>(key >> 3), labels[key & 7]});
}

void merge_pair(Hits &a, Hits &b, std::uint32_t skip, std::uint32_t take_count, NativeAnswer &out) {
    // Partition the skipped prefix by ordinal. Both halves are already in
    // source/kind order, so one binary search locates both starting positions.
    auto lo = skip > b.count ? skip - b.count : 0u;
    auto hi = std::min(a.count, skip);
    while (lo < hi) {
        const auto mid = lo + (hi - lo) / 2;
        if (a.at(mid) < b.at(skip - mid - 1)) lo = mid + 1;
        else hi = mid;
    }
    auto left = lo, right = skip - lo;
    auto head = [](Hits &hits, std::uint32_t pos) {
        return pos < hits.count ? hits.at(pos) : UINT64_MAX;
    };
    auto x = head(a, left), y = head(b, right);
    while (take_count) {
        if (x <= y) {
            emit(out, x);
            if (!--take_count) break;
            x = head(a, ++left);
        } else {
            emit(out, y);
            if (!--take_count) break;
            y = head(b, ++right);
        }
    }
}

struct RankRange { std::uint32_t lo, hi, cut; };

std::vector<RankRange> seek_page(std::span<Hits *> spans, std::uint64_t skip) {
    std::uint64_t total = 0;
    for (const auto *s : spans) total += s->count;
    std::vector<RankRange> ranks;
    ranks.reserve(spans.size());
    auto remaining = skip;
    for (const auto *s : spans) {
        const auto others = total - s->count;
        const auto lo = skip > others ? static_cast<std::uint32_t>(skip - others) : 0u;
        const auto hi = static_cast<std::uint32_t>(std::min<std::uint64_t>(skip, s->count));
        ranks.push_back({lo, hi, lo});
        remaining -= lo;
    }
    while (remaining) {
        std::size_t pivot_run = 0, active = 0;
        std::uint32_t widest = 0;
        for (std::size_t i = 0; i < ranks.size(); ++i) {
            const auto width = ranks[i].hi - ranks[i].lo;
            if (width) ++active;
            if (width > widest) { widest = width; pivot_run = i; }
        }
        if (active <= 1) {
            if (remaining > widest) throw BadIndex{};
            ranks[pivot_run].lo += static_cast<std::uint32_t>(remaining);
            break;
        }
        // Partition on an actual reference. The widest remaining interval
        // halves at each pass. Break equal source/kind keys by run, then by
        // ordinal, so even repeated identical keys make progress.
        const auto mid = ranks[pivot_run].lo + widest / 2;
        const auto pivot = spans[pivot_run]->at(mid);
        std::uint64_t before = 0;
        for (std::size_t i = 0; i < ranks.size(); ++i) {
            auto &r = ranks[i];
            r.cut = i == pivot_run ? mid : spans[i]->below(pivot + (i < pivot_run), r.lo, r.hi);
            before += r.cut - r.lo;
        }
        if (before > remaining) {
            for (auto &r : ranks) r.hi = r.cut;
        } else {
            for (auto &r : ranks) r.lo = r.cut;
            if (before == remaining) break;
            ++ranks[pivot_run].lo;
            remaining -= before + 1;
        }
    }
    return ranks;
}

void merge_hits(std::span<Hits *> spans, std::uint64_t skip, std::uint32_t take_count, NativeAnswer &out) {
    if (!take_count) return;
    if (spans.size() == 1) {
        for (std::uint32_t i = 0; i < take_count; ++i) emit(out, spans[0]->at(static_cast<std::uint32_t>(skip) + i));
        return;
    }
    if (spans.size() == 2) {
        merge_pair(*spans[0], *spans[1], static_cast<std::uint32_t>(skip), take_count, out);
        return;
    }
    struct Head { std::uint64_t key; Hits *hits; std::uint32_t ordinal; };
    const auto later = [](const Head &a, const Head &b) { return a.key > b.key; };
    std::vector<RankRange> ranks;
    if (skip >= group) {
        ranks = seek_page(spans, skip);
        skip = 0;
    }
    std::vector<Head> heap;
    heap.reserve(spans.size());
    for (std::size_t i = 0; i < spans.size(); ++i) {
        auto *s = spans[i];
        const auto pos = ranks.empty() ? 0u : ranks[i].lo;
        if (pos < s->count) heap.push_back({s->at(pos), s, pos});
    }
    std::make_heap(heap.begin(), heap.end(), later);
    while (take_count) {
        if (heap.empty()) throw BadIndex{};
        std::pop_heap(heap.begin(), heap.end(), later);
        auto &head = heap.back();
        if (skip) --skip;
        else {
            emit(out, head.key);
            if (!--take_count) break;
        }
        if (++head.ordinal == head.hits->count) heap.pop_back();
        else {
            head.key = head.hits->at(head.ordinal);
            std::push_heap(heap.begin(), heap.end(), later);
        }
    }
}
// Direct-call pages rank only matching packed records. Read one extra
// matching record for continuation without materializing all target hits.
void direct_calls(std::span<Hits> spans,std::uint32_t limit,std::uint32_t skip,NativeAnswer &out) {
    struct Head { Hits *hits; std::uint32_t next=0; std::uint64_t key=0; };
    const auto advance=[](Head &h) {
        while (h.next<h.hits->count) {
            const auto key=h.hits->at(h.next++);
            if ((key&7)==Call) {h.key=key; return true;}
        }
        return false;
    };
    const auto later=[](const Head &a,const Head &b) {return a.key>b.key;};
    std::vector<Head> heap;
    heap.reserve(spans.size());
    for (auto &hits:spans) {
        Head head{&hits};
        if (advance(head)) heap.push_back(head);
    }
    std::make_heap(heap.begin(),heap.end(),later);
    while (!heap.empty()) {
        std::pop_heap(heap.begin(),heap.end(),later);
        auto &head=heap.back();
        if (skip) --skip;
        else if (out.lines.size()==limit) {out.limited=true; return;}
        else emit(out,head.key);
        if (advance(head)) std::push_heap(heap.begin(),heap.end(),later);
        else heap.pop_back();
    }
}
using View = std::span<const std::uint8_t>;
// Hash and write in the usual byte order, but return to the stop check
// regularly even when a single run is hundreds of megabytes.
void consume_view(View data,std::ostream *out,Sha256Hasher *hasher=nullptr,mz_ulong *crc=nullptr) {
    while (!data.empty()) {
        Request::check();
        const auto block=data.first(std::min<std::size_t>(data.size(),1u<<20));
        if (hasher) hasher->update(block);
        if (crc) *crc=mz_crc32(*crc,block.data(),block.size());
        if (out && !out->write(reinterpret_cast<const char *>(block.data()),
                                static_cast<std::streamsize>(block.size()))) break;
        data=data.subspan(block.size());
    }
}
std::string digest_view(View data) {
    Sha256Hasher hasher;
    consume_view(data,nullptr,&hasher);
    return hasher.finish();
}

constexpr std::uint32_t region_end(std::uint32_t target) {
    const auto last=target | bucket_mask;
    return last==UINT32_MAX ? last : last+1;
}

NativeAnswer lookup(const Stats &stats, std::span<const View> parts, std::uint32_t wanted, std::uint32_t limit,
                    std::uint32_t skip, const Image *image, Detail detail, Selection selection) {
    NativeAnswer answer;
    describe(answer, stats, detail);
    // A lookup can be backed by just one recovered region. Never extend
    // the negative result beyond that region, even on the last run.
    answer.xref_gap_end=region_end(wanted);
    if (parts.size() == 1) {
        Hits hits;
        hits.open(parts.front(), wanted, image);
        answer.xref_gap_end=std::min(answer.xref_gap_end,hits.gap_end);
        if (selection==Selection::DirectCalls) {
            if (skip<hits.count) direct_calls({&hits,1},limit,skip,answer);
            return answer;
        }
        if (skip < hits.count) {
            const auto take_count = std::min(limit, hits.count - skip);
            for (std::uint32_t i = 0; i < take_count; ++i) emit(answer, hits.at(skip + i));
            answer.limited = take_count < hits.count - skip;
        }
        return answer;
    }

    std::vector<Hits> matches;
    std::uint64_t total = 0;
    for (const auto part : parts) {
        auto &hits = matches.emplace_back();
        hits.open(part, wanted, image);
        answer.xref_gap_end=std::min(answer.xref_gap_end,hits.gap_end);
        if (hits.count) total += hits.count;
        else matches.pop_back();
    }
    if (skip >= total) return answer;
    if (selection==Selection::DirectCalls) {
        direct_calls(matches,limit,skip,answer);
        return answer;
    }
    answer.limited = total - skip > limit;
    if (!limit) return answer;
    std::vector<Hits *> order;
    order.reserve(matches.size());
    for (auto &s : matches) order.push_back(&s);
    std::sort(order.begin(), order.end(), [](const Hits *a, const Hits *b) { return a->first_key < b->first_key; });
    for (std::size_t i = 0; i < order.size() && answer.lines.size() < limit;) {
        auto end = i + 1;
        auto high = order[i]->last_key;
        std::uint64_t count = order[i]->count;
        while (end < order.size() && order[end]->first_key <= high) {
            high = std::max(high, order[end]->last_key);
            count += order[end++]->count;
        }
        if (skip >= count) skip -= static_cast<std::uint32_t>(count);
        else {
            const auto take_count = std::min<std::uint64_t>(count - skip, limit - answer.lines.size());
            merge_hits(std::span(order).subspan(i, end - i), skip, static_cast<std::uint32_t>(take_count), answer);
            skip = 0;
        }
        i = end;
    }
    return answer;
}
} // namespace

void EncodedIndex::Part::find_shared(View run) {
    if (run[7] != '9') return;
    const auto groups = read32(run.data() + 32);
    const auto rows = run.subspan(index_header_size, std::size_t(groups) * slot);
    const auto data = run.subspan(index_header_size + rows.size());
    auto field = [&](unsigned i, unsigned offset) { return read32(rows.data() + i * slot + offset); };
    auto frame = [&](unsigned i) {
        const auto begin = field(i, 8);
        const auto end = i + 1 == groups ? data.size() : field(i + 1, 8);
        return data.subspan(begin, end - begin);
    };
    std::vector<std::uint32_t> table(std::bit_ceil(2u * groups));
    const auto shift = 32 - std::countr_zero(static_cast<unsigned>(table.size()));
    for (unsigned i = 0; i < groups; ++i) {
        if (!(i&4095)) Request::check();
        const auto format = field(i, 12);
        if (!(format & source_set_flag)) continue;
        const auto f = frame(i);
        // A collision can only miss a sharing opportunity. Compare every
        // layout byte before replacing it with a reference to the earlier row.
        const auto h = read32(f.data() + 12) ^ std::rotl(read32(f.data() + f.size() / 2), 11) ^
                       std::rotl(read32(f.data() + f.size() - 4), 19) ^ format;
        auto &entry = table[(h * 0x9e3779b1u) >> shift];
        if (entry && field(entry - 1, 12) == format) {
            const auto prior = frame(entry - 1);
            if (prior.size() == f.size() && read32(prior.data() + 4) == read32(f.data() + 4) &&
                !std::memcmp(prior.data() + 12, f.data() + 12, f.size() - 12)) {
                shared.emplace_back(i, i - (entry - 1));
                savings += f.size() - 12;
                continue;
            }
        }
        entry = i + 1;
    }
}

std::vector<std::uint8_t> EncodedIndex::Part::compact() const {
    const auto run = bytes();
    const auto groups = read32(run.data() + 32);
    const auto header = index_header_size + std::size_t(groups) * slot;
    Bytes out(disk_size());
    std::memcpy(out.data(), run.data(), header);
    auto next = shared.begin();
    std::size_t written = header;
    for (unsigned i = 0; i < groups; ++i) {
        if (!(i&4095)) Request::check();
        const auto row = index_header_size + i * slot;
        const auto begin = header + read32(run.data() + row + 8);
        const auto end = i + 1 == groups ? run.size() : header + read32(run.data() + row + slot + 8);
        put32(out.data() + row + 8, static_cast<std::uint32_t>(written - header));
        if (next != shared.end() && next->first == i) {
            put32(out.data() + row + 12, read32(run.data() + row + 12) | shared_source_flag);
            put32(out.data() + written, next->second);
            std::memcpy(out.data() + written + 4, run.data() + begin, 4);
            std::memcpy(out.data() + written + 8, run.data() + begin + 8, 4);
            written += 12;
            ++next;
        } else {
            std::memcpy(out.data() + written, run.data() + begin, end - begin);
            written += end - begin;
        }
    }
    return out;
}

bool EncodedIndex::flush(std::vector<Bucket> &buckets, std::uint32_t count, bool final, std::uint32_t first_bucket,
                         std::span<const std::uint8_t> literal, const Stats *snapshot) {
    const auto previous = parts_.empty() ? 0 : parts_.back().bytes().size();
    const bool use_image = source_ && literal.size() == buckets.size() && (count == run_edges || !parts_.empty());
    auto &part = parts_.emplace_back();
    RunPlans plans{literal, part.plan_rows, part.plan_pool, plan_bytes_};
    auto bytes = encode(buckets, snapshot ? *snapshot : stats, count, previous, first_bucket, use_image ? &plans : nullptr);
    Request::check();
    plan_bytes_ += part.plan_rows.size() + part.plan_pool.size();
    part.find_shared(bytes);
    resident_ += part.shared.capacity() * sizeof(part.shared[0]);
    // Keep common inputs in memory until publication. Spill completed runs
    // once their encoded data and reconstruction plans fill the resident budget.
    constexpr std::size_t resident_limit = 128u << 20;
    const auto room = resident_limit - std::min(resident_limit, resident_ + plan_bytes_);
    const bool spill = !final && bytes.size() > room;
    if (spill && part.mapping.store(bytes)) return true;
    const auto spare = bytes.capacity() - bytes.size();
    const bool over_budget = !final && bytes.capacity() > room;
    const bool oversized = spare > (64u << 10) && (spare > bytes.size() || (!final && spare > bytes.size() / 8));
    if (spare && (oversized || over_budget)) bytes.shrink_to_fit();
    resident_ += bytes.capacity();
    part.memory = std::move(bytes);
    return !spill;
}

NativeAnswer EncodedIndex::find(std::uint32_t target, std::uint32_t limit, std::uint32_t skip, Detail detail, Selection selection) const {
    if (parts_.size() == 1) {
        const auto view = parts_.front().bytes();
        return lookup(stats, {&view, 1}, target, limit, skip, source_, detail, selection);
    }
    std::vector<View> views;
    views.reserve(parts_.size());
    for (const auto &part : parts_) views.push_back(part.bytes());
    return lookup(stats, views, target, limit, skip, source_, detail, selection);
}

bool EncodedIndex::exceeds_disk_limit() const {
    const bool single = parts_.size() == 1;
    std::uint64_t size = single ? 0 : set_header_size + parts_.size() * sizeof(std::uint32_t);
    for (const auto &part : parts_) size += part.disk_size();
    return size > xref_file_limit-index_seal_size;
}

bool EncodedIndex::save(const std::filesystem::path &path) const {
    if (exceeds_disk_limit()) return false;
    const bool single = parts_.size() == 1;
    const auto directory = single ? 0 : set_header_size + parts_.size() * sizeof(std::uint32_t);
    return save_cache_stream(path, xref_file_limit, [&](std::ostream &out) {
        mz_ulong crc=MZ_CRC32_INIT;
        if (!single) {
            Bytes head(directory);
            write_header(head.data(), set_magic, stats, static_cast<std::uint32_t>(stats.edges),
                         static_cast<std::uint32_t>(parts_.size()));
            put32(head.data() + index_header_size, static_cast<std::uint32_t>(stats.edges >> 32));
            for (std::size_t i = 0; i < parts_.size(); ++i)
                put32(head.data() + set_header_size + i * 4, static_cast<std::uint32_t>(parts_[i].disk_size()));
            consume_view(head,&out,nullptr,&crc);
        }
        for (const auto &part : parts_) {
            Bytes compact;
            if (!part.shared.empty()) compact = part.compact();
            const auto view = compact.empty() ? part.bytes() : View(compact);
            consume_view(view,&out,nullptr,&crc);
            if (!out) return false;
        }
        const auto size=out.tellp();
        if (size<0 || static_cast<std::uint64_t>(size)>xref_file_limit-index_seal_size) return false;
        std::array<std::uint8_t,index_seal_size> seal{};
        std::memcpy(seal.data(),index_seal.data(),index_seal.size());
        put32(seal.data()+8,static_cast<std::uint32_t>(size));
        put32(seal.data()+12,static_cast<std::uint32_t>(crc));
        out.write(reinterpret_cast<const char *>(seal.data()),seal.size());
        return bool(out);
    });
}

namespace {
constexpr std::uint32_t region_count = 1u << (32 - bucket_shift);

std::string record_digest(const Bucket &records) {
    return sha256_bytes({reinterpret_cast<const std::uint8_t *>(records.data()), records.size() * sizeof(records[0])});
}

struct DirectoryCursor {
    View rows, payload, plans, plan_pool;
    bool copy_plan(std::uint32_t id, Bytes &output, Bytes &pool) {
        while (!plans.empty() && read32(plans.data()) < id) plans = plans.subspan(plan_row);
        if (plans.empty() || read32(plans.data()) != id) return false;
        const auto *plan = plans.data();
        const auto size = std::size_t(read32(plan + 12) + read32(plan + 16)) * 8;
        if (directory_size + output.size() + plan_row + pool.size() + size > directory_limit) return false;
        const auto off = read32(plan + 8);
        const auto dest = output.size();
        output.insert(output.end(), plan, plan + plan_row);
        put32(output.data() + dest + 8, static_cast<std::uint32_t>(pool.size()));
        const auto bytes = plan_pool.subspan(off, size);
        pool.insert(pool.end(), bytes.begin(), bytes.end());
        return true;
    }
    std::uint32_t region() const { return rows.empty() ? region_count : read32(rows.data()) >> bucket_shift; }
    void consume(std::uint32_t id, Bucket &records, Block &block, bool &fits, bool &ordered, const Image *image) {
        while (region() == id) {
            const auto *row = rows.data();
            rows = rows.subspan(slot);
            if (!fits) continue;
            const auto end = rows.empty() ? payload.size() : read32(rows.data() + 8);
            block.read(row, payload.first(end), image);
            if (records.size() + block.count > plan_record_limit) {
                fits = false;
                continue;
            }
            if (!records.empty() && records.back() > block.at(0)) ordered = false;
            if (block.regular) {
                for (unsigned i = 0; i < block.count; ++i) records.push_back(block.at(i));
            } else {
                records.insert(records.end(), block.keys.begin(), block.keys.begin() + block.count);
            }
        }
    }
};

// Each span starts and ends at a known source instruction. Store resolved
// indirect edges verbatim because their target can depend on earlier paths.
// The digest covers the precise target/source/kind sequence, including duplicates.
void add_plan(std::uint32_t id, const Bucket &records, Bytes &rows, Bytes &pool, std::size_t earlier) {
    if (records.empty() || records.size() > plan_record_limit ||
        directory_size + earlier + rows.size() + plan_row + pool.size() > directory_limit) return;
    struct Range { std::uint32_t first = UINT32_MAX, last = 0; };
    std::array<Range, 1u << (32 - source_tile_shift)> tiles{};
    std::vector<std::uint32_t> touched;
    Bucket literals;
    for (const auto key : records) {
        if (records.size() <= 8 || (key & 7) >= IndirectCall) {
            literals.push_back(key);
            continue;
        }
        const auto source = static_cast<std::uint32_t>(key >> 3), tile = source >> source_tile_shift;
        auto &r = tiles[tile];
        if (r.first > r.last) {
            touched.push_back(tile);
            r = {source, source};
        } else {
            r.first = std::min(r.first, source);
            r.last = std::max(r.last, source);
        }
    }
    // A one-edge span costs the same eight bytes as the edge itself.
    if (!touched.empty() && touched.size() + literals.size() == records.size()) {
        touched.clear();
        literals = records;
    }
    const auto extra = 8 * (touched.size() + literals.size());
    if (directory_size + earlier + rows.size() + plan_row + pool.size() + extra > directory_limit) return;
    std::uint64_t bytes = 0;
    for (auto tile : touched) bytes += std::uint64_t(tiles[tile].last) - tiles[tile].first + 1;
    if (bytes > scan_byte_limit) return;
    const auto offset = pool.size();
    pool.resize(offset + extra);
    auto *dst = pool.data() + offset;
    std::sort(touched.begin(), touched.end());
    for (auto tile : touched) {
        put32(dst, tiles[tile].first);
        put32(dst + 4, tiles[tile].last);
        dst += 8;
    }
    if (!literals.empty()) std::memcpy(dst, literals.data(), literals.size() * sizeof(literals[0]));
    const auto pos = rows.size();
    rows.resize(pos + plan_row);
    auto *row = rows.data() + pos;
    put32(row, id);
    put32(row + 4, static_cast<std::uint32_t>(records.size()));
    put32(row + 8, static_cast<std::uint32_t>(offset));
    put32(row + 12, static_cast<std::uint32_t>(touched.size()));
    put32(row + 16, static_cast<std::uint32_t>(literals.size()));
    const auto digest = record_digest(records);
    std::memcpy(row + 20, digest.data(), digest.size());
}
} // namespace

bool EncodedIndex::save_directory(const std::filesystem::path &path) const {
    return save_cache_stream(path, directory_limit, [&](std::ostream &out) {
        Bytes head(plan_table), rows, pool;
        std::vector<DirectoryCursor> cursors;
        std::uint32_t next = region_count;
        for (const auto &part : parts_) {
            const auto view = part.bytes();
            const auto size = std::size_t(read32(view.data() + 32)) * slot;
            auto &cursor = cursors.emplace_back(DirectoryCursor{view.subspan(index_header_size, size),
                                                                 view.subspan(index_header_size + size),
                                                                 part.plan_rows, part.plan_pool});
            next = std::min(next, cursor.region());
        }
        Bucket records;
        Block block;
        while (next < region_count) {
            Request::check();
            const auto id = next;
            next = region_count;
            head[set_header_size + id / 8] |= static_cast<std::uint8_t>(1u << (id % 8));
            records.clear();
            bool fits = directory_size + rows.size() + plan_row + pool.size() < directory_limit, ordered = true;
            if (fits) {
                auto only = cursors.end();
                for (auto it = cursors.begin(); it != cursors.end(); ++it) {
                    if (it->region() != id) continue;
                    if (only != cursors.end()) { only = cursors.end(); break; }
                    only = it;
                }
                // The precomputed proof covers the entire region only when
                // no other run contributes records to the same target range.
                if (only != cursors.end() && only->copy_plan(id, rows, pool)) fits = false;
            }
            for (auto &cursor : cursors) {
                cursor.consume(id, records, block, fits, ordered, source_);
                next = std::min(next, cursor.region());
            }
            if (fits) {
                if (!ordered) std::sort(records.begin(), records.end());
                add_plan(id, records, rows, pool);
            }
        }
        write_header(head.data(), directory_magic, stats, static_cast<std::uint32_t>(stats.edges),
                     static_cast<std::uint32_t>(rows.size() / plan_row));
        put32(head.data() + index_header_size, static_cast<std::uint32_t>(stats.edges >> 32));
        Sha256Hasher hasher;
        for (View part : {View(head), View(rows), View(pool)}) consume_view(part,&out,&hasher);
        const auto digest = hasher.finish();
        out.write(digest.data(), static_cast<std::streamsize>(digest.size()));
        return bool(out);
    });
}

bool EncodedIndex::cache_region(const std::filesystem::path &path, std::uint32_t region,
                                const std::filesystem::path &directory, CacheWrite *deferred) const {
    struct Slice { View rows, payload; std::uint32_t offset; std::uint8_t version; };
    std::vector<Slice> slices;
    std::size_t size = region_header_size + 64;
    for (const auto &part : parts_) {
        const auto data = part.bytes();
        const auto groups = read32(data.data() + 32);
        const auto rows = data.subspan(index_header_size, groups * slot);
        const auto payload = data.subspan(index_header_size + rows.size());
        auto lower = [&](std::uint32_t id) {
            std::uint32_t lo = 0, hi = groups;
            while (lo < hi) {
                const auto mid = lo + (hi - lo) / 2;
                if ((read32(rows.data() + mid * slot) >> bucket_shift) < id) lo = mid + 1;
                else hi = mid;
            }
            return lo;
        };
        const auto first = lower(region), end = lower(region + 1);
        if (first == end) continue;
        const auto offset = read32(rows.data() + first * slot + 8);
        const auto stop = end == groups ? payload.size() : read32(rows.data() + end * slot + 8);
        Slice slice{rows.subspan(first * slot, (end - first) * slot), payload.subspan(offset, stop - offset), offset, data[7]};
        size += 4 + index_header_size + slice.rows.size() + slice.payload.size();
        if (size > xref_file_limit - directory_size) return true;
        slices.push_back(slice);
    }
    if (slices.empty()) return true; // The global directory already answers this region.
    if (size > xref_file_limit - directory_limit) {
        std::error_code ec;
        const auto protected_size = std::filesystem::file_size(directory, ec);
        if (!ec && protected_size > xref_file_limit - size) return true;
    }
    auto write = [this, region, slices = std::move(slices)](std::ostream &out) {
        Sha256Hasher hasher;
        auto write = [&](View data) { consume_view(data,&out,&hasher); };
        Bytes head(region_header_size + 4 * slices.size());
        write_header(head.data(), region_magic, stats, static_cast<std::uint32_t>(stats.edges),
                     static_cast<std::uint32_t>(slices.size()));
        put32(head.data() + index_header_size, static_cast<std::uint32_t>(stats.edges >> 32));
        put32(head.data() + set_header_size, region);
        for (std::size_t i = 0; i < slices.size(); ++i) {
            const auto &s = slices[i];
            put32(head.data() + region_header_size + 4 * i,
                  static_cast<std::uint32_t>(index_header_size + s.rows.size() + s.payload.size()));
        }
        write(head);
        for (const auto &s : slices) {
            head.resize(index_header_size + s.rows.size());
            // Coverage counters belong to the outer header. These inner
            // views carry just the directory and compressed data for one run.
            write_header(head.data(), magic, {}, 0, static_cast<std::uint32_t>(s.rows.size() / slot));
            head[7] = s.version;
            std::memcpy(head.data() + index_header_size, s.rows.data(), s.rows.size());
            for (std::size_t i = 0; i < s.rows.size(); i += slot)
                put32(head.data() + index_header_size + i + 8, read32(s.rows.data() + i + 8) - s.offset);
            write(head);
            write(s.payload);
            if (!out) return false;
        }
        const auto digest = hasher.finish();
        out.write(digest.data(), static_cast<std::streamsize>(digest.size()));
        return bool(out);
    };
    if (deferred) {
        *deferred = {path, size, std::move(write)};
        return true;
    }
    return save_cache_stream(path, size, write, directory);
}

View EncodedIndex::checked_region(View file, std::uint32_t id) {
    if (file.size() < region_header_size + 64 || file.size() > xref_file_limit ||
        std::memcmp(file.data(), region_magic.data(), region_magic.size()) ||
        read32(file.data() + set_header_size) != id) return {};
    const auto body = file.first(file.size() - 64);
    const auto digest = digest_view(body);
    return std::memcmp(file.data() + body.size(), digest.data(), digest.size()) ? View{} : body;
}

View EncodedIndex::checked_directory(View file) {
    if (file.size() < directory_size || file.size() > directory_limit || read32(file.data() + 16) != Complete)
        return {};
    const auto n = read32(file.data() + 32);
    if (!std::memcmp(file.data(), old_directory_magic.data(), 8)) {
        if (file.size() != directory_size || n) return {};
    } else if (std::memcmp(file.data(), directory_magic.data(), 8) || n > region_count ||
               n > (file.size() - directory_size) / plan_row || (file.size() - directory_size - n * plan_row) % 8) {
        return {};
    }
    const auto body = file.first(file.size() - 64);
    const auto digest = digest_view(body);
    return std::memcmp(file.data() + body.size(), digest.data(), digest.size()) ? View{} : body;
}

namespace {
Stats directory_stats(View data) {
    auto stats = read_stats(data.data());
    stats.edges |= std::uint64_t(read32(data.data() + index_header_size)) << 32;
    return stats;
}
} // namespace

std::optional<NativeAnswer> EncodedIndex::empty_region(View directory, std::uint32_t id, Detail detail) {
    if (directory.size() < plan_table || id >= region_count || read32(directory.data() + 16) != Complete ||
        (directory[set_header_size + id / 8] & (1u << (id % 8)))) return {};
    NativeAnswer answer;
    describe(answer, directory_stats(directory),detail);
    answer.xref_gap_end=region_end(id<<bucket_shift);
    return answer;
}

bool EncodedIndex::within_replay_budget(View directory, std::uint64_t work) {
    if (directory.size() < plan_table) return false;
    const auto stats = directory_stats(directory);
    // A full traversal must decode every reachable instruction and record
    // every edge. Use those measured counts to bound cumulative session work.
    return work < stats.edges || work - stats.edges < stats.instructions;
}

void EncodedIndex::prepare_replay(View directory, SourceReplay &replay) {
    if (directory.size() < plan_table || std::memcmp(directory.data(), directory_magic.data(), 8)) return;
    const auto n = read32(directory.data() + 32);
    if (n > region_count || n > (directory.size() - plan_table) / plan_row) return;
    const auto pool = directory.subspan(plan_table + n * plan_row);
    std::size_t previous = 0;
    for (unsigned i = 0; i < n; ++i) {
        if (!(i&255)) Request::check();
        const auto *row = directory.data() + plan_table + i * plan_row;
        const auto offset = read32(row + 8), spans = read32(row + 12), literals = read32(row + 16);
        const auto bytes = (std::uint64_t(spans) + literals) * 8;
        if (offset < previous || offset > pool.size() || bytes > pool.size() - offset) return;
        const auto *p = pool.data() + offset;
        for (unsigned j = 0; j < spans; ++j, p += 8) {
            if (!(j&4095)) Request::check();
            replay.include(read32(p), read32(p + 4));
        }
        previous = offset + static_cast<std::size_t>(bytes);
    }
}

std::optional<EncodedIndex> EncodedIndex::recover_region(View directory, const Image &image, std::uint32_t id,
                                                         std::uint64_t &work, SourceReplay *replay) {
    if (directory.size() < plan_table || id >= region_count || std::memcmp(directory.data(), directory_magic.data(), 8) ||
        read32(directory.data() + 16) != Complete) return {};
    const auto n = read32(directory.data() + 32);
    if (n > region_count || n > (directory.size() - plan_table) / plan_row) return {};
    const auto row_at = [&](std::uint32_t i) { return directory.data() + plan_table + i * plan_row; };
    std::uint32_t lo = 0, hi = n;
    while (lo < hi) {
        const auto mid = lo + (hi - lo) / 2;
        if (read32(row_at(mid)) < id) lo = mid + 1;
        else hi = mid;
    }
    if (lo == n || read32(row_at(lo)) != id) return {};
    const auto *row = row_at(lo);
    const auto count = read32(row + 4), offset = read32(row + 8), spans = read32(row + 12), literals = read32(row + 16);
    const auto pool = directory.subspan(plan_table + n * plan_row);
    if (!count || count > plan_record_limit || literals > count || spans > (1u << (32 - source_tile_shift)) ||
        offset % 8 || offset > pool.size() || (std::uint64_t(spans) + literals) * 8 > pool.size() - offset) return {};
    std::vector<Bucket> buckets(1);
    auto &records = buckets.front();
    records.reserve(count);
    const auto *p = pool.data() + offset;
    std::uint64_t bytes = 0;
    std::uint32_t previous = 0;
    bool used_index = false;
    for (std::uint32_t i = 0; i < spans; ++i, p += 8) {
        Request::check();
        const auto first = read32(p), last = read32(p + 4), tile = first >> source_tile_shift;
        if (last < first || (last >> source_tile_shift) != tile || (i && tile <= previous)) return {};
        const auto length = std::uint64_t(last) - first + 1;
        bytes += length;
        if (bytes > scan_byte_limit) return {};
        previous = tile;
        if (replay) {
            const auto before = records.size();
            if (replay->collect(image, first, last, id, count - literals, records, work)) {
                used_index = true;
                continue;
            }
            records.resize(before);
        }
        const auto steps = scan_source_span(image, first, last, id, count - literals, records);
        work += steps ? steps : length;
        if (!steps) return {};
    }
    // Independently valid instruction starts may overlap. A wider sweep
    // can follow another alignment. Retry the original spans on a mismatch.
    auto retry = [&]() -> std::optional<EncodedIndex> {
        return used_index ? recover_region(directory, image, id, work, nullptr) : std::nullopt;
    };
    if (records.size() != count - literals) return retry();
    work += count;
    for (std::uint32_t i = 0; i < literals; ++i, p += 8) {
        if (!(i&4095)) Request::check();
        const auto key = read32(p) | (std::uint64_t(read32(p + 4)) << 32);
        if (key >> (35 + bucket_shift) || (key & 7) >= labels.size() || (spans && (key & 7) < IndirectCall)) return {};
        records.push_back(key);
    }
    Bucket scratch;
    sort_bucket(records, scratch);
    const auto digest = record_digest(records);
    if (std::memcmp(row + 20, digest.data(), digest.size())) return retry();
    EncodedIndex index;
    index.stats = directory_stats(directory);
    index.parts_.emplace_back().memory = encode(buckets, {}, count, 0, id);
    return index;
}

View EncodedIndex::checked_index(View file) {
    if (file.size()<index_header_size+index_seal_size || file.size()>xref_file_limit ||
        (!run_signature(file.data()) && std::memcmp(file.data(),set_magic.data(),set_magic.size()))) return {};
    const auto body=file.first(file.size()-index_seal_size);
    const auto *seal=file.data()+body.size();
    if (std::memcmp(seal,index_seal.data(),index_seal.size()) || read32(seal+8)!=body.size()) return {};
    mz_ulong crc=MZ_CRC32_INIT;
    consume_view(body,nullptr,nullptr,&crc);
    return read32(seal+12)==crc ? body : View{};
}

std::optional<NativeAnswer> EncodedIndex::from_disk(View data, std::uint32_t target,
                                                     std::uint32_t limit, std::uint32_t skip, bool region, const Image *image,
                                                     Detail detail, Selection selection) {
    return from_verified_disk(region ? data : checked_index(data),target,limit,skip,region,image,detail,selection);
}

std::optional<NativeAnswer> EncodedIndex::from_verified_disk(View data, std::uint32_t target,
                                                     std::uint32_t limit, std::uint32_t skip, bool region, const Image *image,
                                                     Detail detail, Selection selection) {
    if (data.size() < index_header_size || data.size() > xref_file_limit) return {};
    const bool region_header = std::memcmp(data.data(), region_magic.data(), region_magic.size()) == 0;
    if (region != region_header) return {};
    try {
        auto stats = read_stats(data.data());
        if (run_signature(data.data())) {
            if (stats.edges > run_edges) return {};
            return lookup(stats, {&data, 1}, target, limit, skip, image, detail, selection);
        }
        if (data.size() < set_header_size) return {};
        stats.edges |= std::uint64_t(read32(data.data() + index_header_size)) << 32;
        if (!region && std::memcmp(data.data(), set_magic.data(), set_magic.size())) return {};
        const auto header = region ? region_header_size : set_header_size;
        if (data.size() < header || (region && (stats.stop != Complete ||
            read32(data.data() + set_header_size) != target >> bucket_shift))) return {};
        const auto n = read32(data.data() + 32);
        if (!n || !stats.edges || n > (data.size() - header) / (index_header_size + 4)) return {};
        const auto full_runs = (stats.edges - 1) / run_edges + 1;
        if (region ? n > full_runs : n < 2 || full_runs != n) return {};
        const auto *sizes = data.data() + header;
        auto tail = data.subspan(header + std::size_t(n) * 4);
        std::vector<View> parts;
        parts.reserve(n);
        auto remaining = stats.edges;
        for (std::uint32_t i = 0; i < n; ++i) {
            const auto len = read32(sizes + std::size_t(i) * 4);
            const auto count = std::min<std::uint64_t>(run_edges, remaining);
            if (len < index_header_size || len > tail.size() || !run_signature(tail.data()) ||
                read32(tail.data() + 20) != (region ? 0 : count)) return {};
            if (region) {
                const auto groups = read32(tail.data() + 32), id = target >> bucket_shift;
                if (!groups || groups > (len - index_header_size) / slot ||
                    (read32(tail.data() + index_header_size) >> bucket_shift) != id ||
                    (read32(tail.data() + index_header_size + (groups - 1) * slot + 4) >> bucket_shift) != id)
                    return {};
            }
            parts.push_back(tail.first(len));
            tail = tail.subspan(len);
            remaining -= count;
        }
        if (!tail.empty()) return {};
        return lookup(stats, parts, target, limit, skip, image, detail, selection);
    } catch (const BadIndex &) {
        return {};
    }
}
} // namespace dfa::native::xref
