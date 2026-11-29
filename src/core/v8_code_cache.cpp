#include "v8_code_cache.hpp"

#include <algorithm>
#include <iomanip>
#include <limits>
#include <sstream>

namespace dfa {
namespace {

constexpr std::uint32_t kMagicPrefix = 0xC0DE0000u;
constexpr std::uint32_t kMagicMask = 0xFFFF0000u;
constexpr std::uint32_t kSourceLengthMask = (std::uint32_t{1} << 29) - 1;
constexpr std::uint32_t kWrappedArgumentsBit = std::uint32_t{1} << 29;
constexpr std::uint32_t kModuleBit = std::uint32_t{1} << 30;
constexpr std::uint32_t kLegacyModuleBit = std::uint32_t{1} << 31;
constexpr std::uint64_t kLegacyHeaderSize = 24;
constexpr std::uint64_t kModernHeaderSize = 32;

bool has_bytes(std::span<const std::uint8_t> data, std::size_t offset,
               std::size_t count) {
    return offset <= data.size() && count <= data.size() - offset;
}

std::uint32_t u32(std::span<const std::uint8_t> data, std::size_t offset) {
    if (!has_bytes(data, offset, sizeof(std::uint32_t))) return 0;
    return std::uint32_t(data[offset]) |
           (std::uint32_t(data[offset + 1]) << 8) |
           (std::uint32_t(data[offset + 2]) << 16) |
           (std::uint32_t(data[offset + 3]) << 24);
}



void decode_source_hash(V8CodeCacheInfo& info, bool modern) {
    if (modern) {
        info.source_length = info.source_hash & kSourceLengthMask;
        info.source_hash_has_wrapped_arguments =
            (info.source_hash & kWrappedArgumentsBit) != 0;
        info.source_hash_is_module = (info.source_hash & kModuleBit) != 0;
    } else {
        info.source_length = info.source_hash & ~kLegacyModuleBit;
        info.source_hash_is_module = (info.source_hash & kLegacyModuleBit) != 0;
    }
}

}  // namespace

V8CodeCacheInfo parse_v8_code_cache(std::span<const std::uint8_t> data,
                                    std::uint64_t file_size) {
    V8CodeCacheInfo out;
    const auto logical_size = file_size == 0 ? std::uint64_t(data.size()) : file_size;
    if (logical_size < sizeof(std::uint32_t) || data.size() < sizeof(std::uint32_t)) {
        return out;
    }

    out.magic = u32(data, 0);
    if ((out.magic & kMagicMask) != kMagicPrefix) return out;
    out.candidate = true;
    out.magic_low16 = static_cast<std::uint16_t>(out.magic & 0xffffu);

    if (logical_size > std::numeric_limits<std::uint32_t>::max()) {
        out.error = "V8 code-cache file exceeds the bounded 32-bit serialized length field";
        out.error_offset = 0;
        return out;
    }
    if (data.size() < kLegacyHeaderSize) {
        out.error = "V8 code-cache header is truncated";
        out.error_offset = data.size();
        return out;
    }

    out.version_hash = u32(data, 4);
    out.source_hash = u32(data, 8);
    out.flag_hash = u32(data, 12);
    const auto legacy_payload = u32(data, 16);
    const auto legacy_checksum = u32(data, 20);
    const bool legacy_geometry = logical_size >= kLegacyHeaderSize &&
                                 std::uint64_t(legacy_payload) + kLegacyHeaderSize == logical_size;

    bool modern_geometry = false;
    std::uint32_t modern_snapshot = 0;
    std::uint32_t modern_payload = 0;
    std::uint32_t modern_checksum = 0;
    if (data.size() >= kModernHeaderSize) {
        modern_snapshot = u32(data, 16);
        modern_payload = u32(data, 20);
        modern_checksum = u32(data, 24);
        modern_geometry = logical_size >= kModernHeaderSize &&
                          std::uint64_t(modern_payload) + kModernHeaderSize == logical_size;
    }

    if (legacy_geometry == modern_geometry) {
        out.error = legacy_geometry
                        ? "V8 code-cache header matches both legacy and modern payload layouts"
                        : "V8 serializer magic is present but payload length does not close over the file";
        out.error_offset = 16;
        return out;
    }

    const bool modern = modern_geometry;
    out.layout = modern ? "modern_7_word_header" : "legacy_6_word_header";
    out.header_size = modern ? kModernHeaderSize : kLegacyHeaderSize;
    out.payload_offset = out.header_size;
    out.payload_length = modern ? modern_payload : legacy_payload;
    out.payload_size = out.payload_length;
    out.read_only_snapshot_checksum = modern ? modern_snapshot : 0;
    out.checksum = modern ? modern_checksum : legacy_checksum;
    decode_source_hash(out, modern);

    if (out.version_hash == 0 || out.flag_hash == 0) {
        out.error = "V8 code-cache header has an empty version or flag hash";
        out.error_offset = out.version_hash == 0 ? 4 : 12;
        return out;
    }
    if (out.payload_length == 0) {
        out.error = "V8 code-cache payload is empty";
        out.error_offset = modern ? 20 : 16;
        return out;
    }
    if (out.source_length > logical_size) {
        out.error = "V8 code-cache source-hash length exceeds the logical file size";
        out.error_offset = 8;
        return out;
    }
    out.valid = true;
    return out;
}

} // namespace dfa
