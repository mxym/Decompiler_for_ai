#pragma once

#include <cstdint>
#include <filesystem>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace dfa {
inline constexpr std::uint32_t kZipListMaxRows = 256;

struct ZipDirectoryEntry {
    std::uint32_t index;
    std::string name;
    std::uint64_t compressed_bytes, uncompressed_bytes;
    std::uint32_t method;
    bool directory, encrypted;
};

struct ZipDirectoryPage {
    std::uint32_t total = 0;
    std::vector<ZipDirectoryEntry> members;
    std::optional<std::uint32_t> next_skip;
    std::string error;
};

ZipDirectoryPage list_zip_members(const std::filesystem::path &path, std::uint32_t skip, std::uint32_t limit);

namespace zip_detail {
inline constexpr std::size_t end_record_size = 22;
std::optional<std::size_t> end_record_offset(std::span<const std::uint8_t> data);
std::size_t reader_size(std::span<const std::uint8_t> data);
}
} // namespace dfa
