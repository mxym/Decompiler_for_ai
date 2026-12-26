#pragma once
#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <string_view>

namespace dfa::cli {
struct ExtractOptions {
    std::filesystem::path output;
    std::uint64_t bytes = UINT64_C(512) << 20;
    std::uint32_t nodes = 4096, depth = 4;
    bool recursive = false;
};
void print_modules(std::span<const std::uint8_t> data,bool json,std::uint32_t limit,std::uint32_t skip);
void print_header(std::span<const std::uint8_t> data, bool json, bool chinese, std::string_view module={},
                  std::uint32_t path_limit=0,std::uint32_t path_skip=0);
std::string format_of(std::span<const std::uint8_t> bytes);
std::string inspect_archive(const std::filesystem::path &path, const ExtractOptions *extract, bool json);
} // namespace dfa::cli
