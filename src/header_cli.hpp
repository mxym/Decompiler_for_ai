#pragma once
#include <cstdint>
#include <span>
#include <string_view>

namespace dfa::cli {
void print_modules(std::span<const std::uint8_t> data,bool json,std::uint32_t limit,std::uint32_t skip);
void print_header(std::span<const std::uint8_t> data, bool json, bool chinese, std::string_view module={},
                  std::uint32_t path_limit=0,std::uint32_t path_skip=0);
} // namespace dfa::cli
