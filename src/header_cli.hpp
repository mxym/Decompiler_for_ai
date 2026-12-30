#pragma once
#include <cstdint>
#include <span>
#include <string_view>
#include <iostream>
#include <filesystem>

namespace dfa::cli {
void print_modules(std::span<const std::uint8_t> data,bool json,std::uint32_t limit,std::uint32_t skip,bool v2=false);
void print_header(std::span<const std::uint8_t> data, bool json, std::string_view module={},
                  std::uint32_t path_limit=0,std::uint32_t path_skip=0,bool v2=false,std::ostream &out=std::cout,
                  const std::filesystem::path *path=nullptr,bool full=false);
} // namespace dfa::cli
