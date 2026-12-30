#pragma once
#include "dfa/gpu.hpp"
#include <cstdint>
#include <filesystem>
#include <string>
#include <vector>
namespace dfa {
struct SearchOptions {
    std::string needle, module, region;
    std::vector<std::string> extra_needles;
    bool ignore_case=false;
    bool build_index=false;
    bool recursive=true;
    bool json_lines=false;
    std::uint64_t max_matches=0;
    std::size_t context=48;
    std::uint32_t max_depth=0xffffffffu;
    bool chinese_labels=false;
    GpuMode gpu=GpuMode::Auto;
    bool json_v2=false;
    bool big_only=false,little_only=false;
};
struct SearchStats {
    std::uint64_t files=0, bytes=0, matches=0, unreadable=0;
    bool limit_reached=false, partial=false, module_only=false;
    std::filesystem::path first_unreadable;
    std::string error;
};
SearchStats search_tree_streaming(const std::filesystem::path&root,const SearchOptions&opt);
}
