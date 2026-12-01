#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
struct OriginScan {
    std::string_view pending;
    bool first_write_only = false;
    bool expand_select = true;
    bool uncertain = false;
};

struct LoopEffect {
    bool proved = false;
    std::optional<NativeLine> update;
};

LoopEffect loop_register_effect(const Image &image, std::span<const std::uint32_t> path, std::string_view reg);
NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path = {}, bool reaches_entry = false,
                         OriginScan *origin = nullptr);
}
