#pragma once

#include <cstdio>
#include <cstdint>
#include <span>

namespace dfa::native::xref {
std::FILE *open_scratch_file();

// The OS keeps these read-only pages alive until the last view is unmapped.
class ScratchMapping {
public:
    ScratchMapping() = default;
    ~ScratchMapping();
    ScratchMapping(const ScratchMapping &) = delete;
    ScratchMapping &operator=(const ScratchMapping &) = delete;
    ScratchMapping(ScratchMapping &&other) noexcept;
    ScratchMapping &operator=(ScratchMapping &&other) noexcept;
    bool store(std::span<const std::uint8_t> data);
    std::span<const std::uint8_t> bytes() const { return data_; }

private:
    std::span<const std::uint8_t> data_;
    void reset();
};
} // namespace dfa::native::xref
