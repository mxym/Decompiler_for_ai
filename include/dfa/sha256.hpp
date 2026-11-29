#pragma once
#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <span>
#include <string>
#include <vector>
namespace dfa {
class Sha256Hasher {
public:
    void update(std::span<const std::uint8_t> data);
    std::string finish() const;

private:
    void block(const std::uint8_t* input);
    void blocks(const std::uint8_t* input, std::size_t count);
    std::string finalize();
    std::array<std::uint32_t, 8> h{0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    std::array<std::uint8_t, 64> buf{};
    std::size_t used = 0;
    std::uint64_t bytes = 0;
};

std::string sha256_bytes(std::span<const std::uint8_t> data);
std::string sha256_parts(const std::vector<std::span<const std::uint8_t>>& parts);
std::string sha256_file(const std::filesystem::path& p);
}
