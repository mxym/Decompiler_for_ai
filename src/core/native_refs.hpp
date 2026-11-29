#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"
#include <unordered_set>

namespace dfa::native {
class ReferenceIndex {
  public:
    NativeAnswer find(const Image &image, const std::filesystem::path &cache, std::uint32_t target, std::uint32_t limit,
                      std::uint32_t skip);

  private:
    std::optional<MappedFile> stored_;
    std::span<const std::uint8_t> directory_;
    std::optional<MappedFile> stored_region_;
    std::span<const std::uint8_t> region_bytes_;
    std::uint32_t mapped_region_ = UINT32_MAX;
    std::optional<xref::EncodedIndex> recovered_;
    std::uint64_t replay_work_ = 0;
    bool recovered_saved_ = false, walked_region_ = false;
    std::optional<xref::EncodedIndex> built_;
    bool regional_ = false;
    bool directory_saved_ = false;
    std::unordered_set<std::uint32_t> published_;
};
} // namespace dfa::native
