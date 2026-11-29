#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
class ReferenceIndex {
  public:
    NativeAnswer find(const Image &image, const std::filesystem::path &cache, std::uint32_t target, std::uint32_t limit,
                      std::uint32_t skip);

  private:
    std::optional<MappedFile> stored_;
    std::optional<xref::EncodedIndex> built_;
};
} // namespace dfa::native
