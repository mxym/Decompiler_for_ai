#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <memory>
#include <unordered_set>

namespace dfa::native {
class RegionPublisher;
class ReferenceIndex {
  public:
    ReferenceIndex();
    ~ReferenceIndex();
    NativeAnswer find(const Image &image, const std::filesystem::path &cache, std::uint32_t target, std::uint32_t limit,
                      std::uint32_t skip);
    NativeAnswer string_uses(const Image &image, const std::filesystem::path &cache, std::uint32_t hit, bool wide,
                             std::uint32_t limit, std::uint32_t skip);

  private:
    struct RelocatedPointers {
        std::vector<std::pair<std::uint32_t, std::uint32_t>> by_target;
        std::vector<std::uint32_t> slots;
        struct BasePage {
            static constexpr unsigned capacity=64;
            std::uint32_t base=UINT32_MAX, skip=0;
            std::array<std::uint32_t,capacity> sites;
            unsigned count=0;
            bool more=false,partial=false;
        };
        std::vector<BasePage> bases;
        struct Position {
            unsigned group=0;
            std::size_t slot=0;
            unsigned distance=0;
            std::uint32_t reference=0;
            bool pointer=true;
        };
        struct Continuation {
            std::uint32_t hit,owner;
            std::uint64_t row;
            Position position;
        };
        std::optional<Continuation> next;
        bool partial = false;
        explicit RelocatedPointers(const Image &image);
    };
    std::optional<RelocatedPointers> pointers_;
    void string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,std::uint32_t owner,
                           std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer);
    std::optional<MappedFile> stored_;
    std::span<const std::uint8_t> directory_;
    std::optional<MappedFile> stored_region_;
    std::span<const std::uint8_t> region_bytes_;
    std::uint32_t mapped_region_ = UINT32_MAX;
    std::shared_ptr<const xref::EncodedIndex> recovered_;
    std::unique_ptr<xref::SourceReplay> replay_;
    std::uint64_t replay_work_ = 0;
    bool walked_region_ = false;
    std::shared_ptr<const xref::EncodedIndex> built_;
    bool regional_ = false;
    bool directory_saved_ = false;
    std::unordered_set<std::uint32_t> published_;
    std::uint32_t last_publish_ = UINT32_MAX;
    std::unique_ptr<RegionPublisher> publisher_;
    void publish(const std::filesystem::path &file, std::uint32_t region,
                 const std::shared_ptr<const xref::EncodedIndex> &index);
};
} // namespace dfa::native
