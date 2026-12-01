#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <atomic>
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
    void slot_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t slot,
                   std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer);
    std::optional<std::uint32_t> reader_entry(std::uint32_t site) const {
        const auto word=reader_entries_[site%reader_entries_.size()].load(std::memory_order_relaxed);
        if (word && (word>>32)==site) return static_cast<std::uint32_t>(word);
        return {};
    }

  private:
    // Foreground function queries can use a proven entry while a background
    // xref is running. Each entry and its exact instruction address travel together.
    std::array<std::atomic<std::uint64_t>,128> reader_entries_{};
    struct RelocatedPointers;
    struct DeletePointers { void operator()(RelocatedPointers *) const; };
    std::unique_ptr<RelocatedPointers, DeletePointers> pointers_;
    void string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,std::uint32_t owner,
                           std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer,bool single_slot=false);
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
