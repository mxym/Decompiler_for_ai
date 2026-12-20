#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <atomic>
#include <memory>
#include <mutex>
#include <unordered_set>

namespace dfa::native {
class RegionPublisher;
class ReferenceIndex {
  public:
    ReferenceIndex();
    ~ReferenceIndex();
    // Full lookups serialize their mutable mappings. A local query can
    // inspect a ready run but must never wait for a background build.
    mutable std::mutex access;
    std::vector<std::uint32_t> external_entries(const Image &image,std::uint32_t begin,
                                                std::uint32_t end) const;
    NativeAnswer find(const Image &image, const std::filesystem::path &cache, std::uint32_t target, std::uint32_t limit,
                      std::uint32_t skip, xref::Detail detail=xref::Detail::Full,
                      xref::Selection selection=xref::Selection::All);
    NativeAnswer string_uses(const Image &image, const std::filesystem::path &cache, std::uint32_t hit, bool wide,
                             std::uint32_t limit, std::uint32_t skip, xref::Detail detail);
    void slot_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t slot,
                   std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer);
    void publish_readers(std::vector<std::uint64_t> &entries) {
        if (entries.empty()) return;
        std::sort(entries.begin(),entries.end());
        entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
        std::lock_guard guard(reader_page_mutex_);
        if (reader_pages_[(next_reader_page_+reader_pages_.size()-1)%reader_pages_.size()]!=entries)
            reader_pages_[next_reader_page_++%reader_pages_.size()]=entries;
    }
    std::optional<std::uint32_t> reader_entry(std::uint32_t site,std::span<const std::uint64_t> displayed={},
                                              std::uint64_t selected=0) const {
        if (selected && (selected>>32)==site) return static_cast<std::uint32_t>(selected);
        const auto lookup=[&](std::span<const std::uint64_t> page) {
            const auto it=std::lower_bound(page.begin(),page.end(),std::uint64_t(site)<<32);
            if (it==page.end() || (*it>>32)!=site) return std::uint64_t{};
            return it+1!=page.end() && (it[1]>>32)==site ? UINT64_MAX : *it;
        };
        auto row=lookup(displayed);
        if (!row) {
            std::lock_guard guard(reader_page_mutex_);
            for (const auto &page:reader_pages_) {
                const auto match=lookup(page);
                if (!match) continue;
                if (row && row!=match) return {};
                row=match;
            }
        }
        if (row==UINT64_MAX) return {};
        if (row) return static_cast<std::uint32_t>(row);
        const auto word=reader_entries_[site%reader_entries_.size()].load(std::memory_order_relaxed);
        if (word && (word>>32)==site) return static_cast<std::uint32_t>(word);
        return {};
    }

  private:
    // Foreground function queries can use a proven entry while a background
    // xref is running. Each entry and its exact instruction address travel together.
    std::array<std::atomic<std::uint64_t>,128> reader_entries_{};
    mutable std::mutex reader_page_mutex_;
    std::array<std::vector<std::uint64_t>,8> reader_pages_;
    std::size_t next_reader_page_=0;
    // Pin small, verified entry sets for repeated evidence queries and
    // continuation pages, even if another request changes the mapped run.
    struct EntryPage {
        std::uint32_t begin=0,end=0;
        std::vector<std::uint32_t> roots;
    };
    mutable std::array<EntryPage,8> entry_pages_;
    mutable std::size_t next_entry_page_=0;
    std::uint32_t remaining_skip(const Image &image,const std::filesystem::path &cache,std::uint32_t target,std::uint32_t skip);
    struct RelocatedPointers;
    struct DeletePointers { void operator()(RelocatedPointers *) const; };
    std::unique_ptr<RelocatedPointers, DeletePointers> pointers_;
    std::array<Image::StringSpan,8> strings_{};
    std::size_t next_string_=0;
    std::optional<std::uint32_t> string_start(const Image &image,std::uint32_t hit,bool wide);
    void string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,std::uint32_t owner,
                           std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer,bool single_slot=false);
    struct StoredRun {
        explicit StoredRun(const std::filesystem::path &file);
        std::optional<MappedFile> mapping;
        std::vector<std::uint8_t> local;
        bool valid() const { return !local.empty() || (mapping && mapping->valid()); }
        std::span<const std::uint8_t> bytes() const {
            return mapping ? mapping->bytes() : std::span<const std::uint8_t>(local);
        }
    };
    std::optional<StoredRun> stored_;
    std::span<const std::uint8_t> directory_;
    std::optional<StoredRun> stored_region_;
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
