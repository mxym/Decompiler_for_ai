#pragma once

#include "native_image.hpp"
#include "native_xref_index.hpp"
#include "native_xref_request.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <atomic>
#include <chrono>
#include <memory>
#include <mutex>
#include <unordered_set>

namespace dfa::native {
class RegionPublisher;
namespace xref { class RegionArchives; }
#ifdef _WIN32
class CacheRegionHints;
#endif
class ReferenceIndex {
    struct PendingIndex {};
    class Access {
        const ReferenceIndex &owner_;
        std::recursive_timed_mutex mutex_;
      public:
        explicit Access(const ReferenceIndex &owner) : owner_(owner) {}
        void lock() {
            if (!xref::Request::may_wait()) {
                // The worker can be scheduled after its acknowledgement.
                // Don't let the foreground start the very same cold build.
                if (!owner_.snapshot_.load() || !mutex_.try_lock()) throw PendingIndex{};
            } else if (xref::Request::token().stop_possible()) {
                while (!mutex_.try_lock_for(std::chrono::milliseconds(8))) xref::Request::check();
            } else mutex_.lock();
        }
        void unlock() { mutex_.unlock(); }
    };
  public:
    ReferenceIndex();
    ~ReferenceIndex();
    template<class Lookup>
    NativeAnswer with_context(const std::stop_token &stop,Lookup &&run,bool pending_xref=false,
                              bool wait_for_xref=true) const {
        xref::Request context(stop,pending_xref,wait_for_xref);
        struct Background {
            std::atomic_uint *count;
            explicit Background(std::atomic_uint *n):count(n) { if (count) ++*count; }
            ~Background() { if (count) --*count; }
        } background(stop.stop_possible() ? &background_ : nullptr);
        try {
            xref::Request::check();
            auto result=run();
            if (context.pending_entries) {
                result.partial_xref=true;
                // A missing secondary entry can make a valid origin or
                // guard look absent. Keep any positive evidence, but don't
                // replace the current page with an inconclusive empty one.
                const bool retry=!xref::Request::may_wait() && result.lines.empty() &&
                    !result.selected_call && result.functions.empty() && !result.limited;
                auto &note=result.error.empty() && !retry ? result.scope : result.error;
                if (!note.empty()) note+="; ";
                note+="external entries pending (wait for xref)";
            }
            return result;
        } catch (const PendingIndex &) {
            NativeAnswer result;
            result.partial_xref=true;
            result.error="xref index pending (wait or cancel, then retry)";
            return result;
        } catch (const xref::Cancelled &) {
            NativeAnswer result;
            result.error="xref cancelled";
            return result;
        }
    }
    // Full lookups serialize their mutable mappings. A local query can
    // inspect a ready run but must never wait for a background build.
    mutable Access access{*this};
    std::vector<std::uint32_t> external_entries(const Image &image,std::uint32_t begin,
                                                std::uint32_t end) const;
    NativeAnswer find(const Image &image, const std::filesystem::path &cache, std::uint32_t target, std::uint32_t limit,
                      std::uint32_t skip, xref::Detail detail=xref::Detail::Full,
                      xref::Selection selection=xref::Selection::All);
    NativeAnswer string_uses(const Image &image, const std::filesystem::path &cache, std::uint32_t hit, bool wide,
                             std::uint32_t limit, std::uint32_t skip, xref::Detail detail,bool big_endian=false);
    void slot_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t slot,
                   std::uint32_t limit,std::uint32_t skip,NativeAnswer &answer);
    // Reader ownership is evidence on a particular result row. Never publish
    // it as a session-wide property of the instruction: two functions may
    // read the same slot at the same PC through different guarded paths.
    static void publish_readers(std::vector<std::uint64_t> &entries) {
        if (entries.empty()) return;
        std::sort(entries.begin(),entries.end());
        entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
    }
    std::optional<std::uint32_t> reader_entry(std::uint32_t site,std::span<const std::uint64_t> displayed={},
                                              std::uint64_t selected=0) const {
        if (selected && (selected>>32)==site) return static_cast<std::uint32_t>(selected);
        const auto lookup=[&](std::span<const std::uint64_t> page) {
            const auto it=std::lower_bound(page.begin(),page.end(),std::uint64_t(site)<<32);
            if (it==page.end() || (*it>>32)!=site) return std::uint64_t{};
            return it+1!=page.end() && (it[1]>>32)==site ? UINT64_MAX : *it;
        };
        const auto row=lookup(displayed);
        if (row==UINT64_MAX) return {};
        if (row) return static_cast<std::uint32_t>(row);
        return {};
    }

  private:
    mutable std::atomic_uint background_{};
    mutable std::mutex reader_page_mutex_;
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
    std::array<Image::StringSpan,8> big_strings_{};
    std::size_t next_string_=0;
    std::size_t next_big_string_=0;
    std::optional<std::uint32_t> string_start(const Image &image,std::uint32_t hit,bool wide);
    std::optional<std::uint32_t> big_string_start(const Image &image,std::uint32_t hit);
    void string_table_uses(const Image &image,const std::filesystem::path &cache,std::uint32_t hit,std::uint32_t owner,
                           std::uint32_t limit,std::uint32_t &skip,NativeAnswer &answer,bool single_slot=false);
    struct StoredRun {
        explicit StoredRun(const std::filesystem::path &file);
        explicit StoredRun(std::vector<std::uint8_t> bytes) : local(std::move(bytes)) {}
        std::optional<MappedFile> mapping;
        std::vector<std::uint8_t> local;
        std::span<const std::uint8_t> index_body;
        bool valid() const { return !local.empty() || (mapping && mapping->valid()); }
        std::span<const std::uint8_t> bytes() const {
            return mapping ? mapping->bytes() : std::span<const std::uint8_t>(local);
        }
    };
    // Only immutable, successfully queried runs are visible to independent
    // lookups. Holding the snapshot pins its mapping across region changes.
    struct Snapshot {
        std::shared_ptr<const StoredRun> stored;
        std::shared_ptr<const xref::EncodedIndex> index;
        std::span<const std::uint8_t> bytes;
        std::uint32_t region;
    };
    std::atomic<std::shared_ptr<const Snapshot>> snapshot_;
    void expose(const std::shared_ptr<const StoredRun> &stored,
                const std::shared_ptr<const xref::EncodedIndex> &index,std::uint32_t region=UINT32_MAX);
    std::shared_ptr<const StoredRun> stored_;
    std::span<const std::uint8_t> directory_;
    std::shared_ptr<const StoredRun> stored_region_;
#ifdef _WIN32
    std::unique_ptr<CacheRegionHints> region_hints_;
#endif
    std::span<const std::uint8_t> region_bytes_;
    std::uint32_t mapped_region_ = UINT32_MAX;
    std::shared_ptr<const xref::EncodedIndex> recovered_;
    std::unique_ptr<xref::SourceReplay> replay_;
    std::uint64_t replay_work_ = 0;
    bool walked_region_ = false;
    std::shared_ptr<const xref::EncodedIndex> built_;
    bool regional_ = false;
    bool retry_full_ = false;
    std::chrono::steady_clock::time_point retry_at_{};
    bool directory_saved_ = false;
    std::unordered_set<std::uint32_t> published_;
    std::uint32_t last_publish_ = UINT32_MAX;
    std::unique_ptr<RegionPublisher> publisher_;
    std::unique_ptr<xref::RegionArchives> archives_;
    void publish(const std::filesystem::path &file, std::uint32_t region,
                 const std::shared_ptr<const xref::EncodedIndex> &index);
};
} // namespace dfa::native
