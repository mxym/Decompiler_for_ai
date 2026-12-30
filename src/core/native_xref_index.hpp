#pragma once

#include "native_xref_scratch.hpp"
#include "dfa/native_query.hpp"
#include <span>
#include <utility>

namespace dfa::native { struct Image; struct CacheWrite; }
namespace dfa::native::xref {
enum class Detail { Silent, Compact, Full };
enum class Selection { All, DirectCalls };
enum Stop : std::uint32_t { Complete, BitmapIO = 4, EdgeIO, PredecessorIO };
enum Issue : std::uint32_t {
    BadEntry = 1, BadPdata = 2, BadExports = 4, BadTls = 8, BadGuard = 16, UnmappedFlow = 32, BadRelocations = 64,
    SymbolRoots = 128, BadElfLoader = 256, BadElfLandings = 512, BadCrt = 1024
};
struct Stats {
    std::uint32_t instructions = 0, stops = 0;
    std::uint64_t edges = 0;
    std::uint32_t rows = 0, table_rows = 0;
    Stop stop = Complete;
    std::uint32_t unresolved_calls = 0, unresolved_jumps = 0, issues = 0;
    std::uint32_t exports = 0, tls = 0, guard = 0;
};

// A packed record sorts by target low 16 bits, source RVA, then kind.
using Bucket = std::vector<std::uint64_t>;
constexpr unsigned bucket_shift = 16;
constexpr std::uint32_t bucket_mask = (1u << bucket_shift) - 1;
inline constexpr std::uint32_t run_edges = 4u << 20;
struct EdgeStorageError {};
class SourceReplay;

class EncodedIndex {
public:
    explicit EncodedIndex(const Image *source = nullptr) : source_(source) {}
    Stats stats;
    // Each non-final flush contains run_edges references. If scratch storage
    // fails, the completed run is kept so the caller can report exact coverage.
    // A concurrent producer supplies its coverage snapshot for this run.
    bool flush(std::vector<Bucket> &buckets, std::uint32_t count, bool final, std::uint32_t first_bucket = 0,
               std::span<const std::uint8_t> literal = {}, const Stats *snapshot = nullptr);
    NativeAnswer find(std::uint32_t target, std::uint32_t limit, std::uint32_t skip, Detail detail=Detail::Full,
                      Selection selection=Selection::All) const;
    bool exceeds_disk_limit() const;
    // A recovered single run can be retained for a pending cache write.
    std::size_t single_run_capacity() const {
        return parts_.size() == 1 && !parts_[0].memory.empty() ? parts_[0].memory.capacity() : SIZE_MAX;
    }
    bool save(const std::filesystem::path &path) const;
    bool save_directory(const std::filesystem::path &path) const;
    // False indicates a retryable publication failure. Empty regions and
    // regions exceeding the hard file budget require no publication. A
    // deferred write borrows the immutable runs until the batch finishes.
    bool cache_region(const std::filesystem::path &path, std::uint32_t region,
                      const std::filesystem::path &directory, CacheWrite *deferred = nullptr) const;
    static std::span<const std::uint8_t> checked_directory(std::span<const std::uint8_t> file);
    // The following directory queries share one verified view per mapping.
    static std::optional<NativeAnswer> empty_region(std::span<const std::uint8_t> directory, std::uint32_t region,
                                                   Detail detail=Detail::Full);
    static bool within_replay_budget(std::span<const std::uint8_t> directory, std::uint64_t work);
    static void prepare_replay(std::span<const std::uint8_t> directory, SourceReplay &replay);
    static std::optional<EncodedIndex> recover_region(std::span<const std::uint8_t> directory,
                                                       const Image &image, std::uint32_t region, std::uint64_t &work,
                                                       SourceReplay *replay = nullptr);
    static std::span<const std::uint8_t> checked_region(std::span<const std::uint8_t> file, std::uint32_t region);
    static std::optional<NativeAnswer> from_disk(std::span<const std::uint8_t> data, std::uint32_t target,
                                                  std::uint32_t limit, std::uint32_t skip, bool regional = false,
                                                  const Image *source = nullptr, Detail detail=Detail::Full,
                                                  Selection selection=Selection::All);
    static std::span<const std::uint8_t> checked_index(std::span<const std::uint8_t> file);
    // The owner verifies a mapping once before reusing its body.
    static std::optional<NativeAnswer> from_verified_disk(std::span<const std::uint8_t> data, std::uint32_t target,
                                                  std::uint32_t limit, std::uint32_t skip, bool regional,
                                                  const Image *source, Detail detail,
                                                  Selection selection=Selection::All);

private:
    struct Part {
        std::vector<std::uint8_t> memory;
        std::vector<std::uint8_t> plan_rows, plan_pool;
        // Canonical runs remain independently sliceable for regional caches.
        // Only the full disk representation shares equal source-offset frames.
        std::vector<std::pair<std::uint32_t, std::uint32_t>> shared;
        std::size_t savings = 0;
        ScratchMapping mapping;
        std::span<const std::uint8_t> bytes() const {
            return memory.empty() ? mapping.bytes() : std::span<const std::uint8_t>(memory);
        }
        void find_shared(std::span<const std::uint8_t> run);
        std::vector<std::uint8_t> compact() const;
        std::size_t disk_size() const { return bytes().size() - savings; }
    };
    std::vector<Part> parts_;
    const Image *source_;
    std::size_t resident_ = 0, plan_bytes_ = 0;
};

// Number of decode steps, or zero if the span could not be walked exactly.
unsigned scan_source_span(const Image &image, std::uint32_t first, std::uint32_t last, std::uint32_t region,
                          std::uint32_t count, Bucket &records);
} // namespace dfa::native::xref
