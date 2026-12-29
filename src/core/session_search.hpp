#pragma once
#include "dfa/native_query.hpp"
#include "dfa/mapped_file.hpp"
#include "gpu_device.hpp"
#include "search_cache.hpp"
#include "search_parallel.hpp"
#include "search_text.hpp"
#include "search_literals.hpp"
#include <array>
#include <memory>
#include <optional>

namespace dfa {
namespace native { struct Image; }
namespace search_detail {
class BlockIndex;
struct SearchSelection;
void describe_hits(const native::Image &image,NativeAnswer &result,const SearchSelection *selection=nullptr);
}

class SessionSearch {
public:
    SessionSearch(GpuMode gpu, bool fold) : mode(gpu), ignore_case(fold) {}
    void encoding(bool big,bool little);
    enum class ReadMode { Local, Parallel, Buffered, Disk };
    static ReadMode read_mode(std::size_t length);
    static std::size_t literal_budget(ReadMode access);
    // Ranges belong to the same artifact. Keep its verified queries and GPU tiles across selections.
    void select_range(std::span<const std::uint8_t> bytes, std::size_t offset,
                      const MappedFile *file, search_detail::BlockIndex *index, ReadMode access);
    NativeAnswer query(std::string_view word, std::uint32_t limit, bool resume, std::size_t occupied = 0);

private:
    using Pattern = search_detail::Pattern;
    static constexpr std::size_t tile_size = 16u << 20, halo = 255, capacity = 4096;
    static constexpr std::size_t probe_size = 128u << 10, read_size = 1u << 20;
    std::span<const std::uint8_t> data;
    GpuMode mode;
    bool ignore_case, active = false, failed = false, words_dirty = true;
    bool big_only=false,little_only=false;
    std::optional<search_detail::TextQuery> text_;
    std::array<std::size_t,3> text_next_{};
    std::array<std::optional<Pattern>, 2> patterns;
    search_detail::LiteralQuery literal;
    std::array<std::size_t, 2> next{};
    std::size_t cursor = 0, lookahead = 0, delivery_end = 0;
    std::size_t file_offset = 0, dense_end = 0, found_base = 0, found_end = 0, found_pos = 0;
    std::string_view narrow_encoding;
    std::vector<std::uint16_t> words;
    search_detail::SearchCache<gpu::Buffer> resident;
    std::unique_ptr<search_detail::ParallelSearch> workers;
    unsigned worker_count=0;
    struct WindowProof {
        std::uint64_t absent = 0;
    };
    struct Sample {
        std::uint64_t signature = 0;
        std::size_t offset = 0;
        std::weak_ptr<WindowProof> proof;
        bool repeated = false;
    };
    search_detail::SearchCache<std::shared_ptr<WindowProof>> windows;
    std::array<Sample, 256> samples{};
    struct Witness {
        std::size_t offset = SIZE_MAX;
        std::vector<std::uint8_t> bytes;
    };
    std::array<Witness, 2> witnesses;
    unsigned current_witness = 0;
    std::uint64_t query_id = 0;
    WindowProof *identify_window(std::size_t base);
    std::span<const std::uint8_t> witness(std::size_t offset);
    gpu::Buffer scratch, terms, offsets;
    std::vector<std::uint32_t> found;
    const MappedFile *source = nullptr;
    bool stable=true;
    std::size_t source_offset = 0, input_begin = 0, input_end = 0;
    std::vector<std::uint8_t> input;
    ReadMode access = ReadMode::Local;
    bool anchors_sampled = false, allocation_checked = false, saw_buffered_sweep = false;
    search_detail::BlockIndex *block_index = nullptr;
    std::size_t probe_end = 0;
    std::optional<MappedFile::Ranges> allocated;
    std::size_t allocation_begin = 0, allocation_end = 0;
    MappedFile::Ranges candidates;
    std::size_t range_index = 0;
    bool filtered = false, learning = false, learning_literals = false, parallel_candidates = false;
    bool deferred_index=false;
    bool nearby_hit(std::size_t first,std::size_t size) const;
    void prepare_index(std::string_view word,std::size_t occupied);
    void observe(std::span<const std::uint8_t> bytes,std::size_t base,std::size_t first,std::size_t end,
                 bool parallel=false,bool streamed=false);
    // Completed sparse queries fit in memory. Partially read or dense queries
    // can still skip the already verified prefix on another search for the word.
    struct SavedQuery {
        std::string word;
        std::vector<NativeAnswer::Hit> hits;
        std::size_t offset = 0, length = 0;
        std::size_t first=0,verified=0;
        std::uint64_t last_used = 0;
        bool complete = false,has_bom = false;
        bool project(std::size_t begin,std::size_t end,bool current_bom,std::vector<NativeAnswer::Hit> &result) const;
    };
    static constexpr std::size_t saved_count = 64, saved_hit_limit = 256;
    std::array<SavedQuery, saved_count> saved;
    std::size_t saved_slot = saved_count, replay_pos = 0;
    std::vector<NativeAnswer::Hit> subset;
    bool projected = false;
    std::uint64_t use_order = 0;
    NativeAnswer scan(std::string_view word, unsigned limit, bool resume, std::size_t start, std::size_t occupied);
    NativeAnswer scan_text(std::string_view word,unsigned limit,bool resume,std::size_t start,std::size_t occupied);
    bool scan_text_window(NativeAnswer &out,std::span<const std::uint8_t> bytes,std::size_t base,
                          std::size_t end,unsigned limit);
    std::size_t page_end(std::size_t at) const;
    bool emit(NativeAnswer &out, unsigned term, std::size_t at, unsigned limit);
    bool scan_cpu(NativeAnswer &out, std::size_t end, unsigned limit);
    bool scan_bytes(NativeAnswer &out, std::span<const std::uint8_t> bytes, std::size_t base, std::size_t end,
                    unsigned limit,bool streamed=false,bool staged=false);
    template<class Match>
    bool visit_hits(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t first, std::size_t end,
                    Match match) const;
    std::span<const std::uint8_t> read_window(std::size_t at, std::size_t length);
    std::span<const std::uint8_t> window_bytes(std::size_t at, std::size_t length);
    search_detail::ParallelSearch &pool();
    void sample_anchors(std::span<const std::uint8_t> bytes);
#ifdef _WIN32
    bool scan_parallel_file(NativeAnswer &out,unsigned limit,std::size_t end);
    bool scan_disk(NativeAnswer &out, unsigned limit, gpu::Device *device, std::size_t end);
#endif
    bool consume_hits(NativeAnswer &out, unsigned limit);
    std::optional<bool> scan_tile(gpu::Device &device, NativeAnswer &out, std::size_t base, std::size_t end,
                                  unsigned limit, std::span<const std::uint8_t> streamed = {});
    std::optional<bool> scan_gpu(gpu::Device &device, NativeAnswer &out, std::size_t base, std::size_t end,
                                 unsigned limit, std::span<const std::uint8_t> bytes,bool cacheable,bool staged=false);
};
} // namespace dfa
