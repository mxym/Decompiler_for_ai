#pragma once
#include "dfa/native_query.hpp"
#include "dfa/mapped_file.hpp"
#include "gpu_device.hpp"
#include "search_pattern.hpp"
#include <array>
#include <optional>

namespace dfa {
namespace search_detail { class BlockIndex; }

class SessionSearch {
public:
    // bytes is a view of file when supplied. offset is relative to the selected artifact.
    SessionSearch(std::span<const std::uint8_t> bytes, GpuMode gpu, bool fold, std::size_t offset = 0,
                  const MappedFile *file = nullptr, const search_detail::BlockIndex *index = nullptr);
    NativeAnswer query(std::string_view word, std::uint32_t limit, bool resume);

private:
    using Pattern = search_detail::Pattern;
    static constexpr std::size_t tile_size = 16u << 20, halo = 255, capacity = 4096;
    static constexpr std::size_t probe_size = 128u << 10, read_size = 1u << 20;
    std::span<const std::uint8_t> data;
    GpuMode mode;
    bool ignore_case, active = false, failed = false, words_dirty = true;
    std::array<std::optional<Pattern>, 2> patterns;
    std::array<std::size_t, 2> next{};
    std::size_t cursor = 0, skipped_bytes = 0, previous_scan = 0, lookahead = 0;
    std::size_t file_offset, dense_end = 0, found_base = 0, found_end = 0, found_pos = 0;
    std::string_view narrow_encoding;
    std::vector<std::uint16_t> words;
    std::vector<gpu::Buffer> resident;
    gpu::Buffer scratch, terms, offsets;
    std::vector<std::uint32_t> found;
    const MappedFile *source;
    std::size_t source_offset, input_begin = 0, input_end = 0;
    std::vector<std::uint8_t> input;
    enum class ReadMode { Local, Parallel, Buffered, Disk };
    ReadMode access;
    bool anchors_sampled = false;
    const search_detail::BlockIndex *block_index;
    std::optional<MappedFile::Ranges> allocated;
    MappedFile::Ranges candidates;
    std::size_t range_index = 0;
    bool filtered = false;
    bool emit(NativeAnswer &out, unsigned term, std::size_t at, unsigned limit);
    bool scan_cpu(NativeAnswer &out, std::size_t end, unsigned limit);
    bool scan_bytes(NativeAnswer &out, std::span<const std::uint8_t> bytes, std::size_t base, std::size_t end,
                    unsigned limit);
    template<class Match>
    bool visit_hits(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t first, std::size_t end,
                    Match match) const;
    std::span<const std::uint8_t> read_window(std::size_t at, std::size_t length);
    std::size_t first_parallel(std::size_t first, std::size_t end) const;
    static ReadMode read_mode(std::size_t length);
#ifdef _WIN32
    bool scan_disk(NativeAnswer &out, std::size_t end, unsigned limit);
#endif
    bool consume_hits(NativeAnswer &out, unsigned limit);
    std::optional<bool> scan_gpu(gpu::Device &device, NativeAnswer &out, std::size_t base, std::size_t end,
                                 unsigned limit);
};
} // namespace dfa
