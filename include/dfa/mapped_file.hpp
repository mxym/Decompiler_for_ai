#pragma once
#include "dfa/file_snapshot.hpp"
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <optional>
#ifdef _WIN32
#include <functional>
#include <mutex>
#include <stop_token>
#endif
#include <span>
#include <string>
#include <utility>
#include <vector>
namespace dfa {
class MappedFile {
public:
    explicit MappedFile(const std::filesystem::path& path);
    ~MappedFile();
    MappedFile(const MappedFile&) = delete;
    MappedFile& operator=(const MappedFile&) = delete;
    MappedFile(MappedFile&& other) noexcept;
    MappedFile& operator=(MappedFile&& other) noexcept;
    bool valid() const noexcept { return error_.empty(); }
    std::span<const std::uint8_t> bytes() const noexcept { return {data_, size_}; }
    std::size_t size() const noexcept { return size_; }
    const std::string& error() const noexcept { return error_; }
#ifdef _WIN32
    void *native_handle() const noexcept { return file_; }
    // Pin this particular opened file against writes and identify all
    // its bytes. A memory-mapped write can be visible before a new USN.
    bool pin_contents(std::stop_token stop={}) const;
    // Omit unaddressable file gaps only for a self-contained image.
    // The search index always covers the entire input.
    std::string content_stamp(std::stop_token stop={},
        std::span<const std::pair<std::size_t,std::size_t>> ranges={}) const;
#else
    int native_handle() const noexcept { return fd_; }
#endif
    // Metadata belongs to the opened handle; hashing uses the same mapped bytes
    // as the caller's parser. This is not an immutable copy under concurrent writes.
    FileSnapshot snapshot() const;
    // Read from the same open file without faulting an entire mapped range
    // into this process's working set.
    bool read_at(std::size_t offset,std::span<std::uint8_t> out) const;
    using Ranges = std::vector<std::pair<std::size_t,std::size_t>>;
#ifdef _WIN32
    // Visit ordered windows from the same open file. A true visitor result stops
    // early. On an I/O failure, offset identifies the first unfinished interval.
    using WindowVisitor = std::function<bool(std::span<const std::uint8_t>, std::size_t base, std::size_t first,
                                             std::size_t last)>;
    bool read_disk_windows(std::size_t &offset,std::size_t end,std::size_t lookahead,const WindowVisitor &visit,
                           std::span<const Ranges::value_type> ranges={},std::size_t origin=0) const;
#endif
    // Conservative file offsets in [begin,end). Gaps are known zeroes.
    std::optional<Ranges> allocated_ranges(std::size_t begin = 0, std::size_t end = std::size_t(-1)) const;
private:
    void reset() noexcept;
    const std::uint8_t* data_{nullptr};
    std::size_t size_{0};
    std::string error_;
    FileSnapshot metadata_;
#ifdef _WIN32
    void* file_{reinterpret_cast<void*>(-1)};
    void* mapping_{nullptr};
    mutable std::timed_mutex stamp_lock_;
    mutable void *read_guard_=nullptr;
    mutable std::string content_stamp_;
    std::optional<Ranges> early_ranges_;
#else
    int fd_{-1};
#endif
};
}
