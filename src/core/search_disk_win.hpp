#pragma once
#ifdef _WIN32
#include "search_extents.hpp"
#include "mapped_file_path.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <malloc.h>
#include <memory>
#include <span>
#include <windows.h>
#include <winioctl.h>
#include <optional>
#include <utility>
#include <vector>

namespace dfa::search_detail {
// Independent file pointers let cached reads run on multiple workers. Every
// buffer includes both context sides and the lookahead of the last possible
// start. A slot is reused only after the foreground has committed its range.
class ParallelReadSlot {
    HANDLE file_=INVALID_HANDLE_VALUE;
    std::unique_ptr<std::uint8_t[]> owned_;
    std::span<std::uint8_t> data_;
public:
    std::span<const std::uint8_t> bytes;
    std::size_t base=0,begin=0,end=0,first=0;
    double compute_ms=0;
    ParallelReadSlot()=default;
    ParallelReadSlot(const ParallelReadSlot &)=delete;
    ParallelReadSlot &operator=(const ParallelReadSlot &)=delete;
    ~ParallelReadSlot() { if (file_!=INVALID_HANDLE_VALUE) CloseHandle(file_); }
    bool open(HANDLE original,std::size_t capacity,std::span<std::uint8_t> host={}) {
        file_=ReOpenFile(original,GENERIC_READ,FILE_SHARE_READ|FILE_SHARE_WRITE|FILE_SHARE_DELETE,0);
        if (file_==INVALID_HANDLE_VALUE) return false;
        if (host.size()<capacity) {
            owned_.reset(new(std::nothrow) std::uint8_t[capacity]);
            if (!owned_) return false;
            host={owned_.get(),capacity};
        }
        data_=host.first(capacity);
        return true;
    }
    bool read(std::size_t lo,std::size_t hi,std::size_t length,std::size_t context,std::size_t ahead,
              std::size_t origin=0) {
        base=lo-std::min(lo,context);
        begin=lo-base;
        end=hi-base;
        const auto size=end+std::min(ahead,length-hi);
        bytes={};
        if (size>data_.size() || size>MAXDWORD || origin>SIZE_MAX-base) return false;
        const auto absolute=origin+base;
        OVERLAPPED range{};
        range.Offset=static_cast<DWORD>(absolute);
        range.OffsetHigh=static_cast<DWORD>(std::uint64_t(absolute)>>32);
        DWORD n=0;
        if (!ReadFile(file_,data_.data(),static_cast<DWORD>(size),&n,&range) || n!=size) return false;
        bytes=data_.first(size);
        return true;
    }
};

class DiskReadQueue {
    struct Slot {
        OVERLAPPED operation{};
        bool pending = false;
    };
    std::array<Slot, 3> slots_{};
    std::uint8_t *memory_ = nullptr;
    std::size_t stride_ = 0, prefix_ = 0;

  public:
    DiskReadQueue(const std::filesystem::path &path, HANDLE original) {
        constexpr DWORD share = FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE;
        constexpr DWORD flags = FILE_FLAG_NO_BUFFERING | FILE_FLAG_OVERLAPPED;
        file = original == INVALID_HANDLE_VALUE
                   ? CreateFileW(windows_input_path(path).c_str(), GENERIC_READ, share, nullptr, OPEN_EXISTING, flags, nullptr)
                   : ReOpenFile(original, GENERIC_READ, share, flags);
    }
    DiskReadQueue(const DiskReadQueue &) = delete;
    DiskReadQueue &operator=(const DiskReadQueue &) = delete;
    ~DiskReadQueue() {
        for (auto &s : slots_) {
            if (s.pending) {
                CancelIoEx(file, &s.operation);
                DWORD ignored;
                GetOverlappedResult(file, &s.operation, &ignored, TRUE);
            }
            if (s.operation.hEvent)
                CloseHandle(s.operation.hEvent);
        }
        _aligned_free(memory_);
        if (file != INVALID_HANDLE_VALUE)
            CloseHandle(file);
    }
    bool allocate(std::size_t prefix, std::size_t step) {
        prefix_ = prefix;
        stride_ = prefix + step;
        memory_ = static_cast<std::uint8_t *>(_aligned_malloc(slots_.size() * stride_, step));
        if (!memory_)
            return false;
        for (auto &s : slots_) {
            s.operation.hEvent = CreateEventW(nullptr, TRUE, FALSE, nullptr);
            if (!s.operation.hEvent)
                return false;
        }
        return true;
    }
    auto data(std::size_t sequence) const { return memory_ + (sequence % slots_.size()) * stride_ + prefix_; }
    bool submit_range(std::size_t sequence,std::uint64_t offset,std::size_t bytes) {
        auto &s = slots_[sequence % slots_.size()];
        const auto event = s.operation.hEvent;
        s.operation = {};
        s.operation.hEvent = event;
        s.operation.Offset = static_cast<DWORD>(offset);
        s.operation.OffsetHigh = static_cast<DWORD>(offset >> 32);
        s.pending = ReadFile(file, data(sequence), static_cast<DWORD>(bytes), nullptr, &s.operation) ||
                    GetLastError() == ERROR_IO_PENDING;
        return s.pending;
    }
    bool submit(std::size_t sequence,std::size_t step) {
        return submit_range(sequence,std::uint64_t(sequence)*step,step);
    }
    bool receive(std::size_t sequence, std::size_t bytes) {
        auto &s = slots_[sequence % slots_.size()];
        DWORD received = 0;
        const auto ok = GetOverlappedResult(file, &s.operation, &received, TRUE);
        s.pending = false;
        return ok && received == bytes;
    }
    HANDLE file;
};

// Retain raw boundaries so the reader can synthesize surrounding zeroes.
using DiskRanges = std::vector<std::pair<std::size_t, std::size_t>>;
inline std::optional<DiskRanges> sparse_ranges(HANDLE file, std::size_t first, std::size_t length,
                                              bool one_batch = false) {
    SearchExtents result(length - first);
    std::array<FILE_ALLOCATED_RANGE_BUFFER, 1024> output;
    FILE_ALLOCATED_RANGE_BUFFER query{};
    query.FileOffset.QuadPart = static_cast<LONGLONG>(first);
    while (static_cast<std::uint64_t>(query.FileOffset.QuadPart) < length) {
        const auto cursor = static_cast<std::size_t>(query.FileOffset.QuadPart);
        query.Length.QuadPart = static_cast<LONGLONG>(length - cursor);
        DWORD returned = 0;
        const auto ok = DeviceIoControl(file, FSCTL_QUERY_ALLOCATED_RANGES, &query, sizeof(query), output.data(),
                                        sizeof(output), &returned, nullptr);
        if ((!ok && (one_batch || GetLastError() != ERROR_MORE_DATA)) || returned % sizeof(output[0]))
            return {};
        auto next = cursor;
        for (std::size_t i = 0; i < returned / sizeof(output[0]); ++i) {
            const auto &entry = output[i];
            if (entry.FileOffset.QuadPart < 0 || entry.Length.QuadPart <= 0)
                return {};
            const auto offset = static_cast<std::uint64_t>(entry.FileOffset.QuadPart);
            if (offset >= length)
                continue;
            const auto start = static_cast<std::size_t>(offset);
            const auto count = std::min<std::uint64_t>(entry.Length.QuadPart, length - start);
            const auto end = start + static_cast<std::size_t>(count);
            if (end <= cursor) // The filesystem may round the input offset down.
                continue;
            if (end < next || (next != cursor && start < next))
                return {};
            next = end;
            result.append(std::max(first, start), end);
        }
        if (ok)
            return std::move(result.ranges);
        if (next == cursor)
            return {};
        query.FileOffset.QuadPart = static_cast<LONGLONG>(next);
    }
    return std::move(result.ranges);
}

inline std::optional<DiskRanges> sparse_directory(HANDLE file, std::size_t length, bool one_batch = false) {
    // On NTFS a recent cached rewrite can leave nonzero bytes invisible to
    // QUERY_ALLOCATED_RANGES until a section is created. Drop the section
    // before asking, since a live mapping can also include cached holes.
    const auto section = CreateFileMappingW(file, nullptr, PAGE_READONLY, 0, 0, nullptr);
    if (!section)
        return {};
    CloseHandle(section);
    auto ranges = sparse_ranges(file, 0, length, one_batch);
    if (ranges && ranges->empty()) {
        FILE_STANDARD_INFO info{};
        if (!GetFileInformationByHandleEx(file, FileStandardInfo, &info, sizeof(info)) || info.AllocationSize.QuadPart)
            return {};
    }
    return ranges;
}

inline bool exceeds_physical_memory(std::size_t length) {
    MEMORYSTATUSEX ram{};
    ram.dwLength = sizeof(ram);
    return GlobalMemoryStatusEx(&ram) && length >= ram.ullTotalPhys;
}

// Small, widely separated survivors should not fault whole mapped regions
// into the working set. Align physical requests, but expose only the owned
// starts and their exact lookahead. Retire in file order even if a later
// request finishes first. On failure, resume still names the first gap.
template<std::size_t step,class Window>
bool scan_disk_extents(DiskReadQueue &io,std::size_t length,std::size_t ahead,std::size_t &resume,
                       Window &visit,std::size_t finish,std::span<const Extent> ranges,std::size_t origin) {
    constexpr std::size_t alignment=4096;
    if (step<alignment || ahead>step-alignment || origin>finish || !io.allocate(0,step)) return false;
    struct Chunk {std::size_t base,first,last,visible,expected;};
    std::array<Chunk,3> chunks;
    std::size_t sent=0,taken=0;
    auto retire=[&]() -> std::optional<bool> {
        const auto &c=chunks[taken%chunks.size()];
        if (!io.receive(taken,c.expected)) return false;
        if (visit(std::span<const std::uint8_t>(io.data(taken),c.visible),c.base,c.first-c.base,c.last-c.base))
            return true;
        resume=c.last;
        ++taken;
        return {};
    };
    for (auto [lo,hi]:ranges) {
        if (lo>hi || hi>finish-origin) return false;
        auto first=std::max(resume,origin+lo);
        while (first<origin+hi) {
            if (sent-taken==chunks.size()) {
                if (auto done=retire()) return *done;
            }
            const auto base=first-first%alignment;
            const auto last=first+std::min(origin+hi-first,step-(first-base)-ahead);
            const auto visible=last-base+std::min(ahead,finish-last);
            const auto request=(visible+alignment-1)/alignment*alignment;
            chunks[sent%chunks.size()]={base,first,last,visible,std::min(request,length-base)};
            if (!io.submit_range(sent,base,request)) return false;
            ++sent;
            first=last;
        }
    }
    while (taken!=sent) {
        if (auto done=retire()) return *done;
    }
    return true;
}

// Each interval ends on the ordinary search block boundary. On a rejected or
// short read the caller can resume there with a buffered handle.
template <std::size_t search_block, std::size_t step, class Window>
bool scan_large_disk_file(const std::filesystem::path &path, std::size_t length, std::size_t ahead, std::size_t context,
                          std::size_t &resume, Window window, std::size_t finish = SIZE_MAX,
                          HANDLE original = INVALID_HANDLE_VALUE,std::span<const Extent> ranges={},
                          std::size_t origin=0) {
    finish = std::min(finish, length);
    if (resume >= finish)
        return resume == finish;
    if (length < step || ahead > step || context > step)
        return false;
    std::error_code ec;
    const auto absolute = std::filesystem::absolute(path, ec);
    if (ec || GetDriveTypeW(absolute.root_path().c_str()) != DRIVE_FIXED)
        return false;
    DiskReadQueue io(path, original);
    BY_HANDLE_FILE_INFORMATION info{};
    if (io.file == INVALID_HANDLE_VALUE || GetFileType(io.file) != FILE_TYPE_DISK ||
        !GetFileInformationByHandle(io.file, &info) ||
        (info.dwFileAttributes & (FILE_ATTRIBUTE_COMPRESSED | FILE_ATTRIBUTE_SPARSE_FILE | FILE_ATTRIBUTE_ENCRYPTED |
                                  FILE_ATTRIBUTE_OFFLINE | FILE_ATTRIBUTE_REPARSE_POINT)) ||
        ((std::uint64_t(info.nFileSizeHigh) << 32) | info.nFileSizeLow) != length)
        return false;
    if (!ranges.empty())
        return scan_disk_extents<step>(io,length,ahead,resume,window,finish,ranges,origin);
    // Buffer addresses, offsets and transfer lengths share the same chunk
    // alignment, including the read containing a partial final sector.
    const auto prefix = ((search_block + ahead + context + step - 1) / step) * step;
    static_assert(search_block && step % search_block == 0);
    const auto first = (resume - std::min(resume, context)) / step;
    const auto chunks = 1 + (finish - 1) / step;
    if (!io.allocate(prefix, step) || !io.submit(first, step) || (chunks - first > 1 && !io.submit(first + 1, step)))
        return false;
    std::size_t kept = 0;
    for (std::size_t i = first; i < chunks; ++i) {
        const auto offset = i * step, count = std::min(step, finish - offset);
        if (!io.receive(i, std::min(step, length - offset)))
            return false;
        if (chunks - i > 2 && !io.submit(i + 2, step))
            return false;
        const auto current = io.data(i);
        const auto loaded = offset + count, base = offset - kept;
        const auto end = loaded == finish ? finish : (loaded - std::min(loaded, ahead)) / search_block * search_block;
        if (end > resume) {
            if (window(std::span<const std::uint8_t>(current - kept, count + kept), base, resume - base, end - base))
                return true;
            resume = end;
        }
        if (loaded == finish)
            break;
        kept = loaded - std::min(loaded, resume - std::min(resume, context));
        // Only this prefix is touched while the disjoint payload is in flight.
        std::memcpy(io.data(i + 1) - kept, current + count - kept, kept);
    }
    return true;
}
} // namespace dfa::search_detail
#endif
