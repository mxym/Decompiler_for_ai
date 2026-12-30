#include "dfa/mapped_file.hpp"
#include "dfa/sha256.hpp"
#include "search_extents.hpp"
#include <chrono>
#include <algorithm>
#include <cerrno>
#include <limits>
#include <system_error>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include "content_stamp.hpp"
#include "mapped_file_path.hpp"
#include "dfa/path_utf8.hpp"
#include "search_disk_win.hpp"
#include <atomic>
#include <memory>
#include <thread>
#include <utility>
#else
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif

namespace dfa {
namespace {
#ifdef _WIN32
std::string win32_failure(const char* operation, DWORD code) {
    const std::error_code error(static_cast<int>(code), std::system_category());
    return std::string(operation) + " failed (Win32 " + std::to_string(code) + "): " + error_message_utf8(error);
}
#endif
#if !defined(_WIN32) || !defined(_MSC_VER)
std::optional<std::filesystem::file_time_type> native_write_time(std::int64_t seconds,std::int64_t nanos){
    using Time=std::filesystem::file_time_type;
    using Duration=Time::duration;
    const auto base=Time::clock::from_sys(std::chrono::sys_seconds{std::chrono::seconds{seconds}});
    // Check representability before the integral duration conversion. Leave an
    // unrepresentable timestamp absent without discarding readable file bytes.
    const auto ticks=std::chrono::duration<long double,Duration::period>(base.time_since_epoch()).count();
    const auto margin=std::chrono::duration<long double,Duration::period>(std::chrono::seconds{1}).count();
    if(ticks<static_cast<long double>(std::numeric_limits<Duration::rep>::lowest())+margin||
       ticks>static_cast<long double>(std::numeric_limits<Duration::rep>::max())-margin)return {};
    return Time{std::chrono::duration_cast<Duration>(base.time_since_epoch())+
                std::chrono::duration_cast<Duration>(std::chrono::nanoseconds{nanos})};
}
#endif
}
MappedFile::MappedFile(const std::filesystem::path& path) {
    metadata_.path=path;
#ifdef _WIN32
    HANDLE f=CreateFileW(windows_input_path(path).c_str(),GENERIC_READ,FILE_SHARE_READ|FILE_SHARE_WRITE|FILE_SHARE_DELETE,nullptr,OPEN_EXISTING,FILE_ATTRIBUTE_NORMAL,nullptr);
    if(f==INVALID_HANDLE_VALUE){error_=win32_failure("CreateFileW",GetLastError());return;} file_=f;
    BY_HANDLE_FILE_INFORMATION info{};
    SetLastError(ERROR_SUCCESS);
    const auto type=GetFileType(f);
    if(type!=FILE_TYPE_DISK){
        const auto code=GetLastError();
        error_=(type==FILE_TYPE_UNKNOWN&&code!=ERROR_SUCCESS)?win32_failure("GetFileType",code):"opened input is not a readable regular disk file";
        reset();return;
    }
    if(!GetFileInformationByHandle(f,&info)){error_=win32_failure("GetFileInformationByHandle",GetLastError());reset();return;}
    if(info.dwFileAttributes&FILE_ATTRIBUTE_DIRECTORY){
        error_="opened input is not a readable regular disk file";reset();return;
    }
    const auto size=(std::uint64_t(info.nFileSizeHigh)<<32)|info.nFileSizeLow;
    if(size>std::numeric_limits<std::size_t>::max()){error_="input exceeds addressable mapping size";reset();return;}
    size_=static_cast<std::size_t>(size);metadata_.exists=true;metadata_.size=size_;
    const auto ticks=(std::uint64_t(info.ftLastWriteTime.dwHighDateTime)<<32)|info.ftLastWriteTime.dwLowDateTime;
#ifdef _MSC_VER
    // Microsoft file_clock uses native FILETIME's 1601 epoch and 100 ns ticks.
    if(ticks<=static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))
        metadata_.write_time=std::filesystem::file_time_type{std::filesystem::file_time_type::duration{static_cast<std::int64_t>(ticks)}};
#else
    metadata_.write_time=native_write_time(static_cast<std::int64_t>(ticks/10000000)-11644473600LL,static_cast<std::int64_t>(ticks%10000000)*100);
#endif
    if(size_==0)return;
    if (info.dwFileAttributes & FILE_ATTRIBUTE_SPARSE_FILE) {
        // Limit work at open to one request. Fragmented files still enumerate
        // only the requested search interval on demand.
        std::error_code ec;
        const auto absolute = std::filesystem::absolute(path, ec);
        if (!ec && GetDriveTypeW(absolute.root_path().c_str()) == DRIVE_FIXED)
            early_ranges_ = search_detail::sparse_directory(f, size_, true);
    }
    HANDLE m=CreateFileMappingW(f,nullptr,PAGE_READONLY,0,0,nullptr); if(!m){error_=win32_failure("CreateFileMappingW",GetLastError());reset();return;} mapping_=m;
    void* v=MapViewOfFile(m,FILE_MAP_READ,0,0,0); if(!v){error_=win32_failure("MapViewOfFile",GetLastError());reset();return;} data_=static_cast<const std::uint8_t*>(v);
#else
    fd_=::open(path.c_str(),O_RDONLY|O_CLOEXEC); if(fd_<0){error_="open failed";return;}
    struct stat st{}; if(fstat(fd_,&st)!=0||st.st_size<0||!S_ISREG(st.st_mode)){error_="opened input is not a readable regular file";reset();return;}
    if(static_cast<std::uintmax_t>(st.st_size)>std::numeric_limits<std::size_t>::max()){error_="input exceeds addressable mapping size";reset();return;}
    size_=static_cast<std::size_t>(st.st_size);metadata_.exists=true;metadata_.size=size_;
#ifdef __APPLE__
    metadata_.write_time=native_write_time(st.st_mtimespec.tv_sec,st.st_mtimespec.tv_nsec);
#else
    metadata_.write_time=native_write_time(st.st_mtim.tv_sec,st.st_mtim.tv_nsec);
#endif
    if(size_==0)return;
    void* v=mmap(nullptr,size_,PROT_READ,MAP_PRIVATE,fd_,0); if(v==MAP_FAILED){data_=nullptr;error_="mmap failed";reset();return;} data_=static_cast<const std::uint8_t*>(v);
#endif
}
MappedFile::~MappedFile(){reset();}
#ifdef _WIN32
namespace {
struct ReadPin {
    HANDLE handle;
    explicit ReadPin(HANDLE file):handle(ReOpenFile(file,GENERIC_READ,FILE_SHARE_READ,0)) {}
    ~ReadPin() { if (handle!=INVALID_HANDLE_VALUE) CloseHandle(handle); }
    ReadPin(const ReadPin &)=delete;
    ReadPin &operator=(const ReadPin &)=delete;

    bool read(std::size_t offset,std::span<std::uint8_t> bytes) const {
        while (!bytes.empty()) {
            OVERLAPPED range{};
            range.Offset=static_cast<DWORD>(offset);
            range.OffsetHigh=static_cast<DWORD>(std::uint64_t(offset)>>32);
            DWORD n=0;
            if (!ReadFile(handle,bytes.data(),static_cast<DWORD>(bytes.size()),&n,&range) || !n) return false;
            offset+=n;
            bytes=bytes.subspan(n);
        }
        return true;
    }
};

// Hash every byte. All workers use independent file positions on the same
// pinned file. Only one 256 KiB buffer per worker is resident. Feeding the
// ordered leaf digests to the root makes the result independent of scheduling.
std::string content_tree(const ReadPin &file,std::size_t start,std::size_t size,std::stop_token stop) {
    constexpr std::size_t block=ContentStamp::leaf_size, window=256u<<10, batch=4096;
    constexpr unsigned max_workers=24;
    const auto blocks=1+(size-1)/block;
    const auto available=std::clamp(std::thread::hardware_concurrency(),1u,max_workers);
    const auto workers=std::min<std::size_t>(available,1+(blocks-1)/4);
    std::vector<ContentStamp::Leaf> digests(std::min(blocks,batch));
    ContentStamp root(size);
    for (std::size_t first=0;first<blocks;first+=batch) {
        const auto count=std::min(batch,blocks-first);
        std::atomic_size_t cursor{};
        std::atomic_bool failed{};
        auto work=[&](const ReadPin &reader) {
            try {
                auto memory=std::make_unique_for_overwrite<std::uint8_t[]>(std::min(window,size));
                while (!failed.load(std::memory_order_relaxed) && !stop.stop_requested()) {
                    const auto i=cursor.fetch_add(1,std::memory_order_relaxed);
                    if (i>=count) break;
                    const auto offset=(first+i)*block;
                    const auto length=std::min(block,size-offset);
                    Sha256Hasher leaf;
                    for (std::size_t at=0;at<length;at+=window) {
                        const std::span bytes(memory.get(),std::min(window,length-at));
                        if (!reader.read(start+offset+at,bytes)) { failed=true; return; }
                        leaf.update(bytes);
                    }
                    digests[i]=ContentStamp::Leaf::finish(leaf,length);
                }
            } catch (const std::bad_alloc &) { failed=true; }
        };
        {
            std::array<std::jthread,max_workers-1> threads;
            for (std::size_t i=1;i<std::min(workers,count) && !stop.stop_requested();++i) {
                try {
                    threads[i-1]=std::jthread([&] {
                        const ReadPin reader(file.handle);
                        if (reader.handle!=INVALID_HANDLE_VALUE) work(reader);
                    });
                } catch (const std::system_error &) { break; }
            }
            work(file);
        }
        if (failed || stop.stop_requested()) return {};
        for (std::size_t i=0;i<count;++i) root.append((first+i)*block,digests[i]);
    }
    return root.finish(size);
}
} // namespace

bool MappedFile::pin_contents(std::stop_token stop) const {
    if (!valid() || !size_) return false;
    std::unique_lock lock(stamp_lock_,std::defer_lock);
    while (!lock.try_lock_for(std::chrono::milliseconds(8)))
        if (stop.stop_requested()) return false;
    if (read_guard_) return true;
    // ReOpenFile follows the original object even if its path was replaced.
    // A conflicting writer or an unsupported provider disables reuse.
    ReadPin pin(file_);
    LARGE_INTEGER length{};
    if (pin.handle==INVALID_HANDLE_VALUE || !GetFileSizeEx(pin.handle,&length) ||
        static_cast<std::uint64_t>(length.QuadPart)!=size_) return false;
    read_guard_=std::exchange(pin.handle,INVALID_HANDLE_VALUE);
    return true;
}

std::string MappedFile::content_stamp(std::stop_token stop, std::span<const Ranges::value_type> ranges) const {
    if (!pin_contents(stop)) return {};
    std::unique_lock lock(stamp_lock_,std::defer_lock);
    while (!lock.try_lock_for(std::chrono::milliseconds(8)))
        if (stop.stop_requested()) return {};
    if (ranges.empty() && !content_stamp_.empty()) return content_stamp_;
    ReadPin pin(read_guard_);
    if (pin.handle==INVALID_HANDLE_VALUE) return {};
    try {
        if (!ranges.empty()) {
            // Bind positions as well as contents. Never let a digest of only
            // these intervals stand in for the whole input in another query.
            Sha256Hasher hash;
            std::size_t last=0;
            for (const auto &[start,end]:ranges) {
                if (start<last || end<=start || end>size_ || stop.stop_requested()) return {};
                const auto part=content_tree(pin,start,end-start,stop);
                if (part.empty()) return {};
                const auto record=std::to_string(start)+":"+part+"\n";
                hash.update({reinterpret_cast<const std::uint8_t *>(record.data()),record.size()});
                last=end;
            }
            return "image-ranges-v1:"+hash.finish();
        }
        auto stamp=content_tree(pin,0,size_,stop);
        if (stamp.empty()) return {};
        content_stamp_=std::move(stamp);
        return content_stamp_;
    } catch (const std::bad_alloc &) { return {}; }
}

bool MappedFile::read_disk_windows(std::size_t &offset, std::size_t end, std::size_t lookahead,
                                   const WindowVisitor &visit,std::span<const Ranges::value_type> ranges,
                                   std::size_t origin) const {
    return valid() && end <= size_ &&
           search_detail::scan_large_disk_file<256u << 10, 4u << 20>(metadata_.path, size_, lookahead, 0, offset,
                                                                     visit, end, file_,ranges,origin);
}
#endif
std::optional<MappedFile::Ranges> MappedFile::allocated_ranges(std::size_t begin, std::size_t end) const {
    end = std::min(end, size_);
    if (begin >= end) return Ranges{};
#ifdef _WIN32
    if (early_ranges_) {
        Ranges clipped;
        for (const auto &[first, last] : *early_ranges_) {
            if (first >= end) break;
            if (last > begin) clipped.emplace_back(std::max(begin, first), std::min(end, last));
        }
        return clipped;
    }
    BY_HANDLE_FILE_INFORMATION info{};
    if (GetFileInformationByHandle(file_, &info) && (info.dwFileAttributes & FILE_ATTRIBUTE_SPARSE_FILE))
        return search_detail::sparse_ranges(file_, begin, end);
#elif defined(SEEK_DATA) && defined(SEEK_HOLE)
    struct stat st{};
    if (fstat(fd_, &st) || static_cast<std::uintmax_t>(st.st_blocks) * 512 >= size_)
        return {};
    search_detail::SearchExtents result(end - begin);
    for (auto cursor = static_cast<off_t>(begin); static_cast<std::uintmax_t>(cursor) < end;) {
        const auto lo = lseek(fd_, cursor, SEEK_DATA);
        if (lo < 0) {
            if (errno == ENXIO)
                break;
            return {};
        }
        if (static_cast<std::uintmax_t>(lo) >= end) break;
        const auto hi = lseek(fd_, lo, SEEK_HOLE);
        if (lo < cursor || hi <= lo || static_cast<std::uintmax_t>(hi) > size_)
            return {};
        result.append(static_cast<std::size_t>(lo), std::min(end, static_cast<std::size_t>(hi)));
        cursor = hi;
    }
    return std::move(result.ranges);
#endif
    return {};
}
bool MappedFile::read_at(std::size_t offset, std::span<std::uint8_t> out) const {
    if (!valid() || offset > size_ || out.size() > size_ - offset) return false;
    while (!out.empty()) {
        const auto count = std::min<std::size_t>(out.size(), 1u << 30);
#ifdef _WIN32
        OVERLAPPED at{};
        at.Offset = static_cast<DWORD>(offset);
        at.OffsetHigh = static_cast<DWORD>(std::uint64_t(offset) >> 32);
        DWORD received = 0;
        if (!ReadFile(file_, out.data(), static_cast<DWORD>(count), &received, &at) || !received) return false;
#else
        const auto received = ::pread(fd_, out.data(), count, static_cast<off_t>(offset));
        if (received < 0 && errno == EINTR) continue;
        if (received <= 0) return false;
#endif
        out = out.subspan(static_cast<std::size_t>(received));
        offset += static_cast<std::size_t>(received);
    }
    return true;
}
FileSnapshot MappedFile::snapshot() const {
    auto result=metadata_;
    if(!valid()||!result.exists){result.exists=false;return result;}
    result.sha256=sha256_bytes(bytes());
    return result;
}
MappedFile::MappedFile(MappedFile&& o) noexcept { *this=std::move(o); }
MappedFile& MappedFile::operator=(MappedFile&& o) noexcept {
    if(this==&o) return *this;
    reset(); data_=o.data_;size_=o.size_;error_=std::move(o.error_);o.data_=nullptr;o.size_=0;
    metadata_=std::move(o.metadata_);o.metadata_.exists=false;
#ifdef _WIN32
    file_=o.file_;mapping_=o.mapping_;o.file_=reinterpret_cast<void*>(-1);o.mapping_=nullptr;
    read_guard_=std::exchange(o.read_guard_,nullptr);
    content_stamp_=std::move(o.content_stamp_);
    early_ranges_ = std::move(o.early_ranges_);
#else
    fd_=o.fd_;o.fd_=-1;
#endif
    return *this;
}
void MappedFile::reset() noexcept {
#ifdef _WIN32
    if(data_)UnmapViewOfFile(data_);
    data_=nullptr;
    if(mapping_)CloseHandle(static_cast<HANDLE>(mapping_));
    mapping_=nullptr;
    if(read_guard_)CloseHandle(read_guard_);
    read_guard_=nullptr;
    content_stamp_.clear();
    early_ranges_.reset();
    if(file_!=reinterpret_cast<void*>(-1))CloseHandle(static_cast<HANDLE>(file_));
    file_=reinterpret_cast<void*>(-1);
#else
    if(data_&&size_) munmap(const_cast<std::uint8_t*>(data_),size_);
    data_=nullptr;
    if(fd_>=0) ::close(fd_);
    fd_=-1;
#endif
    size_=0;
    metadata_.exists=false;
}
}
