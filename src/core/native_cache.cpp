#include "native_cache.hpp"
#include "native_xref_request.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/path_utf8.hpp"
#include "dfa/pe.hpp"
#include "dfa/sha256.hpp"
#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <map>
#include <optional>
#include <thread>
#include <vector>

#ifdef _WIN32
#include <sstream>
#include <windows.h>
#include <winioctl.h>
#include <cstddef>
#else
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __linux__
#include <time.h>
#endif
#endif

namespace dfa::native {
#ifdef _WIN32
std::filesystem::path environment_path(const wchar_t *name) {
    DWORD size = GetEnvironmentVariableW(name, nullptr, 0);
    while (size) {
        std::wstring value(size, L'\0');
        const auto n = GetEnvironmentVariableW(name, value.data(), size);
        if (!n)
            return {};
        if (n < size) {
            value.resize(n);
            return std::filesystem::path(std::move(value));
        }
        size = n;
    }
    return {};
}
#endif
std::filesystem::path cache_root() {
    std::error_code ec;
    std::filesystem::path root;
#ifdef _WIN32
    if (const auto appdata = environment_path(L"LOCALAPPDATA"); !appdata.empty())
        root = appdata / "dfa" / "cache";
    if (const auto env = environment_path(L"DFA_CACHE"); !env.empty())
        root = env;
#else
    if (const auto *env = std::getenv("DFA_CACHE"); env && *env)
        root = env;
#endif
    if (root.empty())
        root = std::filesystem::temp_directory_path(ec);
    if (ec)
        return {};
    return root;
}
#ifdef _WIN32
namespace {
// PE xrefs use file-backed RVAs only. Omit raw alignment gaps and
// trailing overlays when the layout guarantees that no out-of-section
// metadata is needed. Other formats and incomplete layouts hash all bytes.
MappedFile::Ranges image_ranges(const PeInfo *pe,std::size_t length) {
    if (!pe || !pe->self_contained || !pe->headers_size || pe->headers_size>length) return {};
    MappedFile::Ranges spans{{0,pe->headers_size}};
    for (const auto &s:pe->sections) {
        if (!s.raw_size) continue;
        if (s.raw_offset>length || s.raw_size>length-s.raw_offset) return {};
        spans.emplace_back(s.raw_offset,s.raw_offset+s.raw_size);
    }
    std::sort(spans.begin(),spans.end());
    std::size_t n=1;
    for (std::size_t i=1;i<spans.size();++i) {
        auto &end=spans[n-1].second;
        // Read across small alignment gaps to avoid reinitializing a tree.
        if (spans[i].first<=end || spans[i].first-end<=(512u<<10))
            end=std::max(end,spans[i].second);
        else spans[n++]=spans[i];
    }
    if (n==1 && spans[0].second==length) return {};
    spans.resize(n);
    return spans;
}
} // namespace
#endif
std::filesystem::path cache_path(const std::filesystem::path &path, std::size_t size, std::string_view purpose,
                                 CacheStamp mode, const MappedFile *source,
                                 [[maybe_unused]] const PeInfo *layout) {
    std::error_code ec;
    auto root=cache_root();
    if (root.empty()) return {};
    root /= "dfa-xrefs-v1";
    const auto full = std::filesystem::absolute(path, ec);
    if (ec)
        return {};
    std::string stamp;
#ifdef _WIN32
#ifdef __MINGW32__
    // MinGW's last_write_time can discard subsecond NTFS writes. The
    // existing Win32 timestamp path preserves them without reading the file.
    if (mode == CacheStamp::Basic) mode = CacheStamp::Precise;
#endif
    // Some standard libraries round last_write_time to whole seconds.
    // New cache namespaces keep the full filesystem timestamp.
    if (mode==CacheStamp::FileIdentity || mode==CacheStamp::ImageContents) {
        const auto handle=source ? source->native_handle() : CreateFileW(path.c_str(),FILE_READ_ATTRIBUTES,FILE_SHARE_READ|FILE_SHARE_WRITE|FILE_SHARE_DELETE,
                                      nullptr,OPEN_EXISTING,0,nullptr);
        if (handle==INVALID_HANDLE_VALUE) return {};
        FILE_BASIC_INFO times{};
        BY_HANDLE_FILE_INFORMATION info{};
        struct {
            USN_RECORD record;
            wchar_t filename[260];
        } journal{};
        DWORD received=0;
        // CopyFile2 can preserve all timestamps and the destination file ID.
        // The filesystem assigns this sequence number on journaled writes.
        const bool versioned=DeviceIoControl(handle,FSCTL_READ_FILE_USN_DATA,nullptr,0,&journal,sizeof(journal),
                                              &received,nullptr) &&
                             received>=offsetof(USN_RECORD,FileName) && journal.record.MajorVersion==2 &&
                             journal.record.Usn>0;
        const bool ok=versioned && GetFileInformationByHandleEx(handle,FileBasicInfo,&times,sizeof(times)) &&
                      GetFileInformationByHandle(handle,&info);
        if (!source) CloseHandle(handle);
        if (ok && times.ChangeTime.QuadPart) {
            const auto id=(std::uint64_t(info.nFileIndexHigh)<<32)|info.nFileIndexLow;
            stamp=std::to_string(times.LastWriteTime.QuadPart)+":"+std::to_string(times.ChangeTime.QuadPart)+":"+
                  std::to_string(info.dwVolumeSerialNumber)+":"+std::to_string(id)+":"+std::to_string(journal.record.Usn);
        }
        // A memory-mapped writer can close with new bytes visible before
        // NTFS advances its USN or timestamps. Check all contributing bytes
        // even with a USN. A search mask defers its check until load/save.
        if (mode==CacheStamp::ImageContents) {
            if (!source || source->size()!=size) return {};
            const auto ranges=image_ranges(layout,size);
            const auto content=source->content_stamp(xref::Request::token(),ranges);
            xref::Request::check();
            if (content.empty()) return {};
            if (!stamp.empty()) stamp+=':';
            stamp+=content;
        }
        if (stamp.empty()) return {};
    } else if (mode==CacheStamp::Precise) {
        WIN32_FILE_ATTRIBUTE_DATA info{};
        if (!GetFileAttributesExW(path.c_str(),GetFileExInfoStandard,&info)) return {};
        const auto &ft=info.ftLastWriteTime;
        stamp=std::to_string((std::uint64_t(ft.dwHighDateTime)<<32) | ft.dwLowDateTime);
    }
#else
    if (mode==CacheStamp::FileIdentity || mode==CacheStamp::ImageContents) {
        struct stat info{};
        const auto stat_input=[&](struct stat &s) {
            return (source ? ::fstat(source->native_handle(),&s) : ::stat(path.c_str(),&s))==0;
        };
        if (!stat_input(info)) return {};
#ifdef __APPLE__
        const auto changed=info.st_ctimespec, modified=info.st_mtimespec;
#else
        const auto changed=info.st_ctim, modified=info.st_mtim;
#endif
        stamp=std::to_string(modified.tv_sec)+":"+std::to_string(modified.tv_nsec)+":"+std::to_string(changed.tv_sec)+":"+std::to_string(changed.tv_nsec)+":"+
               std::to_string(info.st_dev)+":"+std::to_string(info.st_ino);
        if (source && source->size()<=(64u<<10)) {
            // Rewrites of a small binary can finish within one filesystem
            // clock tick and keep every field above, including its inode.
            stamp+=":"+sha256_bytes(source->bytes());
        }
#ifdef __linux__
        else {
            // For a large mapping, avoid a content scan. If it was just
            // written, start using its identity only after the inode clock
            // can distinguish a subsequent write. An older file never waits.
            timespec now{},tick{};
            if (clock_gettime(CLOCK_REALTIME_COARSE,&now) || clock_getres(CLOCK_REALTIME_COARSE,&tick)) return {};
            if (changed.tv_sec==now.tv_sec && (!changed.tv_nsec || changed.tv_nsec>=now.tv_nsec)) {
                if (!changed.tv_nsec || tick.tv_sec || tick.tv_nsec<=0 || tick.tv_nsec>20000000) return {};
                if (nanosleep(&tick,nullptr) || clock_gettime(CLOCK_REALTIME_COARSE,&now) ||
                    (changed.tv_sec==now.tv_sec && changed.tv_nsec>=now.tv_nsec)) return {};
                struct stat verify{};
                if (!stat_input(verify) || verify.st_dev!=info.st_dev || verify.st_ino!=info.st_ino ||
                    verify.st_size!=info.st_size || verify.st_ctim.tv_sec!=changed.tv_sec ||
                    verify.st_ctim.tv_nsec!=changed.tv_nsec || verify.st_mtim.tv_sec!=modified.tv_sec ||
                    verify.st_mtim.tv_nsec!=modified.tv_nsec) return {};
            }
            stamp+=":inode-v2";
        }
#endif
    }
#endif
    if (stamp.empty()) {
        const auto time=std::filesystem::last_write_time(path,ec);
        if (ec) return {};
        stamp=std::to_string(time.time_since_epoch().count());
    }
    const auto key = path_utf8(full.lexically_normal()) + "\n" + std::to_string(size) + "\n" +
                     stamp + "\n" + std::string(purpose);
    return root / (sha256_bytes({reinterpret_cast<const std::uint8_t *>(key.data()), key.size()}) + ".qix");
}

#ifdef _WIN32
namespace {
// Read entire batches of names, sizes and times from the directory handle.
// Some filesystem providers only support the older search interface.
template<class Visit, class Restart>
bool visit_cache_files(const std::filesystem::path &root, std::wstring_view own, Visit visit, Restart restart) {
    auto accept = [&](DWORD attributes, std::wstring_view name, std::uint64_t bytes, std::uint64_t written) {
        return (attributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT)) || name.size() != 68 ||
               !name.ends_with(L".qix") || name == own || visit(name, bytes, written);
    };
    HANDLE directory = CreateFileW(root.c_str(), FILE_LIST_DIRECTORY, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                                   nullptr, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, nullptr);
    if (directory != INVALID_HANDLE_VALUE) {
        struct CloseDirectory { HANDLE handle; ~CloseDirectory() { CloseHandle(handle); } } close{directory};
        alignas(FILE_FULL_DIR_INFO) std::array<std::uint8_t, 64u << 10> buffer;
        auto info = FileFullDirectoryRestartInfo;
        while (GetFileInformationByHandleEx(directory, info, buffer.data(), static_cast<DWORD>(buffer.size()))) {
            info = FileFullDirectoryInfo;
            const auto *item = reinterpret_cast<const FILE_FULL_DIR_INFO *>(buffer.data());
            for (;;) {
                const std::wstring_view name(item->FileName, item->FileNameLength / sizeof(wchar_t));
                if (!accept(item->FileAttributes, name, item->EndOfFile.QuadPart, item->LastWriteTime.QuadPart))
                    return false;
                if (!item->NextEntryOffset) break;
                const auto *next = reinterpret_cast<const std::uint8_t *>(item) + item->NextEntryOffset;
                item = reinterpret_cast<const FILE_FULL_DIR_INFO *>(next);
            }
        }
        if (GetLastError() == ERROR_NO_MORE_FILES) return true;
        if (info == FileFullDirectoryInfo) restart(); // Discard the partial listing before trying another interface.
    }
    WIN32_FIND_DATAW entry{};
    const auto pattern = root / L"*.qix";
    auto handle = FindFirstFileExW(pattern.c_str(), FindExInfoBasic, &entry,
                                   FindExSearchNameMatch, nullptr, FIND_FIRST_EX_LARGE_FETCH);
    if (handle == INVALID_HANDLE_VALUE && (GetLastError() == ERROR_INVALID_PARAMETER || GetLastError() == ERROR_NOT_SUPPORTED))
        handle = FindFirstFileW(pattern.c_str(), &entry);
    if (handle == INVALID_HANDLE_VALUE) return GetLastError() == ERROR_FILE_NOT_FOUND;
    struct CloseSearch { HANDLE handle; ~CloseSearch() { FindClose(handle); } } close{handle};
    do {
        const auto bytes = (std::uint64_t(entry.nFileSizeHigh) << 32) | entry.nFileSizeLow;
        const auto &ft = entry.ftLastWriteTime;
        if (!accept(entry.dwFileAttributes, entry.cFileName, bytes, (std::uint64_t(ft.dwHighDateTime) << 32) | ft.dwLowDateTime))
            return false;
    } while (FindNextFileW(handle, &entry));
    return GetLastError() == ERROR_NO_MORE_FILES;
}

unsigned region_hint(std::wstring_view name) {
    // Directory entries have 64 hex digits. A collision just tries a file.
    unsigned result=0;
    for (auto ch:name.substr(0,4)) {
        const auto c=ch|32;
        result=(result<<4)|unsigned(ch>=L'0' && ch<=L'9' ? ch-L'0' :
                                   c>=L'a' && c<=L'f' ? c-L'a'+10 : 0);
    }
    return result;
}
} // namespace

CacheRegionHints::CacheRegionHints(const std::filesystem::path &root) {
    if (!visit_cache_files(root,{},[&](std::wstring_view name,std::uint64_t,std::uint64_t) {
            candidates_.set(region_hint(name));
            return !xref::Request::stopped();
        },[&]{ candidates_.reset(); })) candidates_.set();
}

bool CacheRegionHints::probe(const std::filesystem::path &path) {
    const auto slot=region_hint(path.filename().native());
    if (candidates_.test(slot)) return true;
    // A publisher can install this file after we take the snapshot.
    // Subsequent visits must see it, even within the same session.
    candidates_.set(slot);
    return false;
}
#endif

namespace {
// Publisher contention is normally just a directory scan and a rename.
// Give competing writers a bounded chance to finish. Waiting for a builder
// of this same input can take much longer and must still be cancellable.
class LockRetry {
    using Clock=std::chrono::steady_clock;
    Clock::time_point deadline_;
    unsigned attempts_=0;
public:
    explicit LockRetry(bool publishing)
        : deadline_(publishing ? Clock::now()+std::chrono::milliseconds(500) : Clock::time_point::max()) {}
    void competing_publisher() { deadline_=Clock::now()+std::chrono::seconds(8); }
    bool pause() {
        if (xref::Request::stopped() || Clock::now()>=deadline_) return false;
        if (attempts_<4) std::this_thread::yield();
        else std::this_thread::sleep_for(std::chrono::milliseconds(1u<<std::min(attempts_-4,3u)));
        if (attempts_<7) ++attempts_;
        return !xref::Request::stopped();
    }
};
} // namespace

XrefBuildLock::XrefBuildLock(const std::filesystem::path &index) {
    std::error_code ec;
    const auto root=index.parent_path();
    std::filesystem::create_directories(root,ec);
    if (ec) return;
#ifdef _WIN32
    // One sparse range of one byte per index, without extending the lock file.
    const auto key=index.stem().string();
    if (key.size()!=64 || std::from_chars(key.data(),key.data()+15,offset_,16).ec!=std::errc{}) return;
    const auto file=CreateFileW((root/"builders.lock").c_str(),GENERIC_READ|GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,
                                nullptr,OPEN_ALWAYS,FILE_ATTRIBUTE_NORMAL,nullptr);
    if (file==INVALID_HANDLE_VALUE) return;
    OVERLAPPED range{};
    range.Offset=static_cast<DWORD>(offset_);
    range.OffsetHigh=static_cast<DWORD>(offset_>>32);
    LockRetry retry(false);
    do {
        if (LockFileEx(file,LOCKFILE_EXCLUSIVE_LOCK|LOCKFILE_FAIL_IMMEDIATELY,0,1,0,&range)) {
            handle_=file;
            return;
        }
    } while (GetLastError()==ERROR_LOCK_VIOLATION && retry.pause());
    CloseHandle(file);
#else
    path_=index;
    path_.replace_extension(".build");
    LockRetry retry(false);
    do {
        const int fd=open(path_.c_str(),O_RDWR|O_CREAT|O_CLOEXEC|O_NOFOLLOW,0600);
        if (fd<0) return;
        while (flock(fd,LOCK_EX|LOCK_NB)<0)
            if ((errno!=EINTR && errno!=EWOULDBLOCK) || !retry.pause()) {
                close(fd);
                return;
            }
        // The previous owner unlinks its file before releasing the lock.
        // Waiters that opened that old inode must compete on the new one.
        struct stat held{},named{};
        if (fstat(fd,&held)!=0) { close(fd); return; }
        const auto found=lstat(path_.c_str(),&named)==0;
        if (found && held.st_dev==named.st_dev && held.st_ino==named.st_ino) {
            fd_=fd;
            return;
        }
        const auto missing=!found && errno==ENOENT;
        close(fd);
        if (!missing && (!found || !S_ISREG(named.st_mode))) return;
    } while (retry.pause());
#endif
}
XrefBuildLock::~XrefBuildLock() {
#ifdef _WIN32
    if (!handle_) return;
    OVERLAPPED range{};
    range.Offset=static_cast<DWORD>(offset_);
    range.OffsetHigh=static_cast<DWORD>(offset_>>32);
    UnlockFileEx(handle_,0,1,0,&range);
    CloseHandle(handle_);
#else
    if (fd_<0) return;
    // A reader that opened the old inode before unlink can still acquire it.
    // Only its current owner may remove the name for the next generation.
    struct stat held{},named{};
    if (fstat(fd_,&held)==0 && lstat(path_.c_str(),&named)==0 &&
        held.st_dev==named.st_dev && held.st_ino==named.st_ino) unlink(path_.c_str());
    close(fd_);
#endif
}

// The kernel releases ownership on process exit. Keep the lock file in place
// so concurrent openers always arbitrate on the same file.
CacheLock::CacheLock(const std::filesystem::path &root) {
    if (xref::Request::stopped()) return;
    std::error_code ec;
    std::filesystem::create_directories(root,ec);
    if (ec) return;
    const auto path=root/"writer.lock";
    LockRetry retry(true);
#ifdef _WIN32
    auto file=CreateFileW(path.c_str(),GENERIC_READ|GENERIC_WRITE,FILE_SHARE_READ|FILE_SHARE_WRITE,
                          nullptr,OPEN_ALWAYS,FILE_ATTRIBUTE_NORMAL,nullptr);
    if (file==INVALID_HANDLE_VALUE) return;
    // Byte zero remains the inter-version exclusion lock. Including byte
    // one in the same atomic acquisition lets a contender recognize live
    // publishers that may be draining a batch on a slow volume. Give them
    // a longer, cancellable wait without hanging on a foreign one-byte lock.
    constexpr DWORD flags=LOCKFILE_EXCLUSIVE_LOCK|LOCKFILE_FAIL_IMMEDIATELY;
    OVERLAPPED range{};
    bool competing=false;
    do {
        held=LockFileEx(file,flags,0,2,0,&range)!=0;
        if (held || GetLastError()!=ERROR_LOCK_VIOLATION) break;
        if (!competing) {
            OVERLAPPED signal{};
            signal.Offset=1;
            if (LockFileEx(file,flags,0,1,0,&signal)) UnlockFileEx(file,0,1,0,&signal);
            else if (GetLastError()==ERROR_LOCK_VIOLATION) {
                competing=true;
                retry.competing_publisher();
            }
        }
    } while (retry.pause());
    if (held) handle_=file;
    else CloseHandle(file);
#else
    fd_=open(path.c_str(),O_RDWR|O_CREAT|O_CLOEXEC,0600);
    if (fd_>=0) {
        do {
            held=flock(fd_,LOCK_EX|LOCK_NB)==0;
        } while (!held && (errno==EWOULDBLOCK || errno==EINTR) && retry.pause());
    }
    if (!held && fd_>=0) { close(fd_); fd_=-1; }
#endif
}
CacheLock::~CacheLock() {
#ifdef _WIN32
    if (handle_) {
        OVERLAPPED range{};
        UnlockFileEx(handle_,0,2,0,&range);
        CloseHandle(handle_);
    }
#else
    if (fd_>=0) close(fd_);
#endif
}

namespace {
// Treat all additions as new files and similarly named foreign files as used
// space. A fitting upper bound is sufficient while the writer owns the lock.
bool has_room(const std::filesystem::path &root, const std::filesystem::path &own, std::size_t additions,
              std::uintmax_t bytes) {
    if (bytes > xref_file_limit || additions > xref_cache_file_count) return false;
    auto files = additions;
    auto room = xref_file_limit - bytes;
    auto count = [&](std::uintmax_t size) {
        if (++files > xref_cache_file_count || size > room) return false;
        room -= size;
        return true;
    };
#ifdef _WIN32
    return visit_cache_files(root, own.filename().native(),
        [&](std::wstring_view, std::uint64_t size, std::uint64_t) { return count(size); },
        [&] { files = additions; room = xref_file_limit - bytes; });
#else
    std::error_code ec;
    for (std::filesystem::directory_iterator it(root, ec), end; it != end && !ec; it.increment(ec)) {
        if (it->path() == own || it->path().extension() != ".qix") continue;
        if (!std::filesystem::is_regular_file(it->symlink_status(ec))) {
            if (ec) return false;
            continue;
        }
        const auto size = it->file_size(ec);
        if (ec || !count(size)) return false;
    }
    return !ec;
#endif
}

// exFAT walks a directory on each miss. Creating a temporary file next
// to thousands of cache entries and then looking it up again for rename
// can cost more than the write itself. For a batch use a fresh, empty
// child on the same volume. Never reuse or remove an existing directory.
struct BatchFolder {
    std::filesystem::path path;
    BatchFolder([[maybe_unused]] const std::filesystem::path &root,[[maybe_unused]] std::size_t count) {
#ifdef _WIN32
        if (count<8) return;
        path=root/(L".publish-"+std::to_wstring(GetCurrentProcessId()));
        if (!CreateDirectoryW(path.c_str(),nullptr)) path.clear();
#endif
    }
    ~BatchFolder() {
#ifdef _WIN32
        if (!path.empty()) RemoveDirectoryW(path.c_str());
#endif
    }
    BatchFolder(const BatchFolder &)=delete;
    BatchFolder &operator=(const BatchFolder &)=delete;
};

#ifdef _WIN32
// For a new regional file the exclusive handle acts as the publication
// barrier. Until a complete, charged record is ready, closing the handle
// deletes it. Existing destinations still require an atomic replacement.
template<class Admit>
std::optional<bool> write_fresh_region(const std::filesystem::path &path,std::size_t limit,
                                       const std::function<bool(std::ostream &)> &write,Admit &admit) {
    const HANDLE handle=CreateFileW(path.c_str(),GENERIC_WRITE|DELETE,0,nullptr,CREATE_NEW,FILE_ATTRIBUTE_NORMAL,nullptr);
    if (handle==INVALID_HANDLE_VALUE) return {};
    FILE_DISPOSITION_INFO remove{TRUE};
    if (!SetFileInformationByHandle(handle,FileDispositionInfo,&remove,sizeof(remove))) {
        CloseHandle(handle);
        DeleteFileW(path.c_str());
        return {};
    }
    struct CloseFile { HANDLE h; ~CloseFile() { CloseHandle(h); } } guard{handle};
    std::ostringstream stream(std::ios::binary);
    if (!write(stream) || !stream || xref::Request::stopped()) return false;
    const auto data=stream.view();
    if (data.empty() || data.size()>limit || !admit(data.size())) return false;
    DWORD written=0;
    if (!WriteFile(handle,data.data(),static_cast<DWORD>(data.size()),&written,nullptr) ||
        written!=data.size() || xref::Request::stopped()) return false;
    remove.DeleteFile=FALSE;
    return SetFileInformationByHandle(handle,FileDispositionInfo,&remove,sizeof(remove))!=0;
}
#endif

template<class Admit>
bool write_locked(const std::filesystem::path &path, std::size_t limit,
                  const std::function<bool(std::ostream &)> &write, Admit admit,
                  const std::filesystem::path &stage={}) {
    if (xref::Request::stopped()) return false;
#ifdef _WIN32
    // Only batch publishers use the auxiliary directory. Cap the extra
    // write buffer, and keep the stream path for large indexes.
    if (!stage.empty() && limit<=(256u<<10))
        if (auto saved=write_fresh_region(path,limit,write,admit)) return *saved;
#endif
    auto temporary = stage.empty() ? path : stage/path.filename();
    temporary += ".tmp";
    struct Pending {
        const std::filesystem::path &path;
        bool cleanup = false;
        ~Pending() {
            if (cleanup) {
                std::error_code ec;
                std::filesystem::remove(path, ec);
            }
        }
    } pending{temporary};
    std::ofstream file(temporary, std::ios::binary | std::ios::trunc);
    if (!file) return false;
    pending.cleanup = true;
    const bool ok = write(file);
    const auto size = file.tellp();
    file.close();
    if (ok && file && !xref::Request::stopped() && size >= 0 &&
        static_cast<std::uintmax_t>(size) <= std::min(limit, xref_file_limit) &&
        admit(static_cast<std::uintmax_t>(size))) {
#ifdef _WIN32
        pending.cleanup = !MoveFileExW(temporary.c_str(), path.c_str(), MOVEFILE_REPLACE_EXISTING);
#else
        std::error_code ec;
        std::filesystem::rename(temporary, path, ec);
        pending.cleanup = bool(ec);
#endif
        return !pending.cleanup;
    }
    return false;
}

struct CachedFile {
    std::uintmax_t bytes;
#ifdef _WIN32
    std::array<wchar_t, 68> name;
    std::uint64_t written;
    std::wstring_view filename() const { return {name.data(), name.size()}; }
#else
    std::string name;
    std::filesystem::file_time_type written;
    std::string_view filename() const { return name; }
#endif
};

bool inventory(const std::filesystem::path &root, const std::filesystem::path &own,
               std::vector<CachedFile> &files, std::uintmax_t &used) {
#ifdef _WIN32
    return visit_cache_files(root, own.filename().native(),
        [&](std::wstring_view name, std::uint64_t size, std::uint64_t written) {
            for (auto ch : name.substr(0, 64))
                if (!(ch >= L'0' && ch <= L'9') && !(ch >= L'a' && ch <= L'f')) return true;
            if (size > UINTMAX_MAX - used) return false;
            used += size;
            auto &entry = files.emplace_back();
            entry.bytes = size;
            std::copy(name.begin(), name.end(), entry.name.begin());
            entry.written = written;
            return true;
        }, [&] { files.clear(); used = 0; });
#else
    std::error_code ec;
    for (std::filesystem::directory_iterator it(root, ec), end; it != end && !ec; it.increment(ec)) {
        if (it->path() == own || it->path().extension() != ".qix")
            continue;
        const auto key = path_utf8(it->path().stem());
        if (key.size() != 64 || key.find_first_not_of("0123456789abcdef") != key.npos)
            continue;
        const auto status = it->symlink_status(ec);
        if (ec) return false;
        if (!std::filesystem::is_regular_file(status)) continue;
        const auto bytes = it->file_size(ec);
        if (ec || bytes > UINTMAX_MAX - used)
            return false;
        const auto written = it->last_write_time(ec);
        if (ec)
            return false;
        files.push_back({bytes, it->path().filename().native(), written});
        used += bytes;
    }
    return !ec;
#endif
}

bool older(const CachedFile &a, const CachedFile &b) { return a.written < b.written; }

// The directory lock covers this whole batch. Credit each replaced file only
// after a successful rename, and charge every actual eviction immediately.
bool write_with_evictions(std::span<CacheWrite> files, const std::filesystem::path &root,
                          const std::filesystem::path &keep,const std::filesystem::path &stage) {
    std::map<std::filesystem::path::string_type, std::optional<std::uintmax_t>, std::less<>> destinations;
    for (const auto &file : files)
        if (file.write) destinations.try_emplace(file.path.filename().native());
    std::vector<CachedFile> candidates;
    std::uintmax_t used = 0;
    if (!inventory(root, {}, candidates, used)) return false;
    auto count = candidates.size();
    const auto protected_name = keep.filename().native();
    std::erase_if(candidates, [&](const CachedFile &old) {
        const auto it = destinations.find(old.filename());
        if (it != destinations.end()) {
            it->second = old.bytes;
            return true;
        }
        return old.filename() == protected_name;
    });
    std::size_t next = 0;
    bool sorted = false;
    for (auto &file : files) {
        if (!file.write) continue;
        auto &old = destinations.at(file.path.filename().native());
        std::uintmax_t written = 0;
        bool exhausted = false;
        file.saved = write_locked(file.path, file.limit, file.write, [&](std::uintmax_t size) {
            while (used - old.value_or(0) > xref_file_limit - size || count - old.has_value() >= xref_cache_file_count) {
                if (xref::Request::stopped()) return false;
                if (next == candidates.size()) {
                    exhausted = true;
                    return false;
                }
                if (!sorted) {
                    std::sort(candidates.begin(), candidates.end(), older);
                    sorted = true;
                }
                const auto &victim = candidates[next++];
                std::error_code ec;
                if (std::filesystem::remove(root / victim.filename(), ec)) {
                    used -= victim.bytes;
                    --count;
                }
            }
            written = size;
            return true;
        },stage);
        if (exhausted) return false; // Individual retries may also evict earlier batch destinations.
        if (file.saved) {
            used = used - old.value_or(0) + written;
            if (!old) ++count;
            old = written;
        }
    }
    return true;
}
} // namespace

bool save_cache_stream(const std::filesystem::path &path, std::size_t file_limit,
                       const std::function<bool(std::ostream &)> &write, const std::filesystem::path &keep) {
    constexpr auto total = xref_file_limit;
    if (path.empty()) return false;
    const auto root = path.parent_path();
    CacheLock lock(root);
    if (!lock.held) return false;
    std::error_code ec;
    std::vector<CachedFile> existing;
    std::uintmax_t used = 0;
#ifdef _WIN32
    if (has_room(root, path, 1, file_limit))
        return write_locked(path, file_limit, write, [](std::uintmax_t) { return true; });
#endif
    if (!inventory(root, path, existing, used)) return false;
    return write_locked(path, file_limit, write, [&](std::uintmax_t bytes) {
        if (bytes > UINTMAX_MAX - used) return false;
        used += bytes;
        if (used <= total && existing.size() < xref_cache_file_count) return true;
        auto files = existing.size();
        auto evict = [&](const CachedFile &old) {
            const auto candidate = root / old.filename();
            if (candidate != keep && std::filesystem::remove(candidate, ec)) {
                used -= old.bytes;
                --files;
            }
            ec.clear(); // A mapped or externally locked file may still be in use.
        };
        // A full cache commonly needs to replace just its oldest entry.
        const auto oldest = std::min_element(existing.begin(), existing.end(), older);
        if (oldest != existing.end()) {
            evict(*oldest);
            std::iter_swap(oldest, existing.end() - 1);
            existing.pop_back();
        }
        if (used > total || files >= xref_cache_file_count) {
            std::sort(existing.begin(), existing.end(), older);
            for (const auto &old : existing) {
                if (xref::Request::stopped()) return false;
                evict(old);
                if (used <= total && files < xref_cache_file_count) break;
            }
        }
        return used <= total && files < xref_cache_file_count;
    });
}

void save_cache_batch(std::span<CacheWrite> files, const std::filesystem::path &keep) {
    if (files.empty()) return;
    const auto root = keep.parent_path();
    std::uintmax_t bytes = 0;
    std::size_t additions = 0;
    for (const auto &file : files) {
        if (!file.write) continue;
        if (file.path.empty() || file.path.parent_path() != root || file.limit > xref_file_limit) return;
        bytes = std::min<std::uintmax_t>(xref_file_limit + 1, bytes + file.limit);
        ++additions;
    }
    if (additions > 1 && bytes <= xref_file_limit) {
        CacheLock lock(root);
        if (!lock.held) return;
        const BatchFolder stage(root,additions);
        if (has_room(root, {}, additions, bytes)) {
            for (auto &file : files)
                if (file.write) file.saved = write_locked(file.path, file.limit, file.write, [](std::uintmax_t) { return true; },stage.path);
            return;
        }
        if (write_with_evictions(files, root, keep,stage.path)) return;
    }
    // Replacements and evictions need exact accounting of the current files.
    for (auto &file : files)
        if (file.write && !file.saved) file.saved = save_cache_stream(file.path, file.limit, file.write, keep);
}
void save_cache(const std::filesystem::path &path, std::span<const std::uint8_t> data, std::size_t file_limit) {
    if (data.size() <= file_limit)
        save_cache_stream(path, file_limit, [&](std::ostream &file) {
            file.write(reinterpret_cast<const char *>(data.data()), static_cast<std::streamsize>(data.size()));
            return bool(file);
        });
}
} // namespace dfa::native
