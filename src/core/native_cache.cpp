#include "native_cache.hpp"
#include "dfa/path_utf8.hpp"
#include "dfa/sha256.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <vector>

#ifdef _WIN32
#include <windows.h>
#include <winioctl.h>
#include <cstddef>
#else
#include <sys/stat.h>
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
std::filesystem::path cache_path(const std::filesystem::path &path, std::size_t size, std::string_view purpose, CacheStamp mode) {
    std::error_code ec;
    auto root=cache_root();
    if (root.empty()) return {};
    root /= "dfa-xrefs-v1";
    const auto full = std::filesystem::absolute(path, ec);
    if (ec)
        return {};
    std::string stamp;
#ifdef _WIN32
    // Some standard libraries round last_write_time to whole seconds.
    // New cache namespaces keep the full filesystem timestamp.
    if (mode==CacheStamp::FileIdentity) {
        const auto handle=CreateFileW(path.c_str(),FILE_READ_ATTRIBUTES,FILE_SHARE_READ|FILE_SHARE_WRITE|FILE_SHARE_DELETE,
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
        CloseHandle(handle);
        if (!ok || !times.ChangeTime.QuadPart) return {};
        const auto id=(std::uint64_t(info.nFileIndexHigh)<<32)|info.nFileIndexLow;
        stamp=std::to_string(times.LastWriteTime.QuadPart)+":"+std::to_string(times.ChangeTime.QuadPart)+":"+
              std::to_string(info.dwVolumeSerialNumber)+":"+std::to_string(id)+":"+std::to_string(journal.record.Usn);
    } else if (mode==CacheStamp::Precise) {
        WIN32_FILE_ATTRIBUTE_DATA info{};
        if (!GetFileAttributesExW(path.c_str(),GetFileExInfoStandard,&info)) return {};
        const auto &ft=info.ftLastWriteTime;
        stamp=std::to_string((std::uint64_t(ft.dwHighDateTime)<<32) | ft.dwLowDateTime);
    }
#else
    if (mode==CacheStamp::FileIdentity) {
        struct stat info{};
        if (::stat(path.c_str(),&info)!=0) return {};
#ifdef __APPLE__
        const auto changed=info.st_ctimespec, modified=info.st_mtimespec;
#else
        const auto changed=info.st_ctim, modified=info.st_mtim;
#endif
        stamp=std::to_string(modified.tv_sec)+":"+std::to_string(modified.tv_nsec)+":"+std::to_string(changed.tv_sec)+":"+std::to_string(changed.tv_nsec)+":"+
               std::to_string(info.st_dev)+":"+std::to_string(info.st_ino);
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
} // namespace
#endif

bool save_cache_stream(const std::filesystem::path &path, std::size_t file_limit,
                       const std::function<bool(std::ostream &)> &write, const std::filesystem::path &keep) {
    constexpr std::uintmax_t total = 256u << 20;
    if (path.empty())
        return false;
    std::error_code ec;
    const auto root = path.parent_path();
    std::filesystem::create_directories(root, ec);
    if (ec)
        return false;
    // A short directory lock serializes admission. Readers never acquire it.
    const auto lock = root / "writing";
    if (!std::filesystem::create_directory(lock, ec))
        return false;
    struct Unlock {
        std::filesystem::path path;
        ~Unlock() {
            std::error_code ignored;
            std::filesystem::remove(path, ignored);
        }
    } unlock{lock};
    struct CachedFile {
        std::uintmax_t bytes;
#ifdef _WIN32
        std::array<wchar_t, 68> name;
        std::uint64_t written;
#else
        std::filesystem::path path;
        std::filesystem::file_time_type written;
#endif
    };
    std::vector<CachedFile> existing;
    std::uintmax_t used = 0;
#ifdef _WIN32
    const auto own_name = path.filename().native();
    // A conservative upper bound needs no allocations or digest-name checks.
    // If it is tight, collect only the exact entries eligible for eviction.
    const auto available = total - std::min<std::uintmax_t>(file_limit, total);
    auto room = available;
    unsigned files = 0;
    const bool fits = file_limit <= total && visit_cache_files(root, own_name,
        [&](std::wstring_view, std::uint64_t size, std::uint64_t) {
            if (++files >= 4096 || size > room) return false;
            room -= size;
            return true;
        }, [&] { files = 0; room = available; });
    if (!fits) {
        const auto complete = visit_cache_files(root, own_name,
            [&](std::wstring_view name, std::uint64_t size, std::uint64_t written) {
                for (auto ch : name.substr(0, 64))
                    if (!(ch >= L'0' && ch <= L'9') && !(ch >= L'a' && ch <= L'f')) return true;
                if (size > UINTMAX_MAX - used) return false;
                used += size;
                auto &entry = existing.emplace_back();
                entry.bytes = size;
                std::copy(name.begin(), name.end(), entry.name.begin());
                entry.written = written;
                return true;
            }, [&] { existing.clear(); used = 0; });
        if (!complete) return false;
    }
#else
    for (std::filesystem::directory_iterator it(root, ec), end; it != end && !ec; it.increment(ec)) {
        if (it->path() == path || it->path().extension() != ".qix")
            continue;
        const auto key = path_utf8(it->path().stem());
        if (key.size() != 64 || key.find_first_not_of("0123456789abcdef") != key.npos)
            continue;
        if (!std::filesystem::is_regular_file(it->symlink_status(ec)) || ec)
            continue;
        const auto bytes = it->file_size(ec);
        if (ec || bytes > UINTMAX_MAX - used)
            return false;
        const auto written = it->last_write_time(ec);
        if (ec)
            return false;
        existing.push_back({bytes, it->path(), written});
        used += bytes;
    }
    if (ec)
        return false;
#endif
    auto temporary = path;
    temporary += ".tmp";
    {
        std::ofstream file(temporary, std::ios::binary | std::ios::trunc);
        if (!file)
            return false;
        const bool ok = write(file);
        const auto size = file.tellp();
        file.close();
        if (!ok || !file || size < 0 || static_cast<std::uintmax_t>(size) > file_limit ||
            static_cast<std::uintmax_t>(size) > total) {
            std::filesystem::remove(temporary, ec);
            return false;
        }
        if (static_cast<std::uintmax_t>(size) > UINTMAX_MAX-used) {
            std::filesystem::remove(temporary,ec);
            return false;
        }
        used += static_cast<std::uintmax_t>(size);
    }
    if (used > total || existing.size() >= 4096) {
        auto files = existing.size();
        auto evict = [&](const CachedFile &old) {
#ifdef _WIN32
            const auto candidate = root / std::wstring_view(old.name.data(), old.name.size());
#else
            const auto &candidate = old.path;
#endif
            if (candidate != keep && std::filesystem::remove(candidate, ec)) {
                used -= old.bytes;
                --files;
            }
            ec.clear(); // A mapped or externally locked file may still be in use.
        };
        const auto earlier = [](const auto &a, const auto &b) { return a.written < b.written; };
        // A full cache commonly needs to replace just its oldest entry.
        const auto oldest = std::min_element(existing.begin(), existing.end(), earlier);
        if (oldest != existing.end()) {
            evict(*oldest);
            std::iter_swap(oldest, existing.end() - 1);
            existing.pop_back();
        }
        if (used > total || files >= 4096) {
            std::sort(existing.begin(), existing.end(), earlier);
            for (const auto &old : existing) {
                evict(old);
                if (used <= total && files < 4096) break;
            }
        }
        if (used > total || files >= 4096) {
            std::filesystem::remove(temporary, ec);
            return false;
        }
    }
#ifdef _WIN32
    if (MoveFileExW(temporary.c_str(), path.c_str(), MOVEFILE_REPLACE_EXISTING))
        return true;
#else
    std::filesystem::rename(temporary, path, ec);
    if (!ec)
        return true;
#endif
    std::filesystem::remove(temporary, ec);
    return false;
}
void save_cache(const std::filesystem::path &path, std::span<const std::uint8_t> data, std::size_t file_limit) {
    if (data.size() <= file_limit)
        save_cache_stream(path, file_limit, [&](std::ostream &file) {
            file.write(reinterpret_cast<const char *>(data.data()), static_cast<std::streamsize>(data.size()));
            return bool(file);
        });
}
} // namespace dfa::native
