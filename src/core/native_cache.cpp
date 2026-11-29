#include "native_cache.hpp"
#include "dfa/path_utf8.hpp"
#include "dfa/sha256.hpp"
#include <algorithm>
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
        std::filesystem::path path;
        std::uintmax_t bytes;
#ifdef _WIN32
        std::uint64_t written;
#else
        std::filesystem::file_time_type written;
#endif
    };
    std::vector<CachedFile> existing;
    std::uintmax_t used = 0;
#ifdef _WIN32
    // Win32 returns size, attributes and write time in the directory listing.
    // Querying those separately reopens every prior region on every insertion.
    const auto own_name = path.filename().native();
    WIN32_FIND_DATAW entry{};
    const auto pattern = root / L"*.qix";
    auto handle = FindFirstFileExW(pattern.c_str(), FindExInfoBasic, &entry,
                                   FindExSearchNameMatch, nullptr, FIND_FIRST_EX_LARGE_FETCH);
    if (handle == INVALID_HANDLE_VALUE && (GetLastError() == ERROR_INVALID_PARAMETER || GetLastError() == ERROR_NOT_SUPPORTED))
        handle = FindFirstFileW(pattern.c_str(), &entry);
    if (handle == INVALID_HANDLE_VALUE) {
        if (GetLastError() != ERROR_FILE_NOT_FOUND) return false;
    } else {
        struct CloseSearch {
            HANDLE handle;
            ~CloseSearch() { FindClose(handle); }
        } close_search{handle};
        do {
            const std::wstring_view name(entry.cFileName);
            if ((entry.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT)) ||
                name.size() != 68 || !name.ends_with(L".qix") || name == own_name ||
                name.substr(0, 64).find_first_not_of(L"0123456789abcdef") != name.npos) continue;
            const auto bytes = (std::uint64_t(entry.nFileSizeHigh) << 32) | entry.nFileSizeLow;
            if (bytes > UINTMAX_MAX - used) return false;
            const auto &ft = entry.ftLastWriteTime;
            existing.push_back({root / name, bytes, (std::uint64_t(ft.dwHighDateTime) << 32) | ft.dwLowDateTime});
            used += bytes;
        } while (FindNextFileW(handle, &entry));
        if (GetLastError() != ERROR_NO_MORE_FILES) return false;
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
        existing.push_back({it->path(), bytes, written});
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
        std::sort(existing.begin(), existing.end(), [](const auto &a, const auto &b) { return a.written < b.written; });
        auto files = existing.size();
        for (const auto &old : existing) {
            if (used <= total && files < 4096)
                break;
            if (old.path == keep) continue;
            if (std::filesystem::remove(old.path, ec)) {
                used -= old.bytes;
                --files;
            }
            ec.clear(); // A mapped or externally locked file may still be in use.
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
