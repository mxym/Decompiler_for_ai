#pragma once
#include <bitset>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <ostream>
#include <span>
#include <string_view>

namespace dfa { class MappedFile; struct PeInfo; }
namespace dfa::native {
#ifdef _WIN32
std::filesystem::path environment_path(const wchar_t *name);
// This filter only steers optional file opens. A negative always
// recovers the region from the input or walks reachable code.
class CacheRegionHints {
    std::bitset<65536> candidates_;
public:
    explicit CacheRegionHints(const std::filesystem::path &root);
    bool probe(const std::filesystem::path &path);
};
#endif
std::filesystem::path cache_root();
class CacheLock {
public:
    explicit CacheLock(const std::filesystem::path &root);
    ~CacheLock();
    CacheLock(const CacheLock &) = delete;
    CacheLock &operator=(const CacheLock &) = delete;
    bool held = false;
private:
#ifdef _WIN32
    void *handle_ = nullptr;
#else
    int fd_ = -1;
#endif
};
// Cold readers re-open the index under the builder lock. If the previous
// owner cancelled, exactly one waiting reader becomes the next builder.
class XrefBuildLock {
public:
    explicit XrefBuildLock(const std::filesystem::path &index);
    ~XrefBuildLock();
    XrefBuildLock(const XrefBuildLock &)=delete;
    XrefBuildLock &operator=(const XrefBuildLock &)=delete;
private:
#ifdef _WIN32
    void *handle_=nullptr;
    std::uint64_t offset_=0;
#else
    int fd_=-1;
    std::filesystem::path path_;
#endif
};
enum class CacheStamp { Basic, Precise, FileIdentity, ImageContents };
std::filesystem::path cache_path(const std::filesystem::path &input, std::size_t size, std::string_view purpose,
                                 CacheStamp stamp = CacheStamp::Basic, const MappedFile *source = nullptr,
                                 const PeInfo *layout = nullptr);
inline constexpr std::size_t xref_file_limit = 256u << 20;
inline constexpr std::size_t xref_cache_file_count = 4096;
bool save_cache_stream(const std::filesystem::path &path, std::size_t file_limit,
                       const std::function<bool(std::ostream &)> &write,
                       const std::filesystem::path &keep = {});
struct CacheWrite {
    std::filesystem::path path;
    std::size_t limit = 0;
    std::function<bool(std::ostream &)> write;
    bool saved = false;
};
void save_cache_batch(std::span<CacheWrite> files, const std::filesystem::path &keep);
void save_cache(const std::filesystem::path &file, std::span<const std::uint8_t> data,
                std::size_t file_limit = 32u << 20);
} // namespace dfa::native
