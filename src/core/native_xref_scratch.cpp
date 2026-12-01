#include "native_xref_scratch.hpp"
#include <memory>
#include <utility>

#ifdef _WIN32
#include <atomic>
#include <filesystem>
#include <fcntl.h>
#include <io.h>
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif

namespace dfa::native::xref {
std::FILE *open_scratch_file() {
#ifdef _WIN32
    // The Windows CRT's tmpfile may require write access to a drive root.
    // Create exclusively in the user's temp directory and let the OS unlink.
    std::error_code ec;
    const auto dir = std::filesystem::temp_directory_path(ec);
    if (ec) return nullptr;
    static std::atomic<unsigned> sequence{0};
    for (unsigned i = 0; i < 64; ++i) {
        const auto name = L"dfa-xref-" + std::to_wstring(GetCurrentProcessId()) + L"-" +
                          std::to_wstring(sequence.fetch_add(1, std::memory_order_relaxed)) + L".tmp";
        HANDLE h = CreateFileW((dir / name).c_str(), GENERIC_READ | GENERIC_WRITE | DELETE, 0, nullptr,
                               CREATE_NEW, FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE, nullptr);
        if (h == INVALID_HANDLE_VALUE) {
            if (GetLastError() == ERROR_FILE_EXISTS) continue;
            return nullptr;
        }
        const int fd = _open_osfhandle(reinterpret_cast<intptr_t>(h), _O_RDWR | _O_BINARY | _O_NOINHERIT);
        if (fd < 0) { CloseHandle(h); return nullptr; }
        auto *f = _fdopen(fd, "w+b");
        if (!f) _close(fd);
        return f;
    }
    return nullptr;
#else
    return std::tmpfile();
#endif
}
// Closing the file after mapping releases its directory entry while the
// mapping stays readable for the lifetime of this query session.
ScratchMapping::~ScratchMapping() { reset(); }
ScratchMapping::ScratchMapping(ScratchMapping &&other) noexcept
    : data_(std::exchange(other.data_, {})) {}
ScratchMapping &ScratchMapping::operator=(ScratchMapping &&other) noexcept {
    if (this != &other) {
        reset();
        data_ = std::exchange(other.data_, {});
    }
    return *this;
}
void ScratchMapping::reset() {
    if (data_.empty()) return;
#ifdef _WIN32
    UnmapViewOfFile(data_.data());
#else
    munmap(const_cast<std::uint8_t *>(data_.data()), data_.size());
#endif
    data_ = {};
}
bool ScratchMapping::store(std::span<const std::uint8_t> data) {
    std::unique_ptr<std::FILE, decltype(&std::fclose)> file(open_scratch_file(), &std::fclose);
    return file && !data.empty() && std::fwrite(data.data(),1,data.size(),file.get())==data.size() &&
           map_written(file.get(),data.size());
}
bool ScratchMapping::map_written(std::FILE *file,std::size_t size) {
    if (!size || std::fflush(file)) return false;
#ifdef _WIN32
    auto handle = reinterpret_cast<HANDLE>(_get_osfhandle(_fileno(file)));
    HANDLE mapping = CreateFileMappingW(handle, nullptr, PAGE_READONLY, 0, 0, nullptr);
    if (!mapping) return false;
    const auto *view = static_cast<const std::uint8_t *>(MapViewOfFile(mapping, FILE_MAP_READ, 0, 0, 0));
    CloseHandle(mapping);
    if (!view) return false;
#else
    auto *view = static_cast<std::uint8_t *>(mmap(nullptr,size,PROT_READ,MAP_PRIVATE,fileno(file),0));
    if (view == MAP_FAILED) return false;
#endif
    reset();
    data_ = {view,size};
    return true;
}
} // namespace dfa::native::xref
