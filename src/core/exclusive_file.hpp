#pragma once
#include <cstdio>
#include <filesystem>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#include <share.h>
#include <sys/stat.h>
#endif

namespace dfa {
inline FILE* create_exclusive_file(const std::filesystem::path& path) {
#ifdef _WIN32
    int fd = -1;
    if (_wsopen_s(&fd, path.c_str(), _O_WRONLY | _O_BINARY | _O_CREAT | _O_EXCL,
                  _SH_DENYRW, _S_IREAD | _S_IWRITE) != 0) return nullptr;
    auto* file = _fdopen(fd, "wb");
    if (!file) {
        _close(fd);
        std::error_code ignored;
        std::filesystem::remove(path, ignored);
    }
    return file;
#else
    return std::fopen(path.c_str(), "wbx");
#endif
}
} // namespace dfa
