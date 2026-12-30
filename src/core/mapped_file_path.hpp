#pragma once

#ifdef _WIN32
#include <array>
#include <filesystem>
#include <windows.h>

namespace dfa {
// Preserve the user-facing path. Only the filesystem call receives the
// extended spelling, after Windows resolves relative paths and separators.
inline std::filesystem::path windows_input_path(const std::filesystem::path &path) {
    const auto &raw=path.native();
    if (raw.starts_with(L"\\\\?\\") || raw.starts_with(L"\\\\.\\") ||
        (path.is_absolute() && raw.size()<MAX_PATH-12)) return path;
    std::array<wchar_t,MAX_PATH> small{};
    const auto needed=GetFullPathNameW(raw.c_str(),static_cast<DWORD>(small.size()),small.data(),nullptr);
    if (!needed || needed<MAX_PATH-12 || needed>32767) return path;
    std::wstring full;
    if (needed<small.size()) full.assign(small.data(),needed);
    else {
        full.resize(needed);
        const auto written=GetFullPathNameW(raw.c_str(),needed,full.data(),nullptr);
        if (!written || written>=needed) return path;
        full.resize(written);
    }
    if (full.starts_with(L"\\\\")) return L"\\\\?\\UNC\\"+full.substr(2);
    return L"\\\\?\\"+full;
}
} // namespace dfa
#endif
