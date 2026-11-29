#include "native_decompile.hpp"
#include "native_cache.hpp"
#include "dfa/mapped_file.hpp"
#include "miniz.h"
#include <chrono>
#include <cstring>
#include <fstream>
#include <sstream>
#ifdef _WIN32
#include <windows.h>
#endif

namespace dfa::native {
namespace {
#ifdef _WIN32
constexpr std::size_t max_text = 1024 * 1024;

std::string cached_text(const std::filesystem::path &path) {
    if (path.empty())
        return {};
    MappedFile file(path);
    auto d = file.bytes();
    if (!file.valid() || d.size() < 9 || d.size() > max_text + 9 || std::memcmp(d.data(), "ARC1", 4))
        return {};
    std::uint32_t size;
    std::memcpy(&size, d.data() + 4, 4);
    if (!size || size > max_text)
        return {};
    if (!d[8] && d.size() == size + 9)
        return {reinterpret_cast<const char *>(d.data() + 9), size};
    if (d[8] != 1)
        return {};
    std::string text(size, '\0');
    mz_ulong length = size;
    if (mz_uncompress(reinterpret_cast<unsigned char *>(text.data()), &length, d.data() + 9,
                      static_cast<mz_ulong>(d.size() - 9)) != MZ_OK ||
        length != size)
        return {};
    return text;
}

void store_text(const std::filesystem::path &file, const std::string &text) {
    if (file.empty() || text.size() > max_text)
        return;
    const auto size = static_cast<std::uint32_t>(text.size());
    const auto *raw = reinterpret_cast<const std::uint8_t *>(text.data());
    mz_ulong length = mz_compressBound(size);
    std::vector<std::uint8_t> data(9 + length);
    std::memcpy(data.data(), "ARC1", 4);
    std::memcpy(data.data() + 4, &size, 4);
    if (size > 256 && mz_compress2(data.data() + 9, &length, raw, size, 1) == MZ_OK && length + 16 < size) {
        data[8] = 1;
        data.resize(9 + length);
    } else {
        data.resize(9 + size);
        std::memcpy(data.data() + 9, raw, size);
    }
    save_cache(file, data);
}

class Handle {
  public:
    HANDLE value = nullptr;
    ~Handle() {
        if (value && value != INVALID_HANDLE_VALUE)
            CloseHandle(value);
    }
    Handle() = default;
    Handle(const Handle &) = delete;
    Handle &operator=(const Handle &) = delete;
};

// Some loaders spend substantial time probing a large overlay. For a small
// mapped image followed by a large overlay, present just the identical headers
// and file-backed section bytes. All PE virtual addresses stay unchanged.
class LoaderInput {
  public:
    std::filesystem::path path;
    explicit LoaderInput(const Image &image, const std::filesystem::path &original) : path(original) {
        const auto prefix = image.pe.overlay_offset;
        if (!prefix || prefix > (16u << 20) || image.pe.overlay_size < (64u << 20) ||
            prefix > image.bytes.size() || image.pe.overlay_size < 8 * prefix)
            return;
        std::error_code ec;
        auto root = std::filesystem::temp_directory_path(ec);
        if (ec)
            return;
        wchar_t name[MAX_PATH]{};
        if (!GetTempFileNameW(root.c_str(), L"arf", 0, name))
            return;
        temp = name;
        std::ofstream out(temp, std::ios::binary | std::ios::trunc);
        out.write(reinterpret_cast<const char *>(image.bytes.data()), static_cast<std::streamsize>(prefix));
        out.close();
        if (out)
            path = temp;
    }
    ~LoaderInput() {
        if (!temp.empty()) {
            std::error_code ec;
            std::filesystem::remove(temp, ec);
        }
    }

  private:
    std::filesystem::path temp;
};

std::wstring quote(const std::wstring &value) {
    std::wstring result = L"\"";
    std::size_t slashes = 0;
    for (auto c : value) {
        if (c == L'\\') {
            ++slashes;
            continue;
        }
        result.append(c == L'"' ? 2 * slashes + 1 : slashes, L'\\');
        result += c;
        slashes = 0;
    }
    result.append(2 * slashes, L'\\');
    result += L'"';
    return result;
}

bool invoke(const std::filesystem::path &input, std::uint64_t va, std::string &text, std::string &error) {
    const auto appdata = environment_path(L"LOCALAPPDATA");
    if (appdata.empty()) {
        error = "LOCALAPPDATA unavailable";
        return false;
    }
    const auto root = appdata / "dfa" / "engines" / "rizin-cutter-2.5.0";
    const auto exe = root / "rizin.exe";
    if (!std::filesystem::is_regular_file(exe)) {
        error = "native backend missing; run python tools/install_native_backend.py";
        return false;
    }
    SECURITY_ATTRIBUTES attributes{sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE};
    Handle read, write, nul;
    if (!CreatePipe(&read.value, &write.value, &attributes, 0) ||
        !SetHandleInformation(read.value, HANDLE_FLAG_INHERIT, 0)) {
        error = "could not create decompiler output pipe";
        return false;
    }
    nul.value = CreateFileW(L"NUL", GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &attributes,
                            OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (nul.value == INVALID_HANDLE_VALUE) {
        error = "could not redirect backend diagnostics";
        return false;
    }
    STARTUPINFOW si{};
    si.cb = sizeof(si);
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdOutput = write.value;
    si.hStdError = nul.value;
    si.hStdInput = nul.value;
    std::wostringstream script;
    script << L"e ghidra.sleighhome=lib/rizin/plugins/rz_ghidra_sleigh;"
              L"afco share/types/cc-x86-64.sdb;e analysis.cc=ms;s 0x"
           << std::hex << va << L";af;pdg";
    // The only generated interpreter argument is a numeric VA. The filename
    // is passed separately as an ordinary process argument, including spaces.
    auto cmd = quote(exe.wstring()) +
               L" -N -q -X -e scr.color=0 -e bin.strings=false"
               L" -e analysis.calls=false -e analysis.hasnext=false -c " +
               quote(script.str()) + L" " + quote(std::filesystem::absolute(input).wstring());
    PROCESS_INFORMATION pi{};
    if (!CreateProcessW(exe.c_str(), cmd.data(), nullptr, nullptr, TRUE, CREATE_NO_WINDOW, nullptr, root.c_str(),
                        &si, &pi)) {
        error = "could not start native backend";
        return false;
    }
    Handle proc, thread;
    proc.value = pi.hProcess;
    thread.value = pi.hThread;
    CloseHandle(write.value);
    write.value = nullptr;
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(15);
    bool ended = false;
    for (;;) {
        DWORD ready = 0;
        if (!PeekNamedPipe(read.value, nullptr, 0, nullptr, &ready, nullptr)) {
            if (GetLastError() != ERROR_BROKEN_PIPE)
                error = "backend output unavailable";
            break;
        }
        if (ready) {
            char buf[8192];
            DWORD n = 0;
            if (!ReadFile(read.value, buf, std::min<DWORD>(ready, sizeof(buf)), &n, nullptr)) {
                error = "could not read backend output";
                break;
            }
            text.append(buf, n);
            if (text.size() > max_text) {
                error = "pseudo-C exceeded the 1 MiB function budget";
                break;
            }
        } else if (ended)
            break;
        else
            ended = WaitForSingleObject(proc.value, 10) == WAIT_OBJECT_0;
        if (std::chrono::steady_clock::now() >= deadline) {
            error = "decompiler time budget reached (15 s)";
            break;
        }
    }
    if (!error.empty()) {
        TerminateProcess(proc.value, 1);
        WaitForSingleObject(proc.value, 1000);
        return false;
    }
    DWORD status = 1;
    if (WaitForSingleObject(proc.value, 1000) != WAIT_OBJECT_0) {
        TerminateProcess(proc.value, 1);
        error = "decompiler did not exit";
        return false;
    }
    if (!GetExitCodeProcess(proc.value, &status) || status || text.find('{') == text.npos ||
        text.find('}') == text.npos || text.find("Ghidra Decompiler Error:") != text.npos) {
        error = "Ghidra could not recover this function; inspect the address with --asm";
        return false;
    }
    return true;
}
#endif
} // namespace

NativeAnswer decompile(const Image &image, const std::filesystem::path &path, std::uint32_t start,
                       std::uint32_t limit, std::uint32_t skip) {
    NativeAnswer answer;
    if (image.at(start, true).empty()) {
        answer.error = "address has no executable file bytes";
        return answer;
    }
#ifdef _WIN32
    const auto file = cache_path(path, image.bytes.size(), "pseudo-2.5.0-ms-v2:" + std::to_string(start));
    auto text = cached_text(file);
    if (text.empty()) {
        LoaderInput input(image, path);
        if (!invoke(input.path, image.pe.image_base + start, text, answer.error))
            return answer;
        store_text(file, text);
    }
    std::istringstream in(text);
    std::string line, body;
    std::uint32_t count = 0;
    while (std::getline(in, line)) {
        if (!line.empty() && line.back() == '\r')
            line.pop_back();
        if (line.empty())
            continue;
        if (skip) {
            --skip;
            continue;
        }
        if (count++ == limit) {
            answer.limited = true;
            break;
        }
        if (!body.empty())
            body += '\n';
        body += line;
    }
    if (!body.empty())
        answer.lines.push_back({start, std::move(body)});
    answer.scope = "pseudo-C; address denotes function entry";
#else
    (void)path;
    (void)limit;
    (void)skip;
    answer.error = "the optional Rizin/Ghidra backend currently targets Windows x64";
#endif
    return answer;
}
} // namespace dfa::native
