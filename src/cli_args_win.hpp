#pragma once
#ifdef _WIN32
#include <windows.h>
#include <shellapi.h>
#include <iostream>
#include <string>
#include <vector>
#endif
namespace dfa::cli {
#ifdef _WIN32
inline std::string utf8_from_wide(const wchar_t* w){
    if(!w)return {};
    int n=WideCharToMultiByte(CP_UTF8,0,w,-1,nullptr,0,nullptr,nullptr);if(n<=1)return {};std::string s(static_cast<std::size_t>(n),'\0');WideCharToMultiByte(CP_UTF8,0,w,-1,s.data(),n,nullptr,nullptr);s.resize(static_cast<std::size_t>(n-1));return s;
}
inline std::vector<std::string> windows_utf8_args(){
    int n=0;LPWSTR* w=CommandLineToArgvW(GetCommandLineW(),&n);std::vector<std::string> out;if(!w)return out;out.reserve(static_cast<std::size_t>(n));for(int i=0;i<n;++i)out.push_back(utf8_from_wide(w[i]));LocalFree(w);return out;
}
#endif

#ifdef _WIN32
class ConsoleEncoding {
public:
    ConsoleEncoding() {
        if (is_console(STD_OUTPUT_HANDLE) || is_console(STD_ERROR_HANDLE)) {
            const auto page = GetConsoleOutputCP();
            if (page && page != CP_UTF8 && SetConsoleOutputCP(CP_UTF8)) output_page = page;
        }
        if (is_console(STD_INPUT_HANDLE)) {
            const auto page = GetConsoleCP();
            if (page && page != CP_UTF8 && SetConsoleCP(CP_UTF8)) input_page = page;
        }
    }
    ~ConsoleEncoding() {
        if (output_page && GetConsoleOutputCP() == CP_UTF8) {
            std::cout.flush();
            std::cerr.flush();
            SetConsoleOutputCP(output_page);
        }
        if (input_page && GetConsoleCP() == CP_UTF8) SetConsoleCP(input_page);
    }
private:
    static bool is_console(DWORD stream) {
        DWORD mode;
        return GetConsoleMode(GetStdHandle(stream), &mode) != 0;
    }
    UINT input_page = 0;
    UINT output_page = 0;
};
#endif
} // namespace dfa::cli
