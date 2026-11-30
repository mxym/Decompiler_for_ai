#pragma once
#include "dfa/zip_directory.hpp"
#include "dfa/native_query.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string_view>

namespace dfa::cli {
inline std::string cli_json_escape(std::string_view value){
    std::string out;
    out.reserve(value.size()+8);
    for(unsigned char c:value){
        switch(c){
        case '\\': out += "\\\\"; break;
        case '"': out += "\\\""; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        default:
            if(c<0x20){
                char buf[7];std::snprintf(buf,sizeof(buf),"\\u%04x",static_cast<unsigned int>(c));out += buf;
            }else out.push_back(static_cast<char>(c));
        }
    }
    return out;
}

inline void write_zip_list(const dfa::ZipDirectoryPage &page, bool json, bool chinese) {
    if (json) {
        std::cout << "{\"total\":" << page.total << ",\"members\":[";
        bool comma = false;
        for (const auto &entry : page.members) {
            if (comma) std::cout << ',';
            comma = true;
            std::cout << "{\"index\":" << entry.index << ",\"name\":\"" << cli_json_escape(entry.name)
                      << "\",\"compressed_bytes\":" << entry.compressed_bytes << ",\"uncompressed_bytes\":" << entry.uncompressed_bytes
                      << ",\"method\":" << entry.method << ",\"directory\":" << (entry.directory ? "true" : "false")
                      << ",\"encrypted\":" << (entry.encrypted ? "true" : "false") << '}';
        }
        std::cout << ']';
        if (page.next_skip) std::cout << ",\"next_skip\":" << *page.next_skip;
        std::cout << "}\n";
        return;
    }
    std::cout << (chinese ? "ZIP 成员总数=" : "ZIP members=") << page.total << '\n';
    for (const auto &entry : page.members) {
        std::cout << "--zip-member=" << entry.index << "  \"" << cli_json_escape(entry.name) << '"'
                  << (chinese ? "  压缩字节数=" : "  compressed_bytes=") << entry.compressed_bytes
                  << (chinese ? "  原始字节数=" : "  uncompressed_bytes=") << entry.uncompressed_bytes
                  << (chinese ? "  压缩方法=" : "  method=") << entry.method;
        if (entry.directory) std::cout << (chinese ? "  目录" : "  directory");
        if (entry.encrypted) std::cout << (chinese ? "  已加密" : "  encrypted");
        std::cout << '\n';
    }
    if (page.next_skip)
        std::cout << (chinese ? "下一页  " : "Next page  ") << "--zip-list --zip-skip=" << *page.next_skip << '\n';
}

inline void write_native_json(const dfa::NativeAnswer &answer, dfa::NativeMode mode, std::uint32_t limit,
                       std::uint32_t skip, bool mixed=false, std::string *prior_scope=nullptr, bool newline=true) {
    const char *end = newline ? "}\n" : "}";
    if (!answer.error.empty()) {
        std::cout << "{\"error\":\"" << cli_json_escape(answer.error) << '"' << end;
        return;
    }
    if (!answer.functions.empty()) {
        std::cout << "{\"functions\":[";
        bool comma = false;
        for (const auto &item : answer.functions) {
            if (comma)
                std::cout << ',';
            comma = true;
            std::cout << "{\"address\":\"" << cli_json_escape(item.requested_address) << "\",\"answer\":";
            write_native_json(item, mode, limit, skip, false, nullptr, false);
            std::cout << '}';
        }
        std::cout << ']' << end;
        return;
    }
    if (mode == dfa::NativeMode::Search || mode == dfa::NativeMode::SearchNext) {
        std::cout << "{\"hits\":[";
        for (std::size_t i = 0; i < answer.hits.size(); ++i) {
            if (i)
                std::cout << ',';
            std::cout << "{\"offset\":" << answer.hits[i].offset << ",\"encoding\":\"" << answer.hits[i].encoding
                      << "\"}";
        }
        std::cout << "],\"limited\":" << (answer.limited ? "true" : "false") << end;
        return;
    }
    std::cout << "{\"lines\":[";
    for (std::size_t i = 0; i < answer.lines.size(); ++i) {
        const auto &line = answer.lines[i];
        if (i)
            std::cout << ',';
        std::cout << "{\"rva\":" << line.rva << ",\"text\":\"" << cli_json_escape(line.text) << "\"}";
    }
    std::cout << "],\"limited\":" << (answer.limited ? "true" : "false");
    if (mode == dfa::NativeMode::References)
        std::cout << ",\"coverage\":\"" << (answer.partial_xref ? "partial" : "reachable_only") << "\"";
    if (answer.next_rva) {
        std::cout << ",\"next_rva\":" << *answer.next_rva;
        if (mixed)
            std::cout << ",\"next_address\":\"0x" << std::hex << *answer.next_rva << std::dec << "\"";
    }
    else if (answer.limited && (mode == dfa::NativeMode::Decompile || mode == dfa::NativeMode::Explain ||
                                mode == dfa::NativeMode::FunctionAssembly || mode == dfa::NativeMode::Ghidra ||
                                mode == dfa::NativeMode::References || mode == dfa::NativeMode::Guards))
        std::cout << ",\"next_skip\":" << std::uint64_t(skip) + limit;
    if (answer.resume_rva)
        std::cout << ",\"resume_from\":\"0x" << std::hex << *answer.resume_rva << std::dec << '"';
    if (prior_scope && !answer.scope.empty() && answer.scope == *prior_scope)
        std::cout << ",\"scope_ref\":\"prev\"" << end;
    else {
        std::cout << ",\"scope\":\"" << cli_json_escape(answer.scope) << '"' << end;
        if (prior_scope) *prior_scope=answer.scope;
    }
}

inline bool parse_session_row(std::string_view row, dfa::NativeRequest &request) {
    using M = dfa::NativeMode;
    if (row == "search-next") {
        request.mode = M::SearchNext;
        request.location = {};
        return true;
    }
    if (row.starts_with("search-in ") || row.starts_with("search-in\t")) {
        row.remove_prefix(10);
        const auto split = row.find_first_of(" \t");
        if (split == row.npos || !split)
            return false;
        request.mode = M::Search;
        request.from = row.substr(0, split);
        request.location = row.substr(split + 1);
        return true;
    }
    if (row.starts_with("search ") || row.starts_with("search\t")) {
        request.mode = M::Search;
        request.location = row.substr(7);
        return true;
    }
    std::array<std::string_view,5> fields;
    unsigned n = 0;
    while (true) {
        const auto first = row.find_first_not_of(" \t");
        if (first == row.npos) break;
        if (n == fields.size()) return false;
        row.remove_prefix(first);
        const auto end = row.find_first_of(" \t");
        fields[n++] = row.substr(0, end);
        if (end == row.npos) break;
        row.remove_prefix(end);
    }
    if (n < 2) return false;
    static constexpr std::pair<std::string_view,M> modes[] = {
        {"asm",M::Assembly},{"function-asm",M::FunctionAssembly},{"xref",M::References},{"decompile",M::Decompile},
        {"explain",M::Explain},{"origin",M::Origin},{"branch",M::Branch},{"guards",M::Guards}};
    auto it = std::find_if(std::begin(modes),std::end(modes),[&](auto item){return item.first == fields[0];});
    if (it == std::end(modes)) return false;
    request.mode = it->second;
    request.location = fields[1];
    auto number = [](std::string_view text, std::uint32_t &v) {
        auto r = std::from_chars(text.data(), text.data()+text.size(), v);
        return r.ec == std::errc{} && r.ptr == text.data()+text.size();
    };
    if (n >= 3 && (!number(fields[2],request.limit) || !request.limit || request.limit > 4096)) return false;
    if (n >= 4 && !number(fields[3],request.skip)) return false;
    if (request.skip && (request.mode == M::Assembly || request.mode == M::Origin || request.mode == M::Branch)) return false;
    if (n == 5) {
        if (request.mode != M::Explain && request.mode != M::Branch && request.mode != M::Origin && request.mode != M::Guards) return false;
        request.from = fields[4];
    }
    return true;
}

inline dfa::NativeAnswer read_native_addresses(const dfa::SessionLookup &lookup, dfa::NativeMode mode, std::uint32_t limit,
                                         std::uint32_t skip, std::string_view from, bool compact) {
    std::string prior_scope;
    // A full address list or a literal search term still has a bounded input size.
    char row[65537];
    while (std::cout) {
        dfa::NativeAnswer result;
        dfa::NativeRequest request{mode, {}, limit, skip, from};
        if (std::cin.getline(row, sizeof(row))) {
            auto size = static_cast<std::size_t>(std::cin.gcount()) - (std::cin.eof() ? 0 : 1);
            if (size && row[size - 1] == '\r')
                --size;
            request.location = std::string_view(row, size);
            if (mode == dfa::NativeMode::Session && !parse_session_row(request.location, request))
                result.error = "expected MODE ADDRESS [LIMIT [SKIP [FROM]]]";
            else
                result = lookup(request);
        } else if (std::cin.bad()) {
            result.error = "could not read native query input";
            return result;
        } else if (std::cin.eof()) {
            break;
        } else {
            std::cin.clear();
            std::cin.ignore(std::numeric_limits<std::streamsize>::max(), '\n');
            result.error = "address line too long";
        }
        write_native_json(result, request.mode, request.limit, request.skip, mode==dfa::NativeMode::Session, compact ? &prior_scope : nullptr);
        std::cout.flush();
    }
    return {};
}

} // namespace dfa::cli
