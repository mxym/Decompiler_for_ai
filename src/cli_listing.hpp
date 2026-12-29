#pragma once
#include "cli_output.hpp"

namespace dfa::cli {
// Streaming all of .text must not retain one address record per decoded
// byte. Save one checkpoint per chunk and replay at most one chunk if a
// later @N asks for a row. Linear selections are verified and sorted by RVA.
class LinearListing {
    static constexpr std::uint32_t chunk=4096;
    struct Page {
        std::uint64_t index;
        std::uint32_t rva;
        std::string cursor;
    };
    std::vector<Page> pages_;
    std::uint64_t size_=0;
    const SessionLookup *lookup_=nullptr;
    NativeAnswer replay(const Page &page) const {
        return (*lookup_)({NativeMode::LinearAssembly,page.cursor,chunk,0,{}});
    }
public:
    explicit LinearListing(const SessionLookup &lookup):lookup_(&lookup) {}
    void append(std::string_view cursor,std::span<const NativeLine> lines) {
        if (lines.empty()) return;
        pages_.push_back({size_,lines.front().rva,std::string(cursor)});
        size_+=lines.size();
    }
    std::optional<std::uint32_t> select(std::uint64_t index) const {
        if (index>=size_) return {};
        const auto &p=*std::prev(std::ranges::upper_bound(pages_,index,{},&Page::index));
        const auto page=replay(p);
        if (index-p.index>=page.lines.size()) return {};
        return page.lines[static_cast<std::size_t>(index-p.index)].rva;
    }
    bool contains(std::uint64_t n) const {
        if (n>UINT32_MAX) return false;
        const auto it=std::ranges::upper_bound(pages_,n,{},&Page::rva);
        if (it==pages_.begin()) return false;
        const auto page=replay(*std::prev(it));
        return std::ranges::binary_search(page.lines,n,{},&NativeLine::rva);
    }
    static NativeAnswer read(const SessionLookup &lookup,std::string_view cursor) {
        return lookup({NativeMode::LinearAssembly,cursor,chunk,0,{}});
    }
};

// A batch input line, an interactive "linear-asm ... all", and a standalone
// --native-limit=all selection have identical bounds and continuation rules.
template<class Prefix>
NativeAnswer write_full_listing(const SessionLookup &lookup,std::string_view start,bool json,bool v2,
                                Prefix prefix,bool wrap,LinearListing *history=nullptr) {
    std::string cursor(start),scope;
    bool first=true;
    for (;;) {
        auto page=LinearListing::read(lookup,cursor);
        if (!page.error.empty() && first) return page;
        if (first) {
            scope=page.scope;
            prefix();
            if (json) {
                std::cout<<'{';
                if (v2) std::cout<<v2_version<<',';
                std::cout<<"\"lines\":[";
            }
        }
        if (history) history->append(cursor,page.lines);
        write_native_lines(page.lines,json,false,!first,{},JsonFormat{v2});
        first=false;
        if (page.limited && (page.next_address.empty() || page.next_address==cursor || page.lines.empty()))
            page.error="linear assembly could not advance";
        if (!page.error.empty()) scope+="; partial: "+page.error;
        if (!page.limited || !page.error.empty()) {
            if (json) {
                std::cout<<"],\"limited\":"<<(page.error.empty() ? "false" : "true")
                         <<",\"scope\":\""<<cli_json_escape(scope)<<'"';
                if (v2) {
                    v2_coverage(std::cout,page.error.empty() ? "view" : "partial",scope);
                    std::cout<<",\"next\":null";
                }
                std::cout<<(wrap ? "}}\n" : "}\n");
            } else if (!scope.empty()) std::cout<<scope<<'\n';
            std::cout.flush();
            break;
        }
        if (!std::cout) throw std::runtime_error("could not write full assembly output");
        cursor=std::move(page.next_address);
    }
    return {};
}
} // namespace dfa::cli
