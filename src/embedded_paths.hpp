#pragma once
#include "dfa/minidump.hpp"
#include "dfa/utf8.hpp"
#include <cstring>
#include <unordered_set>

namespace dfa::cli {

// Opt-in file strings. A path in data is not an authenticated build record.
// Use the extension as an anchor, so binaries with few strings skip most
// bytes in memchr. A scan never walks outside a captured module range.
struct EmbeddedPaths {
    struct Path {
        std::string text;
        std::uint64_t offset;
        bool wide;
    };
    std::vector<Path> items;
    bool more=false;

private:
    using Bytes=std::span<const std::uint8_t>;
    static bool letter(unsigned c) {return (c|32)>='a' && (c|32)<='z';}
    static bool digit(unsigned c) {return c>='0' && c<='9';}
    static bool slash(unsigned c) {return c=='/' || c=='\\';}
    static bool boundary(unsigned c) {
        return c<=32 || c=='"' || c=='\'' || c=='=' || c=='(' || c=='[' || c=='<';
    }

    template<unsigned step>
    static std::string candidate(Bytes data,std::size_t dot,std::size_t &start) {
        const auto code=[&](std::size_t i) -> unsigned {
            if constexpr (step==1) return data[i];
            else return data[i] | (unsigned(data[i+1])<<8);
        };
        const auto windows_prefix=[&](std::size_t i) {
            // A wide string can follow an odd-sized, byte-terminated
            // record. Its preceding two bytes need not form a wide NUL.
            return i<step || boundary(code(i-step)) ||
                   (step==2 && !data[i-1] && (i<3 || data[i-3]));
        };
        const auto n=data.size();
        if (n-dot<step*2 || code(dot)!='.' || !letter(code(dot+step))) return {};
        auto end=dot+step;
        while (n-end>=step) {
            const auto c=code(end);
            if (!letter(c) && !digit(c) && c!='+' && c!='_') {
                if (c && c!='"' && c!='\'' && c!='\r' && c!='\n' && c!=')' &&
                    !(c==':' && n-end>=2*step && digit(code(end+step)))) return {};
                break;
            }
            end+=step;
            if (end-dot>17*step) return {};
        }
        if (end<n && n-end<step) return {};
        auto pos=dot;
        unsigned parts=0;
        bool filename=false,root=false;
        while (pos>=step && end-pos<2048*step) {
            pos-=step;
            const auto c=code(pos);
            if (c==':' && pos>=step && letter(code(pos-step)) && slash(code(pos+step))) {
                // A drive prefix can follow a field label in a diagnostic.
                if (!windows_prefix(pos-step)) return {};
                pos-=step;
                root=true;
                break;
            }
            if (c<32 || c==127 || c=='<' || c=='>' || c==':' || c=='"' ||
                c=='|' || c=='?' || c=='*') return {};
            if (!slash(c)) {filename=true;continue;}
            if (!filename || slash(code(pos+step))) return {};
            ++parts;
            if (c=='/' && (pos<step || boundary(code(pos-step)))) {
                if (parts<2) return {};
                root=true;
                break;
            }
            if (c=='\\' && pos>=step && code(pos-step)=='\\') {
                if (parts<3 || !windows_prefix(pos-step)) return {};
                pos-=step;
                root=true;
                break;
            }
        }
        if (!root || !parts || end-pos>2048*step) return {};
        start=pos;
        std::string text;
        if constexpr (step==1) {
            const std::string_view raw(reinterpret_cast<const char *>(data.data()+start),end-start);
            if (!valid_utf8(raw)) return {};
            text=raw;
        } else {
            for (auto i=start;i<end;i+=step) {
                auto cp=code(i);
                if (cp>=0xd800 && cp<=0xdbff) {
                    i+=step;
                    if (i>=end || code(i)<0xdc00 || code(i)>0xdfff) return {};
                    cp=0x10000+((cp-0xd800)<<10)+(code(i)-0xdc00);
                } else if (cp>=0xdc00 && cp<=0xdfff) return {};
                append_utf8_cp(text,cp);
            }
        }
        return text;
    }

public:
    EmbeddedPaths(Bytes data,const DumpModule *module,std::span<const std::string_view> pdb,
                  std::uint32_t limit,std::uint32_t skip) {
        std::unordered_set<std::string> seen;
        // Already reported as CodeView metadata. Exclude every such
        // path before computing this page's item count and continuation.
        for (auto path:pdb) seen.emplace(path);
        const auto scan=[&](Bytes span,std::uint64_t base) {
            for (std::size_t i=0;i<span.size();) {
                const auto *p=static_cast<const std::uint8_t *>(
                    std::memchr(span.data()+i,'.',span.size()-i));
                if (!p) return;
                const auto dot=static_cast<std::size_t>(p-span.data());
                i=dot+1;
                if (i==span.size()) return;
                const bool wide=span[i]==0;
                std::size_t start=0;
                auto value=wide ? candidate<2>(span,dot,start) : candidate<1>(span,dot,start);
                if (value.empty() || !seen.insert(value).second) continue;
                if (skip) {--skip;continue;}
                if (items.size()==limit) {more=true;return;}
                items.push_back({std::move(value),base+start,wide});
            }
        };
        if (!module) scan(data,0);
        else for (const auto &run:module->ranges) {
            scan(data.subspan(run.offset,run.size),run.offset);
            if (more) break;
        }
    }
};
} // namespace dfa::cli
