#include "dfa/search.hpp"
#include "dfa/minidump.hpp"
#include "search_selection.hpp"
#include "search_addresses.hpp"
#include "search_captured.hpp"
#include "search_parallel.hpp"
#include "search_launch.hpp"
#include "search_gpu_batch.hpp"
#include "search_blocks.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/path_utf8.hpp"
#include <algorithm>
#include <array>
#include <cctype>
#include <charconv>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <fstream>
#include <limits>
#include <optional>
#include <unordered_set>
#include <span>
#include <string_view>
#include <utility>
#include <vector>
#ifdef _WIN32
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include "search_disk_win.hpp"
#endif
namespace dfa { namespace {
std::string lower(std::string s){for(auto&c:s)c=char(std::tolower(static_cast<unsigned char>(c)));return s;}
int priority(const std::filesystem::path&p){
    auto e=lower(path_utf8(p.extension()));
    static const std::array<const char*,23> hi={".dat",".bin",".data",".pak",".pck",".rpa",".rpyc",".pyc",".pyz",".luac",".lua",".json",".txt",".xml",".yaml",".yml",".ini",".cfg",".db",".sqlite",".assets",".res",".resource"};
    static const std::array<const char*,13> mid={".js",".ts",".html",".css",".wasm",".dll",".so",".dylib",".class",".dex",".jar",".wxapkg",".asset"};
    if(std::find(hi.begin(),hi.end(),e)!=hi.end())return 0;
    if(std::find(mid.begin(),mid.end(),e)!=mid.end())return 1;
    if(e==".exe"||e==".elf"||e.empty())return 3;
    return 2;
}
void append_escaped(std::string &out,std::string_view s) {
    std::size_t start=0;
    for (std::size_t i=0;i<s.size();++i) {
        const auto c=static_cast<unsigned char>(s[i]);
        if (c>=0x20 && c!='"' && c!='\\') continue;
        out.append(s.substr(start,i-start));
        start=i+1;
        out+='\\';
        switch (c) {
        case '\n': out+='n'; break;
        case '\r': out+='r'; break;
        case '\t': out+='t'; break;
        case '"': case '\\': out+=s[i]; break;
        default:
            constexpr auto hex="0123456789abcdef";
            out+="u00";
            out+=hex[c>>4];
            out+=hex[c&15];
        }
    }
    out.append(s.substr(start));
}
void append_number(std::string &out,std::uint64_t value,int radix=10) {
    char buf[24];
    const auto end=std::to_chars(buf,buf+sizeof(buf),value,radix).ptr;
    out.append(buf,end);
}
// Render valid Unicode at the same byte offsets used by the matcher.
std::string search_context(std::span<const std::uint8_t> data, std::size_t at, std::size_t length,
                           std::size_t radius, std::string_view encoding, std::string *multilingual=nullptr) {
    const auto prefix=std::min(radius,at);
    const bool wide=encoding=="utf16le";
    auto pos=at-(wide ? prefix-prefix%2 : prefix);
    auto end=at+length+std::min(radius,data.size()-at-length);
    if (encoding=="ascii") {
        // Existing byte-oriented consumers use the fixed-width ASCII preview.
        std::string text;
        text.reserve(end-pos);
        bool high=false;
        for (const auto c : data.subspan(pos,end-pos)) {
            high|=c>=128;
            text.push_back(c>=32 && c<=126 ? static_cast<char>(c) : '.');
        }
        if (high && multilingual)
            *multilingual=search_context(data,at,length,radius,"utf8-preview");
        return text;
    }
    // An adjacent NUL terminates the surrounding string. Preserve the whole
    // match (even when its encoding contains zero bytes) and its byte offset.
    if (wide) {
        for (auto i=at; i-pos>=2; i-=2) {
            if (!(data[i-2] | data[i-1])) { pos=i; break; }
        }
        for (auto i=at+length; end-i>=2; i+=2) {
            if (!(data[i] | data[i+1])) { end=i; break; }
        }
    } else {
        for (auto i=at; i>pos; --i) {
            if (!data[i-1]) { pos=i; break; }
        }
        const auto tail=at+length;
        if (const auto *zero=static_cast<const std::uint8_t *>(std::memchr(data.data()+tail,0,end-tail)))
            end=static_cast<std::size_t>(zero-data.data());
    }
    std::string text;
    text.reserve(end-pos);
    auto append = [&](std::uint32_t cp) {
        if (cp<32 || (cp>=0x7f && cp<0xa0) || (cp>=0x2028 && cp<=0x202e) || (cp>=0x2066 && cp<=0x2069))
            text.push_back('.');
        else if (cp<0x80) text.push_back(static_cast<char>(cp));
        else {
            const unsigned n=cp<0x800 ? 2 : cp<0x10000 ? 3 : 4;
            text.push_back(static_cast<char>((0xffu<<(8-n)) | (cp>>(6*(n-1)))));
            for (unsigned i=n-1;i>0;--i)
                text.push_back(static_cast<char>(0x80|((cp>>(6*(i-1)))&63)));
        }
    };
    const bool strict=encoding=="utf8-preview";
    bool non_ascii=false;
    if (strict && pos && at-pos==radius)
        while (pos<at && (data[pos]&0xc0)==0x80) ++pos;
    while (pos<end) {
        if (wide) {
            if (end-pos<2) break;
            auto unit = [&](std::size_t p) { return unsigned(data[p]) | (unsigned(data[p+1])<<8); };
            unsigned cp=unit(pos);
            pos+=2;
            if (cp>=0xd800 && cp<0xe000) {
                const auto low = end-pos>=2 ? unit(pos) : 0u;
                if (cp<0xdc00 && low>=0xdc00 && low<0xe000) {
                    cp=0x10000+((cp-0xd800)<<10)+(low-0xdc00);
                    pos+=2;
                } else cp='.';
            }
            append(cp);
        } else {
            const auto lead=data[pos++];
            if (lead<128) {
                if (strict && ((lead<32 && lead!=9 && lead!=10 && lead!=13) || lead==127)) return {};
                append(lead); continue;
            }
            const unsigned n=lead<0xc2 || lead>0xf4 ? 0 : lead<0xe0 ? 2 : lead<0xf0 ? 3 : 4;
            if (!n || end-pos<n-1) {
                if (strict) {
                    if (n && end<data.size() && end-at-length==radius) break;
                    return {};
                }
                text.push_back('.'); continue;
            }
            unsigned cp=lead & (0x7f>>n), i=0;
            while (i<n-1 && (data[pos+i]&0xc0)==0x80) {
                cp=(cp<<6)|(data[pos+i]&63);
                ++i;
            }
            if (i!=n-1 || (n==3 && cp<0x800) || (n==4 && cp<0x10000) ||
                (cp>=0xd800 && cp<0xe000) || cp>0x10ffff) {
                if (strict) return {};
                text.push_back('.'); continue;
            }
            non_ascii=true;
            pos+=i;
            append(cp);
        }
    }
    if (strict && !non_ascii) return {};
    return text;
}
struct Candidate {
    std::filesystem::path path;
    int rank;
    std::uintmax_t size;
    bool size_known;
    std::string order_key;
};
void record_unreadable(SearchStats &stats, const std::filesystem::path &path) {
    if (!stats.unreadable++) stats.first_unreadable = path;
}
bool link_or_reparse(const std::filesystem::path &p) {
    std::error_code ec;
    auto st = std::filesystem::symlink_status(p, ec);
    if (!ec && st.type() == std::filesystem::file_type::symlink) return true;
#ifdef _WIN32
    auto a = GetFileAttributesW(p.c_str());
    if (a != INVALID_FILE_ATTRIBUTES && (a & FILE_ATTRIBUTE_REPARSE_POINT)) return true;
#endif
    return false;
}
void add_candidate(std::vector<Candidate> &files, const std::filesystem::path &p) {
    std::error_code ec;
    auto sz = std::filesystem::file_size(p, ec);
    files.push_back({p, priority(p), ec ? 0 : sz, !ec, path_utf8(p)});
}
void collect_candidates(const std::filesystem::path &root, const SearchOptions &options, std::vector<Candidate> &files,
                        SearchStats &stats) {
    const auto cache_root = native::cache_root();
    auto cache_directory = [&](const std::filesystem::path &path) {
        if (cache_root.empty()) return false;
        const auto name = lower(path_utf8(path.filename()));
        if (name != "dfa-xrefs-v1") return false;
        const auto target=cache_root/name;
        std::error_code ec;
        if (path==target || std::filesystem::equivalent(path,target,ec)) return true;
        // A volume without stable file IDs may not establish equivalence
        // even for the same directory reached by relative and absolute paths.
        const auto here=std::filesystem::canonical(path,ec);
        if (ec) return false;
        const auto configured=std::filesystem::canonical(target,ec);
        return !ec && here==configured;
    };
    using Directory = std::pair<std::filesystem::path, std::uint32_t>;
    std::vector<Directory> pending{{root, 0}};
    while (!pending.empty()) {
        auto [dir, depth] = std::move(pending.back());
        pending.pop_back();
        auto descend = [&](const std::filesystem::path &path) {
            if (options.recursive && depth < options.max_depth && !cache_directory(path))
                pending.emplace_back(path, depth + 1);
        };
#ifdef _WIN32
        WIN32_FIND_DATAW entry{};
        struct FindHandle {
            HANDLE value;
            ~FindHandle() {
                if (value != INVALID_HANDLE_VALUE) FindClose(value);
            }
        } handle{FindFirstFileExW((dir / L"*").c_str(), FindExInfoBasic, &entry, FindExSearchNameMatch, nullptr, 0)};
        if (handle.value == INVALID_HANDLE_VALUE) {
            if (GetLastError() != ERROR_FILE_NOT_FOUND) record_unreadable(stats, dir);
            continue;
        }
        do {
            const std::wstring_view name(entry.cFileName);
            if (name == L"." || name == L".." || (entry.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)) continue;
            const auto path = dir / entry.cFileName;
            if (entry.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)
                descend(path);
            else if (!(entry.dwFileAttributes & FILE_ATTRIBUTE_DEVICE)) {
                const auto length = (std::uint64_t(entry.nFileSizeHigh) << 32) | entry.nFileSizeLow;
                files.push_back({path, priority(path), length, true, path_utf8(path)});
            }
        } while (FindNextFileW(handle.value, &entry));
        if (GetLastError() != ERROR_NO_MORE_FILES) record_unreadable(stats, dir);
#else
        std::error_code ec;
        for (std::filesystem::directory_iterator it(dir, ec), end; it != end && !ec; it.increment(ec)) {
            std::error_code status_error;
            const auto status = it->symlink_status(status_error);
            if (status_error)
                record_unreadable(stats, it->path());
            else if (std::filesystem::is_directory(status))
                descend(it->path());
            else if (std::filesystem::is_regular_file(status))
                add_candidate(files, it->path());
        }
        if (ec) record_unreadable(stats, dir);
#endif
    }
}

struct Term {
    search_detail::Pattern pattern;
    std::string_view text, encoding;
};

class SearchPlan {
  public:
    std::vector<Term> terms;
    // Directory searches share one uploaded pattern table across their files.
    std::optional<search_detail::GpuPatterns> gpu_patterns;
    std::optional<search_detail::ParallelSearch> workers;
    std::vector<search_detail::GpuPatterns::Hit> gpu_hits;
    bool gpu_failed = false;
    std::size_t max_size = 0, prefix = 0;
    bool matches_zeroes = false;
    std::vector<std::uint8_t> shift;
    std::optional<search_detail::ManyPatterns> many;
#if defined(DFA_SEARCH_TARGET_AVX2)
    std::optional<search_detail::GramFilter> filter;
    std::optional<search_detail::PrefixFilter> head_filter;
    std::array<search_detail::SearchAnchors,2> breaks{};
    unsigned break_count=0;

    // When a batch shares a repeating header, the differing byte can occur
    // at a different offset in every term. The pair a common period apart
    // has to occur somewhere, even in files interspersed with varying IDs.
    void collect_breaks() {
        unsigned count=0;
        // Prefer the wide period. A narrow pair two bytes apart may match
        // two adjacent UTF-16 letters even on an unchanged record.
        std::size_t gap=0;
        for (const auto &term:terms) {
            const auto period=term.pattern.repeat_period();
            if (!period) return;
            gap=std::max(gap,period);
        }
        for (const auto &term:terms) {
            const auto &p=term.pattern;
            const auto at=p.anchor_offset();
            if (at<gap || gap%p.repeat_period()) return;
            const auto a=p.keys()[at-gap], b=p.keys()[at];
            if (std::any_of(breaks.begin(),breaks.begin()+count,[&](auto pair){
                return pair.offset==gap && pair.first==a && pair.second==b;
            })) continue;
            if (count==breaks.size()) return;
            breaks[count++]={gap,a,b};
        }
        break_count=count;
    }
    bool excludes_batch(std::span<const std::uint8_t> data) const {
        for (unsigned i=0;i<break_count;++i) {
            const auto [gap,a,b]=breaks[i];
            if (data.size()<=gap) continue;
            const auto stop=data.size()-gap;
            std::size_t pos=0;
            if (search_detail::avx2_candidates(data.data(),pos,stop,gap,a,b,ignore_case)) return false;
            for (;pos<stop;++pos)
                if (key(data[pos])==a && key(data[pos+gap])==b) return false;
        }
        return break_count!=0;
    }
#endif
    bool ignore_case;
    std::vector<const search_detail::Pattern *> patterns() const {
        std::vector<const search_detail::Pattern *> result;
        result.reserve(terms.size());
        for (const auto &term:terms) result.push_back(&term.pattern);
        return result;
    }
    explicit SearchPlan(const SearchOptions &o) : ignore_case(o.ignore_case) {
        std::unordered_set<std::string_view> seen;
        auto add = [&](std::string_view word) {
            if (word.empty() || !seen.insert(word).second)
                return;
            const bool ascii = std::all_of(word.begin(), word.end(), [](unsigned char c) { return c < 128; });
            for (bool wide : {false, true}) {
                search_detail::Pattern pattern(word, ignore_case, wide);
                if (!pattern.size())
                    continue;
                matches_zeroes |= std::all_of(pattern.keys().begin(), pattern.keys().end(), [](auto c) { return c == 0; });
                max_size = std::max(max_size, pattern.size());
                terms.push_back({std::move(pattern), word, wide ? "utf16le" : ascii ? "ascii" : "utf8"});
            }
        };
        add(o.needle);
        for (const auto &text : o.extra_needles)
            add(text);
        if (terms.size() < 16)
            return;
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (search_detail::has_search_avx2()) collect_breaks();
#endif
        many.emplace(patterns());
        prefix=many->prefix;
        shift.assign(65536, static_cast<std::uint8_t>(prefix - 1));
        // Wu-Manber two-byte shifts. A zero shift selects terms sharing this
        // prefix suffix; only those need a full, encoding-aware comparison.
        for (const auto &term:terms) {
            auto bytes = term.pattern.keys();
            if (bytes.size()==1) {
                std::fill_n(shift.begin()+unsigned(bytes[0])*256,256,0);
                continue;
            }
            for (std::size_t j = 1; j < prefix; ++j) {
                const auto gram = (unsigned(bytes[j - 1]) << 8) | bytes[j];
                shift[gram] = std::min(shift[gram], static_cast<std::uint8_t>(prefix - 1 - j));
            }
        }
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (search_detail::has_search_avx2() && terms.size()<=256 &&
            (many->groups.size()>33 || (prefix<4 && terms.size()>=32))) {
            head_filter=search_detail::pattern_filter(patterns(),ignore_case);
        } else if (search_detail::has_search_avx2() && many->groups.size() <= 33) {
            filter.emplace();
            unsigned index = 0;
            auto mark = [&](unsigned byte, auto &low, auto &high,unsigned bit) {
                low[byte & 15] |= bit;
                high[byte >> 4] |= bit;
                if (ignore_case && byte >= 'a' && byte <= 'z')
                    high[(byte - 32) >> 4] |= bit;
            };
            for (unsigned gram=0;gram<many->primary.size();++gram) {
                if (!many->primary[gram]) continue;
                const auto bit=1u<<(index++ % (many->singles ? 7 : 8));
                mark(gram>>8,filter->a_low,filter->a_high,bit);
                mark(gram&255,filter->b_low,filter->b_high,bit);
            }
            if (many->singles) {
                for (unsigned byte=0;byte<256;++byte) {
                    const auto range=many->ranges[byte];
                    if (range.begin!=range.end) mark(byte,filter->a_low,filter->a_high,128);
                }
                for (auto &x:filter->b_low) x|=128;
                for (auto &x:filter->b_high) x|=128;
            }
        }
#endif
    }
    unsigned key(std::uint8_t c) const { return ignore_case && c >= 'A' && c <= 'Z' ? c + 32u : c; }
};

struct FileSearch {
    const std::filesystem::path &path;
    const SearchOptions &options;
    SearchPlan &plan;
    SearchStats &stats;
    std::vector<std::size_t> next;
    std::string hit_prefix;
    search_detail::SearchLaunch launch;
    const search_detail::SearchSelection *captured=nullptr;
    FileSearch(const std::filesystem::path &source, const SearchOptions &opt, SearchPlan &patterns, SearchStats &result)
        : path(source), options(opt), plan(patterns), stats(result), next(patterns.terms.size()) {}

    // Merge the per-pattern matches in file order, including when a limit
    // stops the search before a second pass over the block.
    using Match = std::pair<std::size_t,std::size_t>;
    std::vector<Match> pending{};
#ifndef _WIN32
    std::optional<MappedFile::Ranges> sparse_extents;
#endif

    // The hit formatter borrows the existing mapping throughout a file.
    // A negative stream search needs no extra mapping or image parser.
    std::optional<MappedFile> mapped;
    std::optional<native::Image> layout;
    std::optional<search_detail::HitLocations> locations;
    std::string row;

    const MappedFile &file_view() {
        return mapped ? *mapped : mapped.emplace(path);
    }
    void prepare_locations() {
        if (!layout) {
            const auto &file=file_view();
            if (!file.valid()) return;
            const auto bytes=file.bytes();
            if (!(bytes.size()>=2 && bytes[0]=='M' && bytes[1]=='Z') &&
                !native::elf_magic(bytes) && !native::macho_magic(bytes)) return;
            layout.emplace(bytes);
        }
        if (layout->pe.valid || layout->dump) locations.emplace(*layout,captured!=nullptr);
    }
    void append_location(std::uint64_t offset,std::size_t position,const Term &term) {
        const auto loc=locations->find(offset,term.pattern.size(),
            captured ? std::optional{static_cast<std::uint32_t>(position)} : std::nullopt);
        if (options.json_lines) {
            row+=",\"at\":\"";
            if (!loc) row+="off:0x";
            else if (layout->dump) row+="rva:0x";
            else row+=term.encoding=="utf16le" ? "wstr:0x" : "str:0x";
            append_number(row,loc && layout->dump ? loc->rva : offset,16);
            row+='"';
            if (!loc) return;
            row+=",\"rva\":";
            append_number(row,loc->rva);
            row+=",\"va\":\"0x";
            append_number(row,loc->va,16);
            row+='"';
            if (!loc->name.empty()) {
                row+=loc->segment ? ",\"segment\":\"" : ",\"section\":\"";
                append_escaped(row,loc->name);
                row+='"';
            }
        } else if (!loc) row+=options.chinese_labels ? "  仅文件" : "  file-only";
        else {
            row+="  rva=0x";
            append_number(row,loc->rva,16);
            row+="  va=0x";
            append_number(row,loc->va,16);
            if (!loc->name.empty()) {
                row+=loc->segment ? "  segment=" : "  section=";
                row+=loc->name;
            }
        }
    }

    void hit(std::size_t k, std::span<const std::uint8_t> bytes, std::size_t base, std::size_t pos) {
        const auto &term = plan.terms[k];
        const auto label = [&](const char *en, const char *zh) { return options.chinese_labels ? zh : en; };
        if (hit_prefix.empty()) {
            prepare_locations();
            const auto name=path_utf8(path);
            if (options.json_lines) {
                hit_prefix="{\"file\":\"";
                append_escaped(hit_prefix,name);
                hit_prefix+="\",\"offset\":";
            } else hit_prefix=label("[HIT] ","[命中] ")+name+label("  off=0x","  偏移=0x");
        }
        std::string multilingual;
        const auto ctx=search_context(bytes,pos,term.pattern.size(),options.context,term.encoding,&multilingual);
        const auto offset=captured ? captured->offset(base+pos) : base+pos;
        row=hit_prefix;
        append_number(row,offset,options.json_lines ? 10 : 16);
        if (locations) append_location(offset,base+pos,term);
        if (options.json_lines) {
            row+=",\"encoding\":\"";
            row+=term.encoding;
            row+="\",\"needle\":\"";
            append_escaped(row,term.text);
            row+="\",\"context\":\"";
            append_escaped(row,ctx);
            if (!multilingual.empty()) {
                row+="\",\"text_context\":\"";
                append_escaped(row,multilingual);
            }
            row+="\"}\n";
        } else {
            row+="  ";
            row+=term.encoding;
            if (!options.extra_needles.empty()) {
                row+=label("  needle=\"","  搜索词=\"");
                append_escaped(row,term.text);
                row+='"';
            }
            row+="  ";
            row+=multilingual.empty()?ctx:multilingual;
            row+='\n';
        }
        std::cout.write(row.data(),static_cast<std::streamsize>(row.size()));
        ++stats.matches;
        if (stats.matches == 1)
            std::cout.flush();
        stats.limit_reached = options.max_matches && stats.matches >= options.max_matches;
        next[k] = base + pos + term.pattern.size();
    }

    static constexpr std::size_t block_size = 256 * 1024;

    template<class Visit>
    bool visit_many(std::span<const std::uint8_t> bytes,std::size_t begin,std::size_t stop,Visit visit) const {
        const auto &many=*plan.many;
        const auto last=std::min(stop,bytes.size()>=plan.prefix ? bytes.size()-plan.prefix+1 : 0);
        const auto *tails=bytes.data()+std::min(bytes.size(),plan.prefix-2);
        auto gram_at = [&](std::size_t pos) { return (plan.key(tails[pos]) << 8) | plan.key(tails[pos + 1]); };
        auto verify = [&](std::size_t pos, unsigned gram) {
            auto longs=many.list(many.candidates(gram,bytes.data()+pos,bytes.size()-pos,
                                                [&](auto c){return plan.key(c);}));
            auto shorts=many.singles ? many.list(many.ranges[gram>>8]) : decltype(longs){};
            // Preserve input keyword order when several lengths match at the same start.
            while (!longs.empty() || !shorts.empty()) {
                auto &take=shorts.empty() || (!longs.empty() && longs.front()<shorts.front()) ? longs : shorts;
                const auto k=take.front();
                take=take.subspan(1);
                const auto &pattern = plan.terms[k].pattern;
                if (pattern.size() <= bytes.size() - pos &&
                    pattern.anchor_matches(bytes.data() + pos) && pattern.matches(bytes.data() + pos) &&
                    visit(k, pos)) return true;
            }
            return false;
        };
        auto pos = begin;
#if defined(DFA_SEARCH_TARGET_AVX2)
        if ((plan.filter || plan.head_filter) && pos<last) {
            // The scalar tail handles the last one to three starts when
            // fewer than four bytes are available for a prefix probe.
            const auto heads=bytes.size()>=4 ? bytes.size()-3 : 0;
            const auto finish=plan.head_filter ? std::min(last,heads) : last;
            const auto candidates=[&] {
                if (plan.head_filter) return search_detail::avx2_prefix_candidates(bytes.data(),pos,finish,*plan.head_filter);
                return search_detail::avx2_gram_candidates(tails,pos,finish,*plan.filter);
            };
            while (pos<finish) {
                auto mask=candidates();
                if (!mask) break;
                if (std::popcount(mask) >= 8)
                    break; // Dense candidates favor the scalar shift table for this block.
                while (mask) {
                    const auto candidate = pos + std::countr_zero(mask);
                    const auto gram = gram_at(candidate);
                    if (!plan.shift[gram] && verify(candidate, gram))
                        return true;
                    mask &= mask - 1;
                }
                pos += 32;
            }
        }
#endif
        while (pos < last) {
            const auto gram = gram_at(pos);
            if (const auto jump = plan.shift[gram]) {
                pos += jump;
            } else {
                if (verify(pos, gram))
                    return true;
                ++pos;
            }
        }
        if (many.singles && stop==bytes.size() && begin<stop && last<stop &&
            verify(stop-1,plan.key(bytes.back())<<8)) return true;
        return false;
    }

    // Probe independently of earlier terms' suppression cursors. A worker
    // may find an overlapping occurrence. Only the ordered pass commits it.
    std::size_t first_many(std::span<const std::uint8_t> bytes,std::size_t begin,std::size_t stop) const {
        auto first=stop;
        if (plan.terms.size()==2) {
            const std::array<std::size_t,2> cursors{};
            search_detail::visit_pair(bytes,0,begin,stop,{&plan.terms[0].pattern,&plan.terms[1].pattern},
                cursors,plan.ignore_case,[&](unsigned,std::size_t pos){first=pos;return true;});
        } else if (!plan.shift.empty()) {
            visit_many(bytes,begin,stop,[&](auto,auto pos){ first=pos; return true; });
        } else {
            for (const auto &term:plan.terms) {
                if (first==begin) break;
                first=std::min(first,term.pattern.find(bytes,begin,first));
            }
        }
        return first;
    }

    void cpu_window(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t begin, std::size_t end) {
        while (begin < end) {
            const auto stop = begin + std::min(block_size, end - begin);
            if (plan.terms.size() == 2) {
                if (search_detail::visit_pair(bytes, base, begin, stop, {&plan.terms[0].pattern, &plan.terms[1].pattern},
                                              std::span(next).first<2>(), plan.ignore_case,
                                              [&](unsigned k, std::size_t pos) {
                                                  hit(k, bytes, base, pos);
                                                  return stats.limit_reached;
                                              }))
                    return;
            } else if (!plan.shift.empty()) {
                if (visit_many(bytes,begin,stop,[&](auto k,auto pos) {
                    if (base+pos>=next[k]) hit(k,bytes,base,pos);
                    return stats.limit_reached;
                })) return;
            } else {
                pending.clear();
                auto find_next = [&](std::size_t k,std::size_t from) {
                    const auto pos=plan.terms[k].pattern.find(bytes,from,stop);
                    if (pos!=std::string::npos) pending.emplace_back(pos,k);
                };
                for (std::size_t k=0;k<plan.terms.size();++k)
                    find_next(k,std::max(base+begin,next[k])-base);
                const auto later=std::greater<Match>{};
                std::make_heap(pending.begin(),pending.end(),later);
                while (!pending.empty()) {
                    std::pop_heap(pending.begin(),pending.end(),later);
                    const auto [pos,k]=pending.back();
                    pending.pop_back();
                    hit(k,bytes,base,pos);
                    if (stats.limit_reached) return;
                    const auto previous=pending.size();
                    find_next(k,pos+plan.terms[k].pattern.size());
                    if (pending.size()!=previous) std::push_heap(pending.begin(),pending.end(),later);
                }
            }
            begin = stop;
        }
    }

    bool indexed(std::size_t length) {
#ifdef _WIN32
        const auto attrs=GetFileAttributesW(path.c_str());
        if (attrs != INVALID_FILE_ATTRIBUTES && (attrs & FILE_ATTRIBUTE_SPARSE_FILE))
            return false; // Allocated extents already give a cheaper, exact filter.
#endif
        search_detail::BlockIndex index(path, length);
        if (!index.cacheable()) return false;
        const bool loaded = index.load();
        if (!loaded && !options.build_index) return false;
        std::vector<search_detail::BlockMask> words;
        for (const auto &term : plan.terms)
            words.push_back(index.query_mask(term.pattern));
        if (!loaded) {
#ifndef _WIN32
            // A sparse scan visits only allocated ranges. Those per-query ranges
            // cannot be saved as a complete, aligned block index for other words.
            if (!plan.matches_zeroes) {
                const auto &mapping=file_view();
                if (mapping.valid() && mapping.size() == length)
                    sparse_extents = mapping.allocated_ranges();
                if (sparse_extents)
                    return false;
            }
#endif
            search_detail::BlockMask combined;
            const auto ahead = std::max(index.prefix - 1, plan.max_size - 1 + options.context);
            const bool ok = read_windows(length, ahead, [&](auto bytes, std::size_t base, std::size_t first, std::size_t last) {
                auto match_begin = first;
                while (first < last) {
                    const auto end = first + std::min(block_size, last-first);
                    const auto overlap = std::min(index.prefix-1, bytes.size()-end);
                    const auto mask = search_detail::file_block_mask(bytes.subspan(first, end-first+overlap), end-first);
                    if (!mask.includes_any(words)) {
                        if (match_begin < first) window(bytes, base, match_begin, first);
                        if (stats.limit_reached) return;
                        launch.skip(end-first);
                        match_begin = end;
                    }
                    for (std::size_t j=0; j<combined.bits.size(); ++j)
                        combined.bits[j] |= mask.bits[j];
                    for (std::size_t j=0; j<combined.grams.size(); ++j)
                        combined.grams[j] |= mask.grams[j];
                    if ((base+end)%index.step == 0 || base+end == length) {
                        index.append(combined, static_cast<std::uint32_t>(1+(base+end-1)/index.step));
                        combined = {};
                    }
                    first = end;
                }
                if (match_begin < last) window(bytes, base, match_begin, last);
            });
            if (ok && !stats.limit_reached) index.save();
            return ok;
        }
        const auto selection = index.select(words, 0, length);
        if (!selection) return false;
        const auto &[ranges, selected] = *selection;
        if (ranges.empty()) return true;
        launch=search_detail::SearchLaunch(selected);
        if (selected >= (8u<<20) && selected/ranges.size() >= (1u<<20))
            return read_windows(length, plan.max_size-1+options.context,
                                [&](auto bytes, auto base, auto begin, auto end){ window(bytes, base, begin, end); }, &ranges);
        const auto &source=file_view();
        if (!source.valid() || source.size()!=length) return false;
        for (const auto &[lo, hi] : ranges) {
            window(source.bytes(), 0, lo, hi);
            if (stats.limit_reached) break;
        }
        return true;
    }

    using ByteRanges = std::vector<std::pair<std::size_t,std::size_t>>;
    static constexpr std::size_t cpu_window_size = 1u << 20;
    static constexpr std::size_t gpu_window_size = 4u << 20;

    // The foreground owns the first interval, on either device. Workers
    // prove empty blocks or locate the earliest possible ordered restart.
    template<class Foreground,class Commit>
    void parallel_blocks(std::span<const std::uint8_t> bytes,std::size_t split,
                         std::size_t end,Foreground foreground,Commit commit) {
        if (!plan.workers) plan.workers.emplace();
        std::array<std::size_t,gpu_window_size/block_size> first;
        const auto blocks=1+(end-split-1)/block_size;
        auto finish=[&](auto lo){return lo+std::min(block_size,end-lo);};
        plan.workers->each_index(blocks,[&](std::size_t i) noexcept {
            const auto lo=split+i*block_size;
            first[i]=first_many(bytes,lo,finish(lo));
        },foreground);
        for (std::size_t i=0;i<blocks && !stats.limit_reached;++i) {
            const auto stop=finish(split+i*block_size);
            if (first[i]<stop) commit(first[i],stop);
        }
    }

    template<class Foreground>
    void parallel_many(std::span<const std::uint8_t> bytes,std::size_t base,std::size_t split,
                       std::size_t end,Foreground foreground) {
        parallel_blocks(bytes,split,end,foreground,[&](auto lo,auto hi) {
            cpu_window(bytes,base,lo,hi);
        });
    }

    template<class Work>
    bool gpu_dispatch(std::size_t count,Work work) {
        if (options.gpu==GpuMode::Off || plan.gpu_failed) return false;
        try {
            if (!plan.gpu_patterns) {
                // A capped single-term lookup often finishes with a handful
                // of CPU hits. Larger batches can open OpenCL while the host
                // consumes its input. A ready queue is available to either.
                const auto wave = search_detail::ParallelSearch::window_size;
                const bool full_search = plan.terms.size() > 2 || options.build_index || !options.max_matches;
                const bool bulk = options.gpu==GpuMode::Auto && launch.offer(count,full_search ? cpu_window_size : wave);
                if (auto *d = gpu::Device::poll(options.gpu, bulk)) {
                    auto terms=plan.patterns();
                    if (terms.size()>2 && !plan.many) plan.many.emplace(terms);
                    plan.gpu_patterns.emplace(*d,terms,options.ignore_case,plan.many ? &*plan.many : nullptr);
                } else {
                    return false;
                }
            }
            return work();
        } catch (const std::runtime_error &) {
            if (options.gpu == GpuMode::On)
                throw;
            plan.gpu_failed = true;
            plan.gpu_patterns.reset();
        } catch (const std::length_error &) {
            // A pattern table larger than the kernel's address width stays on the CPU.
            plan.gpu_failed = true;
            plan.gpu_patterns.reset();
        }
        return false;
    }

    // A shared prefix can select every term at almost every offset.
    // If the entire input (including overlap) repeats, a first match
    // must also occur within one period. Ignore pagination here: a real
    // match hands the original interval back to the ordered scanner.
    bool excludes_repeated(std::span<const std::uint8_t> bytes,std::size_t begin,std::size_t end) const {
        if (plan.terms.size()<=2 || plan.max_size>gpu_window_size) return false;
        const auto data=bytes.subspan(begin,end-begin+std::min(plan.max_size-1,bytes.size()-end));
#if defined(DFA_SEARCH_TARGET_AVX2)
        if (plan.excludes_batch(data)) return true;
#endif
        const auto period=search_detail::verified_period(data);
        return period && std::none_of(plan.terms.begin(),plan.terms.end(),[&](const auto &term) {
            return term.pattern.find(data,0,period)!=std::string_view::npos;
        });
    }

    void window(std::span<const std::uint8_t> bytes, std::size_t base, std::size_t begin, std::size_t end) {
        while (begin<end) {
            const auto stop=begin+std::min(end-begin,gpu_window_size);
            if (!excludes_repeated(bytes,begin,stop)) break;
            launch.skip(stop-begin);
            begin=stop;
        }
        if (begin==end) return;
        if (gpu_dispatch(end-begin,[&] {
            while (begin < end) {
                const auto length = std::min(gpu_window_size, end - begin);
                const auto stop = begin + length;
                // A single word is cheap to check on the host. For batches
                // keep most bytes in one upload while workers check the tail.
                const auto prefix_size=std::min(length,block_size);
                const auto tail=std::min(length-prefix_size,(search_detail::search_workers()-1)/2*block_size);
                const auto split=plan.terms.size()==2 ? begin+prefix_size : stop-tail;
                auto prefix = [&] {
                    const auto extra = std::min(plan.max_size - 1, bytes.size() - split);
                    if (!plan.gpu_patterns->scan(bytes.subspan(begin, split - begin + extra), split - begin, plan.gpu_hits)) {
                        cpu_window(bytes, base, begin, split);
                    } else {
                        for (auto [offset, k] : plan.gpu_hits) {
                            const auto pos = begin + offset;
                            if (base + pos >= next[k]) hit(k, bytes, base, pos);
                            if (stats.limit_reached) break;
                        }
                    }
                    return stats.limit_reached;
                };
                if (split == stop) {
                    prefix();
                } else if (plan.terms.size()!=2) {
                    parallel_many(bytes,base,split,stop,prefix);
                } else {
                    if (!plan.workers) plan.workers.emplace();
                    const auto first = plan.workers->first(bytes, base, split, stop,
                        {&plan.terms[0].pattern, &plan.terms[1].pattern}, std::span(next).first<2>(),
                        plan.ignore_case, prefix);
                    if (!stats.limit_reached) cpu_window(bytes, base, first, stop);
                }
                if (stats.limit_reached)
                    return true;
                begin = stop;
            }
            return true;
        })) return;
        while (begin<end && !stats.limit_reached) {
            const auto stop=begin+std::min(end-begin,gpu_window_size);
            if (plan.terms.size()==2 || stop-begin<=block_size || search_detail::search_workers()==1)
                cpu_window(bytes,base,begin,stop);
            else {
                const auto split=begin+block_size;
                parallel_many(bytes,base,split,stop,[&] {
                    cpu_window(bytes,base,begin,split);
                    return stats.limit_reached;
                });
            }
            begin=stop;
        }
    }

    // Probe the first page locally. Wide scans of an explicitly mapped
    // interval can then claim starts in parallel without reading outside
    // the selection for either a match or its surrounding text.
    void mapped_window(std::span<const std::uint8_t> bytes,std::size_t base,std::size_t lo,std::size_t hi) {
        if (plan.terms.size()!=2 || options.gpu==GpuMode::On || hi-lo<gpu_window_size ||
            search_detail::search_workers()==1) {
            window(bytes,base,lo,hi);
            return;
        }
        cpu_window(bytes,base,lo,lo+cpu_window_size);
        lo+=cpu_window_size;
        if (stats.limit_reached) return;
        while (lo<hi && !stats.limit_reached) {
            const auto end=lo+std::min(hi-lo,gpu_window_size);
            parallel_many(bytes,base,lo,end,[]{return false;});
            lo=end;
        }
    }

    // Keep one sequential read in flight on the already-open file. A
    // large selection need not fault every page into this process.
    template<class Visit>
    bool selected_pipeline(const MappedFile &source,std::size_t offset,std::size_t length,
                           std::size_t &done,Visit visit) {
        const auto ahead=plan.max_size-1+options.context;
        if (length<search_detail::ParallelSearch::window_size || ahead>cpu_window_size ||
            options.context>block_size) return false;
        std::size_t at=offset;
        auto read=[&](std::uint8_t *out,std::size_t n) {
            if (!source.read_at(at,{out,n})) return false;
            at+=n;
            return true;
        };
        auto commit=[&](auto block,std::size_t base,std::size_t first,std::size_t end) {
            visit(block,base,first,end);
            done=base+end;
        };
        return pipeline(length,ahead,read,commit);
    }

    void selected_range(std::span<const std::uint8_t> bytes,std::size_t offset,const MappedFile &source) {
        if (bytes.size()>=search_detail::BlockIndex::min_file && !plan.matches_zeroes) {
            if (auto allocated=source.allocated_ranges(offset,offset+bytes.size())) {
                const search_detail::SparseView sparse{*allocated,offset};
                ByteRanges starts;
                sparse.candidates(starts,bytes.size(),plan.max_size-1);
                set_candidates(starts);
                for (auto [lo,hi]:starts) {
                    const auto first=lo-std::min(lo,options.context);
                    const auto end=hi+std::min(plan.max_size-1+options.context,bytes.size()-hi);
                    mapped_window(sparse.read(bytes,first,end),offset+first,lo-first,hi-first);
                    if (stats.limit_reached) break;
                }
                return;
            }
        }
        std::size_t done=0;
        launch=search_detail::SearchLaunch(bytes.size());
        auto visit=[&](auto block,std::size_t base,std::size_t first,std::size_t end) {
            window(block,offset+base,first,end);
        };
        if (selected_pipeline(source,offset,bytes.size(),done,visit)) return;
        // A failed read can fall back to the mapping. Only the ordered
        // visitor advances done, so the delivered prefix is never replayed.
        mapped_window(bytes,offset,done,bytes.size());
    }

    struct PackedPart { std::size_t offset,base,size,lo,hi; };
    // Starts in the context, or matches spilling into another record, are
    // artifacts of packing. Reject them before advancing a pattern cursor.
    bool scan_packed(std::span<const std::uint8_t> bytes,std::span<const PackedPart> parts) {
        if (!gpu_dispatch(bytes.size(),[&]{return plan.gpu_patterns->scan(bytes,bytes.size(),plan.gpu_hits);}))
            return false;
        std::size_t j=0;
        for (const auto [at,k]:plan.gpu_hits) {
            while (j+1<parts.size() && at>=parts[j+1].offset) ++j;
            const auto &p=parts[j];
            const auto pos=at-p.offset;
            if (pos<p.lo || pos>=p.hi || p.base+pos<next[k] || plan.terms[k].pattern.size()>p.size-pos)
                continue;
            hit(k,bytes.subspan(p.offset,p.size),p.base,pos);
            if (stats.limit_reached) break;
        }
        return true;
    }

    // Back-to-back records can be read together even when their RVAs have
    // holes. Locate a candidate in the file stream, then clip both the
    // comparison and its context to the original isolated run. A candidate
    // crossing a gap cannot suppress a real match in the next run.
    bool ordered_capture(const search_detail::SearchSelection &view,const MappedFile &source,std::size_t length) {
        const auto offset=view.ranges.front().first;
        if (length<search_detail::ParallelSearch::window_size ||
            source.allocated_ranges(offset,offset+length)) return false;
        auto visit=[&](std::span<const std::uint8_t> bytes,std::size_t base,std::size_t first,std::size_t end) {
            stats.bytes+=end-first;
            if (excludes_repeated(bytes,first,end)) return;
            const auto start=offset+base;
            const auto commit=[&](std::size_t pos,std::size_t stop) {
                auto i=std::partition_point(view.ranges.begin(),view.ranges.end(),[&](auto r) {
                    return r.first+r.second<=start+pos;
                });
                for (;pos<stop && !stats.limit_reached;++i) {
                    const auto lo=std::max(start,i->first),hi=i->first+i->second;
                    const auto part=bytes.subspan(lo-start,std::min(hi,start+bytes.size())-lo);
                    const auto rva=view.rvas[i-view.ranges.begin()]+(lo-i->first);
                    const auto next_pos=std::min(stop,hi-start);
                    cpu_window(part,rva,start+pos-lo,start+next_pos-lo);
                    pos=next_pos;
                }
            };
            while (first<end && !stats.limit_reached) {
                const auto stop=first+std::min(end-first,gpu_window_size);
                if (stop-first<=block_size || search_detail::search_workers()==1)
                    commit(first_many(bytes,first,stop),stop);
                else
                    parallel_blocks(bytes,first,stop,[]{return false;},commit);
                first=stop;
            }
        };
        std::size_t done=0;
        if (selected_pipeline(source,offset,length,done,visit)) return true;
        if (!done) return false;
        visit(source.bytes().subspan(offset,length),0,done,length);
        return true;
    }

    void captured_windows(const search_detail::SearchSelection &view,const MappedFile &source) {
        const auto data=source.bytes();
        search_detail::CapturedWindow block;
        const auto ahead=plan.max_size-1+options.context;
        search_detail::CapturedPlan spans(view);
        launch=search_detail::SearchLaunch(spans.total);
        const bool pack=options.gpu==GpuMode::On;
        if (!pack && spans.consecutive && ordered_capture(view,source,spans.total)) return;
        const bool serial=ahead>spans.step || (!pack && search_detail::search_workers()==1) ||
            (spans.chunks.size()<16 && view.ranges.size()<=64);
        const auto matches=[&](std::span<const std::uint8_t> bytes,std::size_t starts) {
            return !excludes_repeated(bytes,0,starts) && first_many(bytes,0,starts)<starts;
        };
        // Forced GPU scans share one upload across short runs. A dense
        // output is replayed only over the original candidate starts.
        std::vector<PackedPart> parts;
        std::vector<std::uint8_t> packed;
        if (pack && !serial) packed.reserve(gpu_window_size);
        const auto flush=[&] {
            if (!parts.empty() && !scan_packed(packed,parts)) for (const auto &p:parts) {
                cpu_window(std::span(packed).subspan(p.offset,p.size),p.base,p.lo,p.hi);
                if (stats.limit_reached) break;
            }
            parts.clear();
            packed.clear();
        };
        std::uint64_t mask=UINT64_MAX;
        std::size_t left=cpu_window_size/spans.step;
        // Restore the preceding context for serial scans too. A 1 MiB
        // delivery boundary is not necessarily a break in the image.
        const auto stride=serial ? cpu_window_size/spans.step : 1;
        for (std::size_t i=0;i<spans.chunks.size() && !stats.limit_reached;i+=stride) {
            const auto &chunk=spans.chunks[i];
            const auto size=serial ? std::min(cpu_window_size,spans.total-i*spans.step) : chunk.size;
            stats.bytes+=size;
            if (!serial && !pack) {
                if (!left) {
                    mask=spans.candidates(plan.workers,view,data,plan.max_size-1,i,false,matches);
                    left=spans.batch;
                }
                const bool scan=mask&1;
                mask>>=1;
                --left;
                if (!scan) continue;
            }
            auto prefix=chunk.seek(block,view,options.context);
            auto remaining=size+prefix;
            while (remaining && !stats.limit_reached && block.read(view,data,ahead,remaining)) {
                const auto lo=std::exchange(prefix,0u);
                remaining-=block.starts;
                if (serial) {
                    window(block.bytes,block.base,lo,block.starts);
                    continue;
                }
                if (excludes_repeated(block.bytes,lo,block.starts)) continue;
                if (pack) {
                    const auto n=std::min(block.bytes.size(),block.starts+ahead);
                    if (packed.size()+n>gpu_window_size || parts.size()==4096) flush();
                    if (stats.limit_reached) return;
                    parts.push_back({packed.size(),block.base,n,lo,block.starts});
                    packed.insert(packed.end(),block.bytes.begin(),block.bytes.begin()+n);
                } else cpu_window(block.bytes,block.base,lo,block.starts);
            }
        }
        if (pack && !serial && !stats.limit_reached) flush();
    }

    bool selected(const MappedFile &source) {
        const auto data=source.bytes();
        layout.emplace(data,options.module);
        if (!options.module.empty() && !layout->dump) {
            stats.error=layout->pe.error;
            return false;
        }
        const auto view=search_detail::search_selection(*layout,options.region);
        if (!view.error.empty()) {
            stats.error=view.error;
            return false;
        }
        stats.partial|=view.partial;
        if (!view.rvas.empty()) {
            captured=&view;
            captured_windows(view,source);
            captured=nullptr;
            ++stats.files;
            return true;
        }
        for (const auto &[offset,length]:view.ranges) {
            if (length) selected_range(data.subspan(offset,length),offset,source);
            stats.bytes+=length;
            if (stats.limit_reached) break;
        }
        ++stats.files;
        return true;
    }

    bool run(std::optional<std::size_t> length, bool single=true) {
        const bool restricted=!options.region.empty() || !options.module.empty();
        if (restricted || (single && length && *length>=search_detail::BlockIndex::min_file)) {
            const auto &source=file_view();
            if (restricted) return source.valid() && selected(source);
            if (source.valid() && minidump_file(source.bytes())) return selected(source);
        }
        if (length && *length >= search_detail::BlockIndex::min_file) {
            launch=search_detail::SearchLaunch(*length);
            if (!indexed(*length) && !stream(*length)) return false;
        } else {
            const auto &source=file_view();
            if (!source.valid() || (length && *length!=source.size())) return false;
            length=source.size();
            if (single && minidump_file(source.bytes())) return selected(source);
            window(source.bytes(),0,0,*length);
        }
        ++stats.files;
        stats.bytes+=*length;
        return true;
    }

    bool stream(std::size_t length) {
        return read_windows(length, plan.max_size-1+options.context,
                            [&](auto bytes, auto base, auto begin, auto end){ window(bytes, base, begin, end); });
    }

    // Pack short ranges into one transfer, including the real lookahead and
    // context on each side. Only starts inside the original intervals count.
    void sparse_many(std::span<const std::uint8_t> bytes,const ByteRanges &starts,search_detail::SparseView sparse) {
        // sparse_windows caps the interval, term and both context sides.
        static_assert(4*block_size<=gpu_window_size);
        std::vector<PackedPart> parts;
        std::vector<std::uint8_t> buffer;
        for (std::size_t i=0;i<starts.size() && !stats.limit_reached;) {
            parts.clear();
            std::size_t used=0;
            for (;i<starts.size();++i) {
                const auto [lo,hi]=starts[i];
                const auto base=lo-std::min(lo,options.context);
                const auto end=hi+std::min(plan.max_size-1+options.context,bytes.size()-hi);
                if (end-base>gpu_window_size-used) break;
                parts.push_back({used,base,end-base,lo-base,hi-base});
                used+=end-base;
            }
            if (buffer.size()<used) buffer.resize(used);
            const auto packed=std::span(buffer).first(used);
            plan.workers->each_index(parts.size(),[&](std::size_t j) noexcept {
                const auto &p=parts[j];
                sparse.copy(bytes,p.base,packed.subspan(p.offset,p.size));
            });
#if defined(DFA_SEARCH_TARGET_AVX2)
            if (plan.excludes_batch(packed)) continue;
#endif
            if (!scan_packed(packed,parts)) {
                plan.workers->each_index(parts.size(),[&](std::size_t j) noexcept {
                    auto &p=parts[j];
                    p.lo=first_many(packed.subspan(p.offset,p.size),p.lo,p.hi);
                });
                for (const auto &p:parts) {
                    cpu_window(packed.subspan(p.offset,p.size),p.base,p.lo,p.hi);
                    if (stats.limit_reached) return;
                }
            }
        }
    }

    void set_candidates(const ByteRanges &ranges) {
        std::size_t total=0;
        for (auto [lo,hi]:ranges) total+=hi-lo;
        launch=search_detail::SearchLaunch(total);
    }

    // Use the mapping for independent reads across many short ranges. A
    // single-term search can prove a whole group empty, or resume exactly at
    // its first match. Long ranges still use the ordinary streaming reader.
    bool sparse_windows(const ByteRanges &starts, search_detail::SparseView sparse, std::size_t length) {
        if (starts.size()<=search_detail::search_workers() ||
            plan.max_size>block_size || options.context>block_size ||
            std::any_of(starts.begin(),starts.end(),[](auto r){return r.second-r.first>block_size;})) return false;
        const auto &source=file_view();
        if (!source.valid() || source.size()!=length) return false;
        const auto bytes=source.bytes();
        set_candidates(starts);
        if (!plan.workers) plan.workers.emplace();
        if (plan.terms.size()!=2) {
            sparse_many(bytes,starts,sparse);
            return true;
        }
        for (std::size_t i=0;i<starts.size() && !stats.limit_reached;) {
            const auto [lo,hi]=starts[i];
            const auto first_byte=lo-std::min(lo,options.context);
            const auto last_byte=hi+std::min(plan.max_size-1+options.context,length-hi);
            auto foreground=[&] {
                window(sparse.read(bytes,first_byte,last_byte),first_byte,lo-first_byte,hi-first_byte);
                return stats.limit_reached;
            };
            const auto tail=search_detail::ParallelSearch::following_extents(starts,i);
            if (tail.empty()) {
                foreground();
                ++i;
                continue;
            }
            // The foreground fits a single block, so it cannot recursively
            // dispatch work to this same pool.
            const auto first=plan.workers->first(bytes,0,tail.front().first,tail.back().second,
                {&plan.terms[0].pattern,&plan.terms[1].pattern}, std::span(next).first<2>(),plan.ignore_case,
                foreground,tail,sparse);
            ++i;
            while (i<starts.size() && starts[i].second<=first) ++i;
        }
        return true;
    }

    // Keep read-ahead bounded to one tile and carry the real overlap, so a
    // match at the seam has the same context as a match inside a tile.
    template<class Read,class Visit>
    bool pipeline(std::size_t length,std::size_t ahead,Read &read,Visit &visit) {
        constexpr std::size_t tile=2*cpu_window_size;
        const auto context=options.context;
        std::vector<std::uint8_t> front(tile+context+ahead),back(front.size());
        std::size_t base=0,begin=0,end=cpu_window_size,loaded=end+ahead;
        if (options.max_matches && !options.build_index) {
            // Give an early hit a chance to end the lookup before starting
            // a second read. Retain the overlap in the original buffer.
            constexpr auto probe=128u<<10;
            if (!read(front.data(),probe+ahead)) return false;
            visit(std::span<const std::uint8_t>(front.data(),probe+ahead),0,0,probe);
            if (stats.limit_reached) return true;
            begin=probe;
            if (!read(front.data()+probe+ahead,loaded-probe-ahead)) return false;
        } else if (!read(front.data(),loaded)) return false;
        search_detail::NextRead job(read);
        for (;;) {
            const auto upper=end+std::min(tile,length-end);
            const auto next_base=end-context;
            const auto kept=loaded-next_base;
            const auto total=upper+std::min(ahead,length-upper);
            if (loaded<total) job.start(back.data()+kept,total-loaded);
            visit(std::span<const std::uint8_t>(front.data(),loaded-base),base,begin-base,end-base);
            if (stats.limit_reached || end==length) return true;
            std::memcpy(back.data(),front.data()+(next_base-base),kept);
            if (loaded<total && !job.finish()) return false;
            front.swap(back);
            base=next_base;
            begin=end;
            end=upper;
            loaded=total;
        }
    }

    // Keep just the suffix needed to verify a cross-window match and print
    // both sides of its context. No overlap is read from disk twice.
    template<class Visit>
    bool read_windows(std::size_t length, std::size_t ahead, Visit visit, const ByteRanges *ranges = nullptr) {
        auto buffered=[&](auto seek,auto read,std::size_t resume,const ByteRanges *selected_ranges) {
            if (selected_ranges) set_candidates(*selected_ranges);
            std::vector<std::uint8_t> buffer;
            auto scan_range = [&](std::size_t begin, std::size_t last) {
                auto base = begin - std::min(begin, options.context);
                if (begin && !seek(base))
                    return false;
                std::size_t kept = 0;
                while (begin < last) {
                    // Feed full tiles once a queue or a worker group is active.
                    // Reuse the same input buffer and its cross-window suffix.
                    const auto step = plan.gpu_patterns || plan.workers ? gpu_window_size : cpu_window_size;
                    const auto end = begin + std::min(step, last - begin);
                    const auto wanted = end - base + std::min(ahead, length - end);
                    if (buffer.size() < wanted)
                        buffer.resize(wanted);
                    const auto missing = wanted - kept;
                    if (missing && !read(buffer.data() + kept, missing))
                        return false;
                    visit(std::span<const std::uint8_t>(buffer.data(), wanted), base, begin - base, end - base);
                    if (stats.limit_reached || end == last)
                        break;
                    const auto next_base = end - std::min(end, options.context);
                    kept = wanted - (next_base - base);
                    std::memmove(buffer.data(), buffer.data() + (next_base - base), kept);
                    base = next_base;
                    begin = end;
                }
                return true;
            };
            if (selected_ranges) {
                for (const auto &[lo, hi] : *selected_ranges) {
                    if (!scan_range(lo, hi)) return false;
                    if (stats.limit_reached) break;
                }
                return true;
            }
            return scan_range(resume,length);
        };
        std::size_t resume = 0;

#ifdef _WIN32
        if (!ranges && search_detail::exceeds_physical_memory(length) &&
            search_detail::scan_large_disk_file<block_size, gpu_window_size>(
                path, length, ahead, options.context, resume, [&](auto bytes, auto origin, auto first, auto last) {
                    visit(bytes, origin, first, last);
                    return stats.limit_reached;
                }))
            return true;
        struct Reader {
            HANDLE file;
            ~Reader() {
                if (file != INVALID_HANDLE_VALUE)
                    CloseHandle(file);
            }
        } input{CreateFileW(path.c_str(), GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr,
                            OPEN_EXISTING, FILE_FLAG_SEQUENTIAL_SCAN, nullptr)};
        BY_HANDLE_FILE_INFORMATION info{};
        if (input.file == INVALID_HANDLE_VALUE || GetFileType(input.file) != FILE_TYPE_DISK ||
            !GetFileInformationByHandle(input.file, &info) ||
            ((std::uint64_t(info.nFileSizeHigh) << 32) | info.nFileSizeLow) != length)
            return false;
        auto seek = [&](std::size_t position) {
            LARGE_INTEGER offset;
            offset.QuadPart = static_cast<LONGLONG>(position);
            return SetFilePointerEx(input.file, offset, nullptr, FILE_BEGIN) != FALSE;
        };
        auto read = [&](std::uint8_t *dest, std::size_t count) {
            DWORD received = 0;
            return count <= MAXDWORD &&
                   ReadFile(input.file, dest, static_cast<DWORD>(count), &received, nullptr) && received == count;
        };
#else
        std::ifstream input(path, std::ios::binary | std::ios::ate);
        if (!input || input.tellg() != static_cast<std::streamoff>(length))
            return false;
        input.seekg(0);
        auto seek = [&](std::size_t position) {
            return static_cast<bool>(input.seekg(static_cast<std::streamoff>(position)));
        };
        auto read = [&](std::uint8_t *dest, std::size_t count) {
            return static_cast<bool>(
                input.read(reinterpret_cast<char *>(dest), static_cast<std::streamsize>(count)));
        };
#endif
#ifdef _WIN32
        if (!plan.matches_zeroes && (info.dwFileAttributes & FILE_ATTRIBUTE_SPARSE_FILE)) {
            std::error_code ec;
            const auto absolute = std::filesystem::absolute(path, ec);
            if (!ec && GetDriveTypeW(absolute.root_path().c_str()) == DRIVE_FIXED) {
                if (auto extents = search_detail::sparse_directory(input.file, length)) {
                    const search_detail::SparseView sparse{*extents};
                    ByteRanges starts;
                    sparse.candidates(starts,length,plan.max_size-1);
                    if (!resume && !ranges && sparse_windows(starts,sparse,length)) return true;
                    if (resume) {
                        starts.erase(starts.begin(),std::partition_point(starts.begin(),starts.end(),
                            [&](auto r){return r.second<=resume;}));
                        if (!starts.empty()) starts.front().first=std::max(starts.front().first,resume);
                    }
                    return buffered(seek,read,resume,&starts);
                }
            }
        }
#endif
#ifndef _WIN32
        if (!ranges && !plan.matches_zeroes) {
            if (!sparse_extents && !options.build_index) {
                const auto &mapping=file_view();
                if (mapping.valid() && mapping.size() == length)
                    sparse_extents = mapping.allocated_ranges();
            }
            if (sparse_extents) {
                const search_detail::SparseView sparse{*sparse_extents};
                ByteRanges starts;
                sparse.candidates(starts,length,plan.max_size-1);
                if (sparse_windows(starts,sparse,length)) return true;
                return buffered(seek, read, 0, &starts);
            }
        }
#endif
        // Only continuous scans can overlap the next read without seeking.
        // Sparse spans, saved filters and direct I/O retain their own readers.
        if (!resume && !ranges && length>=search_detail::ParallelSearch::window_size &&
            ahead<=cpu_window_size && options.context<=block_size)
            return pipeline(length,ahead,read,visit);
        return buffered(seek,read,resume,ranges);
    }
};
}
SearchStats search_tree_streaming(const std::filesystem::path&root,const SearchOptions&o){
    SearchStats st;if(o.needle.empty())return st;std::vector<Candidate>files;std::error_code ec;
    if(link_or_reparse(root))return st;
    const bool single=std::filesystem::is_regular_file(root,ec);
    if(single) add_candidate(files,root);
    else if(std::filesystem::is_directory(root,ec)) {
        if (!o.region.empty() || !o.module.empty()) {
            st.error="section and module searches require one input file";
            return st;
        }
        collect_candidates(root,o,files,st);
    }
    std::sort(files.begin(),files.end(),[](const Candidate &a,const Candidate &b) {
        if (a.rank!=b.rank) return a.rank<b.rank;
        if (a.size_known!=b.size_known) return a.size_known;
        if (a.size!=b.size) return a.size<b.size;
        return a.order_key<b.order_key;
    });
    SearchPlan plan(o);
    for(const auto&f:files){
        FileSearch scan(f.path, o, plan, st);
        if ((f.size_known && f.size>std::numeric_limits<std::size_t>::max()) ||
            !scan.run(f.size_known ? std::optional{static_cast<std::size_t>(f.size)} : std::nullopt,single))
            record_unreadable(st,f.path);
        if (st.limit_reached) break;
    }
    return st;
}
}
