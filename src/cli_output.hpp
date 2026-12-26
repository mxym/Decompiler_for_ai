#pragma once
#include "dfa/zip_directory.hpp"
#include "dfa/native_query.hpp"
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdio>
#include <future>
#include <iomanip>
#include <iostream>
#include <limits>
#include <optional>
#include <string_view>
#include <unordered_set>

namespace dfa::cli {
inline void append_json_text(std::string &out,std::string_view value) {
    std::size_t start=0;
    for (std::size_t i=0;i<value.size();++i) {
        const unsigned char c=value[i];
        if (c>=0x20 && c!='\\' && c!='"') continue;
        out.append(value.substr(start,i-start));
        start=i+1;
        switch(c){
        case '\\': out += "\\\\"; break;
        case '"': out += "\\\""; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        default: {
            char buf[7];
            std::snprintf(buf,sizeof(buf),"\\u%04x",static_cast<unsigned int>(c));
            out+=buf;
        }
        }
    }
    out.append(value.substr(start));
}
inline std::string cli_json_escape(std::string_view value){
    std::string out;
    out.reserve(value.size()+8);
    append_json_text(out,value);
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

inline bool site_rows(dfa::NativeMode mode) {
    using M=dfa::NativeMode;
    return mode==M::References || mode==M::Calls || mode==M::Guards || mode==M::Handlers || mode==M::Fields;
}

// Keep every indirect call site and its exact slot. Repeat the import name
// once per page, and never shorten a row carrying other transfer evidence.
inline void compact_import_calls(std::span<dfa::NativeLine> lines) {
    std::unordered_set<std::string_view> named;
    for (auto &line:lines) {
        const std::string_view text=line.text;
        if (!text.starts_with("call [0x")) continue;
        const auto split=text.find("] ; ");
        if (split==text.npos || text.find('!',split+4)==text.npos || text.find(' ',split+4)!=text.npos) continue;
        if (!named.insert(text).second) line.text.resize(split+1);
    }
}

// Only inherit an adjacent field's complete call-site suffix on this
// page. Keep each field RVA separate, even for identical accesses.
inline void compact_field_sites(std::span<dfa::NativeLine> lines) {
    std::string_view previous;
    for (auto &line:lines) {
        const std::string_view text=line.text;
        const auto at=text.rfind(" via +0x");
        if (at==text.npos) {
            previous={};
            continue;
        }
        const auto suffix=text.substr(at);
        if (suffix==previous) {
            line.text.replace(at,suffix.size()," via prev");
            continue;
        }
        previous={};
        std::uint32_t site;
        const auto end=text.data()+text.size();
        const auto [p,ec]=std::from_chars(text.data()+at+8,end,site,16);
        if (ec!=std::errc{}) continue;
        if (p!=end) {
            if (end-p<3 || p[0]!=' ' || p[1]!='x') continue;
            unsigned count;
            const auto [last,error]=std::from_chars(p+2,end,count);
            if (error!=std::errc{} || last!=end || count<2) continue;
        }
        previous=suffix;
    }
}

inline void write_native_lines(std::span<const dfa::NativeLine> lines, bool json, bool address=false, bool comma=false) {
    if (lines.empty()) return;
    constexpr std::size_t chunk=64u<<10;
    std::string buffer;
    buffer.reserve(std::min(chunk,lines.size()*64));
    auto number=[&](std::uint32_t rva,int base) {
        char digits[10];
        buffer.append(digits,std::to_chars(digits,digits+sizeof(digits),rva,base).ptr);
    };
    for (const auto &line:lines) {
        if (json) {
            if (comma) buffer+=',';
            comma=true;
            buffer+="{\"rva\":";
            number(line.rva,10);
            if (address) {
                buffer+=",\"at\":\"0x";
                number(line.rva,16);
                buffer+='"';
            }
            buffer+=",\"text\":\"";
            append_json_text(buffer,line.text);
            buffer+="\"}";
        } else {
            buffer+="+0x";
            number(line.rva,16);
            buffer+="  ";
            buffer+=line.text;
            buffer+='\n';
        }
        if (buffer.size()>=chunk) {
            std::cout.write(buffer.data(),buffer.size());
            buffer.clear();
            if (!std::cout) return;
        }
    }
    if (!buffer.empty()) std::cout.write(buffer.data(),buffer.size());
}

inline void write_native_json(const dfa::NativeAnswer &answer, dfa::NativeMode mode, std::uint32_t limit,
                       std::uint32_t skip, bool mixed=false, std::string *prior_scope=nullptr, bool newline=true) {
    const char *end = newline ? "}\n" : "}";
    // Only the immediately preceding top-level response can supply "prev".
    // Nested function scopes belong to their own answers.
    if (prior_scope && (!answer.error.empty() || !answer.functions.empty() || mode==dfa::NativeMode::Bytes ||
                        mode==dfa::NativeMode::Search || mode==dfa::NativeMode::SearchNext))
        prior_scope->clear();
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
    if (mode == dfa::NativeMode::Bytes) {
        std::cout << "{\"bytes\":\"" << answer.byte_dump << '"';
        if (!answer.next_address.empty()) std::cout << ",\"next_address\":\"" << answer.next_address << '"';
        std::cout << end;
        return;
    }
    if (mode == dfa::NativeMode::Search || mode == dfa::NativeMode::SearchNext) {
        std::cout << "{\"hits\":[";
        for (std::size_t i = 0; i < answer.hits.size(); ++i) {
            if (i)
                std::cout << ',';
            const auto &hit = answer.hits[i];
            std::cout << "{\"offset\":" << hit.offset << ",\"encoding\":\"" << hit.encoding << '"';
            if (answer.native_hits && !prior_scope)
                std::cout << ",\"at\":\"" << (!hit.mapped ? "off:0x" : hit.encoding == "utf16le" ? "wstr:0x" : "str:0x")
                          << std::hex << hit.offset << std::dec << '"';
            std::cout << '}';
        }
        std::cout << "],\"limited\":" << (answer.limited ? "true" : "false");
        if (answer.partial_search) std::cout << ",\"partial\":true";
        std::cout << end;
        return;
    }
    std::cout << "{\"lines\":[";
    write_native_lines(answer.lines,true,mixed && !prior_scope && site_rows(mode));
    std::cout << "],\"limited\":" << (answer.limited ? "true" : "false");
    if (answer.outline_rows) std::cout << ",\"outline_rows\":" << answer.outline_rows;
    if (answer.selected_call) {
        std::cout << ",\"call\":";
        write_native_lines({&*answer.selected_call,1},true);
    }
    if (mode == dfa::NativeMode::References || answer.caller_lookup)
        std::cout << ",\"coverage\":\"" << (answer.partial_xref ? "partial" : "reachable_only") << "\"";
    if (!answer.next_address.empty())
        std::cout << ",\"next_address\":\"" << answer.next_address << '"';
    else if (answer.next_rva) {
        std::cout << ",\"next_rva\":" << *answer.next_rva;
        if (mixed)
            std::cout << ",\"next_address\":\"0x" << std::hex << *answer.next_rva << std::dec << "\"";
    }
    else if (answer.limited && (mode == dfa::NativeMode::Decompile || mode == dfa::NativeMode::Explain ||
                                mode == dfa::NativeMode::FunctionAssembly || mode == dfa::NativeMode::Ghidra ||
                                site_rows(mode) || mode == dfa::NativeMode::Branch || mode == dfa::NativeMode::Origin))
        std::cout << ",\"next_skip\":" << std::uint64_t(answer.selected_page_skip.value_or(skip)) + answer.rows_consumed(limit);
    if (answer.resume_rva)
        std::cout << ",\"resume_from\":\"0x" << std::hex << *answer.resume_rva << std::dec << '"';
    if (prior_scope && !answer.scope.empty() && answer.scope == *prior_scope)
        std::cout << ",\"scope_ref\":\"prev\"" << end;
    else {
        std::cout << ",\"scope\":\"" << cli_json_escape(answer.scope) << '"' << end;
        if (prior_scope) *prior_scope=answer.scope;
    }
}

inline bool accepts_from(dfa::NativeMode mode) {
    using M = dfa::NativeMode;
    return mode == M::Explain || mode == M::Decompile || mode == M::Branch || mode == M::Origin || mode == M::Guards;
}

inline bool pages_by_address(dfa::NativeMode mode) {
    using M = dfa::NativeMode;
    return mode == M::Assembly || mode == M::LinearAssembly || mode == M::Bytes;
}

inline std::string parse_session_row(std::string_view row, dfa::NativeRequest &request) {
    using M = dfa::NativeMode;
    if (row == "search-next") {
        request.mode = M::SearchNext;
        request.location = {};
        return {};
    }
    if (row.starts_with("search-in ") || row.starts_with("search-in\t")) {
        row.remove_prefix(10);
        const auto region = row.find_first_not_of(" \t");
        if (region != row.npos) row.remove_prefix(region);
        const auto split = row.find_first_of(" \t");
        if (split == row.npos || !split || split + 1 == row.size())
            return "expected search-in REGION TEXT";
        request.mode = M::Search;
        request.from = row.substr(0, split);
        request.location = row.substr(split + 1);
        return {};
    }
    if (row.starts_with("search ") || row.starts_with("search\t")) {
        request.mode = M::Search;
        request.location = row.substr(7);
        return {};
    }
    std::array<std::string_view,5> fields;
    unsigned n = 0;
    while (true) {
        const auto first = row.find_first_not_of(" \t");
        if (first == row.npos) break;
        if (n == fields.size()) return "too many session query fields";
        row.remove_prefix(first);
        const auto end = row.find_first_of(" \t");
        fields[n++] = row.substr(0, end);
        if (end == row.npos) break;
        row.remove_prefix(end);
    }
    if (!n) return "expected a session command";
    static constexpr std::pair<std::string_view,M> modes[] = {
        {"asm",M::Assembly},{"linear-asm",M::LinearAssembly},{"bytes",M::Bytes},
        {"function-asm",M::FunctionAssembly},{"xref",M::References},{"calls",M::Calls},{"fields",M::Fields},{"decompile",M::Decompile},
        {"explain",M::Explain},{"origin",M::Origin},{"branch",M::Branch},{"guards",M::Guards},{"handlers",M::Handlers}};
    auto it = std::find_if(std::begin(modes),std::end(modes),[&](auto item){return item.first == fields[0];});
    if (it == std::end(modes)) {
        if (fields[0] == "search") return "expected search text";
        if (fields[0] == "search-in") return "expected search-in REGION TEXT";
        if (fields[0] == "wait" || fields[0] == "next" || fields[0] == "search-next")
            return std::string(fields[0]) + " takes no arguments";
        const auto verb=fields[0];
        auto preview=std::min<std::size_t>(verb.size(),48);
        // A byte cap must not split a UTF-8 code point in the JSON reply.
        if (preview<verb.size())
            while (preview && (static_cast<unsigned char>(verb[preview])&0xc0u)==0x80u)
                --preview;
        return "unknown session command: " + std::string(verb.substr(0,preview));
    }
    if (n < 2) return "expected an address after " + std::string(fields[0]);
    request.mode = it->second;
    request.location = fields[1];
    if (request.mode==M::Calls && request.location.starts_with("direct:")) {
        request.location.remove_prefix(7);
        request.direct_calls=true;
    }
    if (n>=3) request.overview=false;
    if (request.mode!=M::Explain || n!=2 || !request.from.empty() || request.skip ||
        request.location.size()<2 || request.location.front()!='@' ||
        !std::all_of(request.location.begin()+1,request.location.end(),[](char c) {return c>='0' && c<='9';})) {
        request.direct_call_owner=0;
        request.direct_ref_target.reset();
    }
    auto number = [](std::string_view text, std::uint32_t &v) {
        auto r = std::from_chars(text.data(), text.data()+text.size(), v);
        return r.ec == std::errc{} && r.ptr == text.data()+text.size();
    };
    if (n >= 3 && (!number(fields[2],request.limit) || !request.limit || request.limit > 4096))
        return "LIMIT must be a decimal integer from 1 to 4096";
    if (n >= 4 && !number(fields[3],request.skip))
        return "SKIP must be a decimal integer from 0 to 4294967295";
    if (request.skip && pages_by_address(request.mode))
        return "use next or the next address for asm, linear-asm and bytes";
    if (n == 5) {
        if (!accepts_from(request.mode)) return "FROM requires explain, decompile, branch, origin or guards";
        request.from = fields[4];
    }
    return {};
}

struct SessionAddresses {
    struct Address { std::uint64_t n; std::string_view prefix; std::uint32_t entry=UINT32_MAX; };
    std::vector<Address> rows;
    std::vector<std::uint64_t> reader_entries;
    unsigned outline_rows = 0;
    bool first_fragment_anchor=false;
    std::uint64_t direct_call_owner = 0;
    std::optional<std::uint32_t> direct_ref_target = std::nullopt;
    bool offsets = false;
    struct Page { std::vector<std::uint64_t> numbers; bool offsets = false; };
    static constexpr std::size_t compact_history_limit=4096;
    std::array<Page,8> recent;
    std::size_t next_page = 0;

    void remember(dfa::NativeAnswer &answer, dfa::NativeMode mode,std::uint64_t selected,bool compact,std::optional<std::uint64_t> fragment) {
        rows.clear();
        direct_call_owner=answer.direct_call_owner;
        direct_ref_target=answer.direct_ref_target;
        if (!answer.reader_entries.empty()) reader_entries=std::move(answer.reader_entries);
        outline_rows=answer.outline_rows;
        first_fragment_anchor=fragment && !outline_rows && !answer.lines.empty() &&
                              answer.lines.front().rva==*fragment;
        offsets = mode == dfa::NativeMode::Search || mode == dfa::NativeMode::SearchNext;
        for (const auto &hit : answer.hits)
            rows.push_back({hit.offset, !hit.mapped ? "off:" : hit.encoding == "utf16le" ? "wstr:" : "str:"});
        for (const auto &line : answer.lines) {
            const auto entry=line.reader_entry==UINT32_MAX && selected && (selected>>32)==line.rva ?
                static_cast<std::uint32_t>(selected) : line.reader_entry;
            rows.push_back({line.rva, {},entry});
        }
        for (const auto &function : answer.functions)
            for (const auto &line : function.lines) rows.push_back({line.rva, {}});
        // Compact instruction pages expose decimal RVAs too. Remember them
        // across mode changes without retaining arbitrarily large batches.
        if ((!rows.empty() && (offsets || site_rows(mode))) ||
            (compact && (!rows.empty() || answer.selected_call) && rows.size()<=compact_history_limit)) {
            auto &page=recent[next_page++ % recent.size()];
            page.numbers.clear();
            page.offsets=offsets;
            for (const auto &row : rows) page.numbers.push_back(row.n);
            if (answer.selected_call) page.numbers.push_back(answer.selected_call->rva);
            if (compact && answer.next_rva) page.numbers.push_back(*answer.next_rva);
            if (!std::is_sorted(page.numbers.begin(),page.numbers.end()))
                std::sort(page.numbers.begin(),page.numbers.end());
        }
    }

    static std::size_t separator(std::string_view input) {
        for (std::size_t at=0;;) {
            at=input.find_first_of(",.",at);
            if (at==input.npos || input[at]==',' || input.substr(at).starts_with("..")) return at;
            ++at;
        }
    }
    std::string expand(std::string_view input, dfa::NativeMode mode, std::string &storage, std::string_view &out,
                       std::optional<std::uint64_t> *outline_fragment=nullptr,std::uint64_t *selected_reader=nullptr,
                       bool use_remembered_fragment=false) const {
        // A row reference occupies an entire address token, including the
        // endpoints of a range or elements of a comma-separated function list.
        while (!input.empty()) {
            const auto end=separator(input);
            const auto token=input.substr(0,end);
            if (token.starts_with('@') && token.size()>1 && token[1]>='0' && token[1]<='9') {
                unsigned i;
                const bool body=mode==dfa::NativeMode::Explain || mode==dfa::NativeMode::Decompile;
                const auto number=token.substr(0,body ? token.find('[') : token.npos);
                const auto r=std::from_chars(number.data()+1,number.data()+number.size(),i);
                if (r.ec!=std::errc{} || r.ptr!=number.data()+number.size() || !i || i>rows.size())
                    return "row reference outside the previous result";
                const auto &address=rows[i-1];
                if (outline_fragment && body && end==input.npos && storage.empty() && number==token &&
                    (i<=outline_rows || (use_remembered_fragment && mode==dfa::NativeMode::Explain &&
                                         i==1 && first_fragment_anchor)))
                    *outline_fragment=address.n;
                if (selected_reader && storage.empty() && address.entry!=UINT32_MAX)
                    *selected_reader=(address.n<<32)|address.entry;
                storage+=offsets && mode!=dfa::NativeMode::References && mode!=dfa::NativeMode::Assembly
                    ? "off:" : address.prefix;
                storage+="0x";
                char hex[16];
                storage.append(hex,std::to_chars(hex,hex+sizeof(hex),address.n,16).ptr);
                storage+=token.substr(number.size());
            } else storage+=token;
            if (end==input.npos) break;
            const auto length=input[end]==',' ? 1u : 2u;
            storage+=input.substr(end,length);
            input.remove_prefix(end+length);
        }
        out=storage;
        return {};
    }
    static std::string_view take_address(std::string_view &input,bool compact) {
        const auto end=separator(input);
        const auto token=input.substr(0,end);
        if (!compact || end==input.npos) input={};
        else input.remove_prefix(end+(input[end]==',' ? 1u : 2u));
        return compact ? token.substr(0,token.find('[')) : token;
    }
    static std::optional<std::uint64_t> bare_decimal(std::string_view token) {
        if (token.size()<2 || token.front()<'1' || token.front()>'9') return {};
        std::uint64_t decimal;
        const auto r=std::from_chars(token.data(),token.data()+token.size(),decimal,10);
        if (r.ec!=std::errc{} || r.ptr!=token.data()+token.size()) return {};
        return decimal;
    }
    std::string ambiguity(std::string_view input,bool compact) const {
        // Oversized batches have @N anchors but no sorted history page. For
        // a list or range, check just the requested numbers in one pass.
        // Keep input order for diagnostics and keep offsets separate from RVAs.
        std::optional<std::unordered_set<std::uint64_t>> absent;
        if (compact && !offsets && rows.size()>compact_history_limit && separator(input)!=input.npos) {
            for (auto rest=input;!rest.empty();) {
                if (const auto n=bare_decimal(take_address(rest,true))) {
                    if (!absent) absent.emplace();
                    absent->insert(*n);
                }
            }
            if (absent) for (const auto &row:rows) {
                absent->erase(row.n);
                if (absent->empty()) break;
            }
        }
        bool first=true;
        while (!input.empty()) {
            auto token=take_address(input,compact);
            const bool offset=token.starts_with("off:");
            if (offset) token.remove_prefix(4);
            const auto decimal=bare_decimal(token);
            const bool scan=first;
            first=false;
            if (!decimal) continue;
            const bool current=(!offset || offsets) && (absent ? !absent->contains(*decimal) :
                scan && std::any_of(rows.begin(),rows.end(),[&](const Address &a){return a.n==*decimal;}));
            bool file=offsets;
            if (!current) {
                const auto page=std::find_if(recent.begin(),recent.end(),[&](const Page &p) {
                    return (!offset || p.offsets) && std::binary_search(p.numbers.begin(),p.numbers.end(),*decimal);
                });
                if (page==recent.end()) continue;
                file=page->offsets;
            }
            return "ambiguous address: previous JSON "+std::string(file ? "off:dec:" : "dec:")+std::string(token)+
                   " or hexadecimal "+(offset ? "off:0x" : "0x")+std::string(token);
        }
        return {};
    }
};

struct SessionPage {
    dfa::NativeMode mode;
    std::string address, from;
    std::uint32_t limit, skip;
    std::uint64_t selected_reader=0;
    bool function_batch=false, direct_calls=false;

    static std::optional<SessionPage> after(const dfa::NativeRequest &q, const dfa::NativeAnswer &result,bool compact) {
        using M = dfa::NativeMode;
        if (!result.limited && std::none_of(result.functions.begin(), result.functions.end(),
                                             [](const auto &fn) { return fn.limited; })) return {};
        if (q.mode == M::Search || q.mode == M::SearchNext)
            return SessionPage{M::SearchNext, {}, {}, q.limit, 0};
        if (!result.next_address.empty())
            return SessionPage{q.mode, result.next_address, {}, q.limit, 0};
        if (result.next_rva) {
            char buf[8];
            const auto end = std::to_chars(buf, buf + sizeof(buf), *result.next_rva, 16).ptr;
            return SessionPage{q.mode, "0x" + std::string(buf, end), {}, q.limit, 0};
        }
        const auto count=result.rows_consumed(q.limit);
        const auto offset=result.selected_page_skip.value_or(q.skip);
        if (offset > UINT32_MAX - count) return {};
        if (result.selected_call) {
            // Continue at the selected instruction, without re-running the
            // reference query. Origin needs the same physical operand.
            auto site="dec:"+std::to_string(result.selected_call->rva);
            if (q.mode==M::Explain) site="call:"+site;
            if (q.mode==M::Origin) site.append(q.location.substr(q.location.rfind(',')));
            return SessionPage{q.mode,std::move(site),std::string(q.from),q.limit,offset+count};
        }
        if (compact && !result.functions.empty()) {
            // Carry the original spellings and order, including duplicate
            // requests. Exhausted functions have no rows to number with @N.
            std::string pending;
            for (const auto &item:result.functions) {
                if (!item.limited) continue;
                if (!pending.empty()) pending+=',';
                pending+=item.requested_address;
            }
            return SessionPage{q.mode,std::move(pending),{},q.limit,q.skip+count,0,true};
        }
        return SessionPage{q.mode,std::string(q.location),std::string(q.from),q.limit,offset+count,q.selected_reader,
                           false,q.direct_calls};
    }
};

inline dfa::NativeAnswer read_native_addresses(const dfa::SessionLookup &lookup, dfa::NativeMode mode, std::uint32_t limit,
                                         std::uint32_t skip, std::string_view from, bool compact,bool overview) {
    std::string prior_scope;
    SessionAddresses previous;
    std::optional<SessionPage> page;
    std::optional<SessionPage> background;
    std::future<dfa::NativeAnswer> pending;
    // A full address list or a literal search term still has a bounded input size.
    char row[65537];
    while (std::cout) {
        dfa::NativeAnswer result;
        std::optional<std::uint64_t> fragment_anchor;
        dfa::NativeRequest request{mode, {}, limit, skip, from,compact,overview};
        // A call-list context belongs only to the immediately next
        // command, including when that command failed or was async.
        request.direct_call_owner=previous.direct_call_owner;
        previous.direct_call_owner=0;
        request.direct_ref_target=previous.direct_ref_target;
        previous.direct_ref_target.reset();
        if (std::cin.getline(row, sizeof(row))) {
            auto size = static_cast<std::size_t>(std::cin.gcount()) - (std::cin.eof() ? 0 : 1);
            if (size && row[size - 1] == '\r')
                --size;
            request.location = std::string_view(row, size);
            std::string location, origin, filtered_reference;
            bool submit=false, collect=false;
            if (mode == dfa::NativeMode::Session) {
                const auto first=request.location.find_first_not_of(" \t");
                request.location.remove_prefix(std::min(first,request.location.size()));
                auto command=request.location;
                const auto last=command.find_last_not_of(" \t");
                if (last!=command.npos) command=command.substr(0,last+1);
                submit=(command.starts_with("xref ") || command.starts_with("xref\t")) &&
                    command.size()>1 && command.back()=='&' && (command[last-1]==' ' || command[last-1]=='\t');
                if (submit) request.location=command.substr(0,last);
                if (command=="wait") {
                    if (!pending.valid()) result.error="no pending xref";
                    else {
                        request={background->mode,background->address,background->limit,background->skip,{},compact};
                        collect=true;
                    }
                } else if (command == "next") {
                    if (page) {
                        request = {page->mode,page->address,page->limit,page->skip,page->from,compact,false,{},
                                   page->selected_reader,page->function_batch};
                        request.direct_calls=page->direct_calls;
                    } else result.error = "no next page";
                } else {
                    if (command == "search-next") request.location=command;
                    result.error=parse_session_row(request.location, request);
                    if (result.error.empty() && request.mode != dfa::NativeMode::Search &&
                        request.mode != dfa::NativeMode::SearchNext) {
                        // Apply the same address grammar and JSON-decimal
                        // ambiguity checks inside the direct-call selector.
                        const bool caller=request.selects_caller();
                        const bool call_selector=caller || ((request.mode==dfa::NativeMode::References ||
                                                  request.mode==dfa::NativeMode::Explain) &&
                                               request.location.starts_with("call:"));
                        std::string_view rank;
                        if (caller) {
                            request.location.remove_prefix(7);
                            const auto split=request.location.find(',');
                            if (split!=request.location.npos) {
                                rank=request.location.substr(split);
                                request.location=request.location.substr(0,split);
                            }
                        } else if (call_selector) request.location.remove_prefix(5);
                        if (request.location.find('@')!=request.location.npos) {
                            std::optional<std::uint64_t> fragment;
                            result.error=previous.expand(request.location,request.mode,location,request.location,&fragment,&request.selected_reader,
                                                         !request.skip && request.from.empty());
                            if (fragment && !call_selector && request.from.empty()) {
                                request.from=request.location;
                                if (!request.skip) fragment_anchor=fragment;
                            }
                            if (compact && result.error.empty()) result.error=previous.ambiguity(request.location,true);
                        } else result.error=previous.ambiguity(request.location,compact);
                        if (result.error.empty() && request.from.starts_with('@'))
                            result.error=previous.expand(request.from,dfa::NativeMode::Assembly,origin,request.from);
                        else if (compact && result.error.empty() && !request.from.empty())
                            result.error=previous.ambiguity(request.from,true);
                        if (call_selector && result.error.empty()) {
                            filtered_reference=caller ? "caller:" : "call:";
                            filtered_reference.append(request.location);
                            filtered_reference.append(rank);
                            request.location=filtered_reference;
                        }
                    }
                }
            }
            if (submit && result.error.empty()) {
                if (pending.valid()) result.error="an xref is already pending";
                else {
                    background=SessionPage{request.mode,std::string(request.location),{},request.limit,request.skip};
                    try {
                        pending=std::async(std::launch::async,[&lookup,job=*background,compact] {
                            return lookup({job.mode,job.address,job.limit,job.skip,{},compact});
                        });
                        prior_scope.clear();
                        std::cout<<"{\"pending\":\"xref\"}\n"<<std::flush;
                        continue;
                    } catch (const std::system_error &e) {
                        result.error=e.what();
                    }
                }
            }
            if (result.error.empty()) {
                if (collect) {
                    try { result=pending.get(); }
                    catch (const std::exception &e) { result.error=e.what(); }
                } else {
                    request.reader_entries=previous.reader_entries;
                    request.terse_blocks=compact;
                    result=lookup(request);
                }
                if (mode == dfa::NativeMode::Session && result.error.empty())
                    page = SessionPage::after(request, result, compact);
            }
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
        if (compact && request.mode==dfa::NativeMode::Calls) compact_import_calls(result.lines);
        if (compact && request.mode==dfa::NativeMode::Fields) compact_field_sites(result.lines);
        write_native_json(result, request.mode, request.limit, request.skip, mode==dfa::NativeMode::Session, compact ? &prior_scope : nullptr);
        if (mode == dfa::NativeMode::Session && result.error.empty()) previous.remember(result,request.mode,request.selected_reader,compact,fragment_anchor);
        std::cout.flush();
    }
    return {};
}

} // namespace dfa::cli
