#pragma once
#include "cli_protocol.hpp"
#include "cli_row_refs.hpp"
#include <unordered_set>

namespace dfa::cli {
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

// URL-safe 5-bit VLQ. Zero stands for an empty row. Other values are
// 1 + 2 * zigzag(pc - previous) + more, starting at the block RVA.
inline void append_source_map(std::string &out,const NativeSourceMap &group,
                              std::uint32_t base,SourceMap style,bool v2) {
    const bool delta=style==SourceMap::Delta;
    out+=delta ? ",\"src_delta\":\"" : ",\"src\":[";
    auto vlq=[&](std::uint64_t n) {
        constexpr char digits[]="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";
        while (n>=32) { out+=digits[32+(n&31)]; n>>=5; }
        out+=digits[n];
    };
    std::size_t at=0;
    for (std::size_t i=0;i<group.ends.size();++i) {
        const auto end=group.ends[i];
        if (!delta) out+=i ? ",[" : "[";
        else if (at==end) vlq(0);
        for (auto j=at;j<end;++j) {
            const auto ip=group.rvas[j];
            if (delta) {
                const auto gap=std::int64_t(ip)-base;
                const auto word=gap<0 ? -2*gap-1 : 2*gap;
                vlq(1+2*word+(j+1!=end));
                base=ip;
            } else {
                if (j!=at) out+=',';
                char digits[10];
                if (v2) out+="\"0x";
                out.append(digits,std::to_chars(digits,digits+sizeof(digits),ip,v2 ? 16 : 10).ptr);
                if (v2) out+='"';
            }
        }
        at=end;
        if (!delta) out+=']';
    }
    out+=delta ? '"' : ']';
}

struct HandleRange {
    std::string_view prefix;
    std::uint64_t first=0;
};

struct JsonFormat {
    bool v2=false,mixed=false,compact=false;
    SourceMap source=SourceMap::Off;
    std::string *previous_scope=nullptr;
    HandleRange handles{};
    std::string_view location{};
    std::size_t line=0;
    std::string_view path{},stage="native";
    bool pack_rows=false;
};

inline void write_native_lines(std::span<const NativeLine> lines,bool json,bool address=false,bool comma=false,
                               std::span<const NativeSourceMap> sources={},JsonFormat format={},RowRefs *packed=nullptr) {
    if (lines.empty()) return;
    constexpr std::size_t chunk=64u<<10;
    std::string buffer;
    buffer.reserve(std::min(chunk,lines.size()*64));
    auto number=[&](std::uint32_t rva,int base) {
        char digits[10];
        buffer.append(digits,std::to_chars(digits,digits+sizeof(digits),rva,base).ptr);
    };
    for (const auto &line:lines) {
        if (packed) {
            if (comma) buffer+=',';
            comma=true;
            packed->append(buffer,line);
        } else if (json) {
            if (comma) buffer+=',';
            comma=true;
            if (format.v2) buffer+="{\"at\":\"0x";
            else {
                buffer+="{\"rva\":";
                number(line.rva,10);
                if (address) buffer+=",\"at\":\"0x";
            }
            if (format.v2 || address) {
                number(line.rva,16);
                buffer+='"';
            }
            buffer+=",\"text\":\"";
            append_json_text(buffer,line.text);
            buffer+='"';
            if (format.v2 && !format.compact && !line.raw_name.empty() &&
                (line.text!=line.raw_name || line.raw_name.starts_with('_') || line.raw_name.starts_with('?'))) {
                buffer+=",\"raw_name\":\"";
                append_json_text(buffer,line.raw_name);
                buffer+='"';
            }
            if (line.has_sources && !sources.empty()) {
                append_source_map(buffer,sources.front(),line.rva,format.source,format.v2);
                sources=sources.subspan(1);
            }
            buffer+='}';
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

inline std::string_view hit_prefix(const NativeAnswer::Hit &hit) {
    if (!hit.mapped) return "off:";
    return hit.encoding=="utf16le" ? "wstr:" : hit.encoding=="utf16be" ? "bstr:" : "str:";
}

inline void write_hits(const NativeAnswer &answer,const JsonFormat &format) {
    std::cout<<"\"hits\":[";
    for (std::size_t i=0;i<answer.hits.size();++i) {
        if (i) std::cout<<',';
        const auto &hit=answer.hits[i];
        std::cout<<"{\"offset\":";
        if (format.v2) std::cout<<'"'<<hex_address(hit.offset)<<'"';
        else std::cout<<hit.offset;
        std::cout<<",\"encoding\":\""<<hit.encoding<<'"';
        if (format.v2 && hit.captured && hit.rva)
            std::cout<<",\"at\":\"rva:"<<hex_address(*hit.rva)<<'"';
        else if (format.v2 || (answer.native_hits && !format.compact))
            std::cout<<",\"at\":\""<<hit_prefix(hit)<<hex_address(hit.offset)<<'"';
        if (format.v2) {
            if (hit.rva)
                std::cout<<",\"rva\":\""<<hex_address(*hit.rva)<<"\",\"va\":\""<<hex_address(hit.va)<<'"';
            if (!hit.section.empty())
                std::cout<<(hit.segment ? ",\"segment\":\"" : ",\"section\":\"")<<cli_json_escape(hit.section)<<'"';
            std::cout<<",\"context\":\""<<cli_json_escape(hit.context)<<'"';
        }
        std::cout<<'}';
    }
    std::cout<<"],\"limited\":"<<(answer.limited ? "true" : "false");
    if (answer.partial_search) std::cout<<",\"partial\":true";
}

inline void write_native_json(const NativeAnswer &answer,NativeMode mode,std::uint32_t limit,
                              std::uint32_t skip,JsonFormat format={},bool newline=true) {
    using M=NativeMode;
    const char *end=newline ? "}\n" : "}";
    const bool search=mode==M::Search || mode==M::SearchNext;
    const bool bytes=mode==M::Bytes;
    const bool batch=!answer.functions.empty();
    const bool refs=mode==M::References || answer.caller_lookup;
    const bool v2=format.v2;
    auto *prev=format.previous_scope;
    if (prev && (!answer.error.empty() || batch || bytes || search)) prev->clear();
    if (!answer.error.empty()) {
        if (v2)
            std::cout<<json_error(3,format.stage,answer.error,v2,format.path,CommandRegistry::query(mode),format.line)
                     <<(newline ? "\n" : "");
        else std::cout<<"{\"error\":\""<<cli_json_escape(answer.error)<<'"'<<end;
        return;
    }
    // Each page is its own dictionary. Keep source maps, selected
    // calls, batch members, searches and errors in the ordinary schema.
    const bool pack=format.pack_rows && v2 && format.compact && !batch && !bytes && !search &&
                    !answer.selected_call && answer.sources.empty() && format.source==SourceMap::Off;
    format.pack_rows=pack;
    const bool view=pack && !refs && !answer.src_truncated && !answer.partial_search &&
                    !answer.partial_xref && !coverage_gaps(answer.scope,[](auto){});
    std::cout<<'{';
    if (v2) {
        if (!pack) std::cout<<v2_version<<',';
        if (format.handles.first)
            std::cout<<"\"first_handle\":\""<<format.handles.prefix<<format.handles.first<<"\",";
    }
    if (v2 && !answer.entry_hint.empty())
        std::cout<<"\"entry_hint\":\""<<cli_json_escape(answer.entry_hint)<<"\",";
    const auto next=std::uint64_t(answer.selected_page_skip.value_or(skip))+answer.rows_consumed(limit);
    bool limited=answer.limited;
    bool partial_member=false;
    if (batch) {
        std::cout<<"\"functions\":[";
        bool comma=false;
        auto child=format;
        child.mixed=false;
        child.previous_scope=nullptr;
        child.handles={};
        for (const auto &item:answer.functions) {
            if (comma) std::cout<<',';
            comma=true;
            limited|=item.limited;
            if (v2) partial_member|=!item.error.empty() || item.partial_xref || item.partial_search ||
                item.src_truncated || coverage_gaps(item.scope,[](auto) {});
            std::cout<<"{\"address\":\""<<cli_json_escape(item.requested_address)<<"\",\"answer\":";
            write_native_json(item,mode,limit,skip,child,false);
            std::cout<<'}';
        }
        std::cout<<']';
    } else if (bytes) {
        std::cout<<"\"bytes\":\""<<cli_json_escape(answer.byte_dump)<<'"';
        if (v2) {
            const auto at=answer.requested_address.empty() ? format.location.substr(0,format.location.find(".."))
                                                           : std::string_view(answer.requested_address);
            std::cout<<",\"at\":\""<<cli_json_escape(at)<<'"';
        }
    } else if (search) {
        write_hits(answer,format);
    } else {
        std::optional<RowRefs> page;
        if (pack) {
            page.emplace().collect(answer.lines);
            page->dictionary(std::cout);
        }
        std::cout<<(view ? "\"view2\":[" : pack ? "\"rows2\":[" : "\"lines\":[");
        write_native_lines(answer.lines,true,format.mixed && !format.compact && site_rows(mode),false,
                           answer.sources,format,page ? &*page : nullptr);
        std::cout<<']';
        const bool implicit_skip=answer.next_address.empty() && !answer.next_rva && next<=UINT32_MAX;
        if (!pack || (answer.limited && !implicit_skip)) std::cout<<",\"limited\":"<<(answer.limited ? "true" : "false");
        if (answer.outline_rows) std::cout<<",\"outline_rows\":"<<answer.outline_rows;
        if (answer.selected_call) {
            std::cout<<",\"call\":";
            write_native_lines({&*answer.selected_call,1},true,false,false,{},format);
        }
        if (answer.src_truncated) std::cout<<",\"src_truncated\":true";
        if (!v2 && refs)
            std::cout<<",\"coverage\":\""<<(answer.partial_xref ? "partial" : "reachable_only")<<'"';
    }
    if (v2) {
        if (!view) v2_coverage(std::cout,refs ? "reachable_only" : search ? "searched" : "view",answer.scope,
                    {answer.src_truncated ? "source map truncated" : "",
                     answer.partial_search ? "incomplete image" : "",
                     partial_member ? "incomplete function in batch" : ""},
                    answer.partial_xref ? "incomplete reference coverage" : "");
        const bool has_next=!answer.next_address.empty() || answer.next_rva ||
                            (limited && (search || next<=UINT32_MAX));
        if (!pack || has_next) std::cout<<",\"next\":";
        if (!answer.next_address.empty())
            std::cout<<"{\"at\":\""<<cli_json_escape(answer.next_address)<<"\"}";
        else if (answer.next_rva)
            std::cout<<"{\"at\":\""<<hex_address(*answer.next_rva)<<"\"}";
        else if (search && limited) std::cout<<"{\"command\":\"next\"}";
        else if (limited && next<=UINT32_MAX) std::cout<<"{\"skip\":"<<next<<'}';
        else if (!pack) std::cout<<"null";
    } else if (!answer.next_address.empty()) {
        std::cout<<",\"next_address\":\""<<cli_json_escape(answer.next_address)<<'"';
    } else if (answer.next_rva) {
        std::cout<<",\"next_rva\":"<<*answer.next_rva;
        if (format.mixed) std::cout<<",\"next_address\":\""<<hex_address(*answer.next_rva)<<'"';
    } else if (!search && !batch && !bytes && limited && !pages_by_address(mode)) {
        std::cout<<",\"next_skip\":"<<next;
    }
    if (answer.resume_rva) std::cout<<",\"resume_from\":\""<<hex_address(*answer.resume_rva)<<'"';
    if (v2 && answer.resume_rva && has_sources(mode))
        std::cout<<",\"resume_with\":\"--from="<<hex_address(*answer.resume_rva)<<'"';
    if (!batch && !bytes && !search && (!pack || !answer.scope.empty())) {
        // Never add a token for the one-word assembly scope. V2 answers
        // are independently decodable even across asynchronous responses.
        if (prev && !v2 && answer.scope.size()>8 && answer.scope==*prev)
            std::cout<<",\"scope_ref\":\"prev\"";
        else {
            std::cout<<",\"scope\":\""<<cli_json_escape(answer.scope)<<'"';
            if (prev) *prev=answer.scope;
        }
    }
    std::cout<<end;
}
} // namespace dfa::cli
