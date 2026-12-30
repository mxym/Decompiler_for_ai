#pragma once
#include "cli_registry.hpp"
#include "dfa/utf8.hpp"
#include <charconv>
#include <cstdio>
#include <initializer_list>
#include <iostream>
#include <ostream>
#include <sstream>

namespace dfa::cli {
inline void append_json_text(std::string &out,std::string_view text) {
    std::size_t start=0;
    for (std::size_t i=0;i<text.size();++i) {
        const unsigned char c=text[i];
        if (c>=0x80) {
            const auto n=c<0xc2 ? 0u : c<0xe0 ? 2u : c<0xf0 ? 3u : c<0xf5 ? 4u : 0u;
            if (n && valid_utf8(text.substr(i,n))) { i+=n-1; continue; }
            out.append(text.substr(start,i-start));
            out+="\\ufffd";
            start=i+1;
            continue;
        }
        if (c>=0x20 && c!='\\' && c!='"') continue;
        out.append(text.substr(start,i-start));
        start=i+1;
        switch (c) {
        case '\\': out+="\\\\"; break;
        case '"': out+="\\\""; break;
        case '\n': out+="\\n"; break;
        case '\r': out+="\\r"; break;
        case '\t': out+="\\t"; break;
        default: {
            char buf[7];
            std::snprintf(buf,sizeof(buf),"\\u%04x",static_cast<unsigned int>(c));
            out+=buf;
        }
        }
    }
    out.append(text.substr(start));
}
inline std::string cli_json_escape(std::string_view text) {
    std::string out;
    out.reserve(text.size()+8);
    append_json_text(out,text);
    return out;
}
inline std::string hex_address(std::uint64_t value) {
    char digits[16];
    return "0x"+std::string(digits,std::to_chars(digits,digits+sizeof(digits),value,16).ptr);
}

inline void command_table(std::ostream &out) {
    for (const auto &entry:CommandRegistry::entries) {
        if (entry.has(Command::Experimental)) continue;
        if (entry.cli()) out<<entry.option();
        if (entry.cli() && entry.session()) out<<"  /  ";
        if (entry.session()) out<<entry.syntax();
        out<<'\n';
    }
}
inline constexpr std::string_view v2_version="\"schema_version\":\"2.0\"";
inline void command_group(std::ostream &out,bool experimental,bool session_only,const Command *one) {
    bool comma=false;
    for (const auto &entry:CommandRegistry::entries) {
        if (entry.has(Command::Experimental)!=experimental) continue;
        if ((session_only && !one && !entry.session()) || (one && one!=&entry)) continue;
        if (comma) out<<',';
        comma=true;
        out<<"{\"name\":\""<<entry.name<<"\"";
        if (entry.cli()) out<<",\"option\":\""<<entry.option()<<'"';
        if (entry.session()) out<<",\"session\":\""<<entry.syntax()<<'"';
        out<<",\"description\":\""<<cli_json_escape(entry.description)<<"\"}";
    }
}
inline void command_json(std::ostream &out,bool session_only=false,const Command *one=nullptr,bool v2=false) {
    out<<'{';
    if (v2) out<<v2_version<<',';
    out<<"\"commands\":[";
    command_group(out,false,session_only,one);
    if (!session_only && !one) {
        out<<"],\"experimental\":[";
        command_group(out,true,false,nullptr);
    }
    out<<"]}\n";
}
inline void help(std::string_view format,bool v2=false) {
    if (format=="project") {
        const auto *project=CommandRegistry::named("project");
        std::cout<<project->option()<<'\n'<<project->description<<'\n';
        return;
    }
    if (format=="commands") return command_table(std::cout);
    if (format=="json") return command_json(std::cout,false,nullptr,v2);
    std::cout<<"dfa " DFA_VERSION " | static decompiler for AI\n"
        "dfa FILE [QUERY] [OPTIONS]       Explain entry by default, or read the header\n"
        "dfa FILE --session              One compact JSON v2 response per input line\n"
        "dfa FILE|DIR --search TEXT [--region=REGION] [--json]\n"
        "\nQueries and options (session forms follow /)\n";
    for (const auto &entry:CommandRegistry::entries) {
        if (entry.has(Command::Experimental)) continue;
        if (entry.cli()) std::cout<<"  "<<entry.option();
        if (entry.cli() && entry.session()) std::cout<<"  /";
        if (entry.session()) std::cout<<"  "<<entry.syntax();
        std::cout<<"\n    "<<entry.description<<'\n';
    }
    std::cout<<"\nAddresses and navigation\n"
        "  entry, 0xRVA, rva:HEX, +0xRVA, L1234, va:HEX, off:HEX, dec:RVA, off:dec:OFFSET\n"
        "  export:NAME, sym:NAME, name:NAME, str:OFF, wstr:OFF, bstr:OFF. In v2 prefix numeric addresses.\n"
        "  --explain=FUNCTION[*] or ADDR[N] / ADDR[0xVALUE] for conditional mappings.\n"
        "  --calls=direct:FUNCTION, --xref=call:ADDR, --explain=call:ADDR or --explain=caller:ADDR[,N]\n"
        "  --origin=caller:ADDR[,N],OPERAND, --guards=caller:ADDR[,N]. Try rax, xmm1.f32, mem32[rsp+32].\n"
        "  Session @N selects a row. @call:N, @ref:N, @sym:N and @hit:N select typed results.\n"
        "  --native-limit sets page size. Use next in a session, or replay the returned cursor.\n"
        "  --from=ADDR starts a new trace at an instruction. Keep the same view when paging.\n"
        "  SKIP is decimal. Use '*' as a filter for all entries.\n"
        "  xref TARGET& starts a background lookup. wait reads it. EOF cancels pending work.\n"
        "  Use --xref=- or --asm=- for address lines. '--' ends option parsing.\n";
    for (const auto &entry:CommandRegistry::entries)
        if (entry.has(Command::Experimental)) std::cout<<"  "<<entry.option()<<"  "<<entry.description<<'\n';
}

inline std::string json_error(unsigned code,std::string_view stage,std::string_view message,
                              bool v2,std::string_view path={},const Command *command=nullptr,
                              std::size_t line=0) {
    const auto kind=code==2 ? "usage" : code==4 ? "internal" : "input";
    std::ostringstream out;
    out<<"{\"error_schema_version\":\""<<(v2 ? "2.0" : "1.0")
       <<"\",\"error\":{\"kind\":\""<<kind<<"\",\"code\":"<<code
       <<",\"stage\":\""<<stage<<"\",\"message\":\""<<cli_json_escape(message)<<'"';
    if (!path.empty()) out<<",\"path\":\""<<cli_json_escape(path)<<'"';
    if (line) out<<",\"line\":"<<line;
    if (v2) {
        const bool pending=message.starts_with("xref index pending") || message=="an xref is already pending" ||
            message=="xref cancelled" || message.ends_with("external entries pending (wait for xref)");
        const auto hint=pending ? "Check status, then wait or retry." :
            message.find("address")!=message.npos ? "Use entry, 0xRVA, rva:HEX, dec:RVA, va:HEX or off:HEX." :
            message.find("conditional mappings")!=message.npos ? "Use switches to find a dispatch address." :
            code==2 ? "Check --help for accepted syntax." :
            code==4 ? "Check the output destination." : "Check the input format and selected address.";
        out<<",\"retryable\":"<<(pending ? "true" : "false")<<",\"hint\":\""<<hint<<'"';
        if (command) {
            out<<",\"accepted\":[";
            if (command->cli()) out<<'"'<<command->option()<<'"';
            if (command->cli() && command->session()) out<<',';
            if (command->session()) out<<'"'<<command->syntax()<<'"';
            out<<']';
        }
    }
    out<<"}}";
    return out.str();
}

// Restrict matching to the existing evidence phrases. Names such as
// "partial_sum" and "unresolvedSymbol" are not coverage diagnostics.
inline bool coverage_gap(std::string_view part) {
    return part=="partial" || part.starts_with("partial:") || part.starts_with("partial ") ||
           part.find(" partial:")!=part.npos || part.starts_with("unresolved ") ||
           part.ends_with(" unresolved") || part.ends_with(" unavailable") ||
           part.starts_with("incomplete ") || part.ends_with(" incomplete") ||
           part.starts_with("exception paths not traversed") || part.starts_with("external entries pending") ||
           part.starts_with("decode stops=") || part.starts_with("no .pdata roots") ||
           part.starts_with("no function symbols") || part.starts_with("invalid .pdata") ||
           part=="unmapped control flow" || part=="invalid entry" || part=="protected PCs unknown" ||
           part=="personality unverified" || part=="separated continuations unverified" ||
           part=="exception paths not followed" || part=="EH paths not traversed";
}

template<class Report>
inline bool coverage_gaps(std::string_view scope,Report report) {
    bool any=false;
    while (!scope.empty()) {
        const auto pos=scope.find("; ");
        const auto part=scope.substr(0,pos);
        if (coverage_gap(part)) { report(part); any=true; }
        if (pos==scope.npos) break;
        scope.remove_prefix(pos+2);
    }
    return any;
}

inline void v2_coverage(std::ostream &out,std::string_view state,std::string_view scope={},
                        std::initializer_list<std::string_view> reasons={},std::string_view fallback={}) {
    bool comma=false;
    auto reason=[&](std::string_view text) {
        if (text.empty()) return;
        if (comma) out<<',';
        else out<<",\"coverage\":{\"status\":\"partial\",\"unresolved\":[";
        comma=true;
        out<<'"'<<cli_json_escape(text)<<'"';
    };
    coverage_gaps(scope,reason);
    for (const auto item:reasons) reason(item);
    if (!comma) reason(fallback);
    if (!comma) out<<",\"coverage\":{\"status\":\""<<state<<"\",\"unresolved\":[";
    out<<"]}";
}
} // namespace dfa::cli
