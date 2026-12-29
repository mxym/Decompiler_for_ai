#pragma once
#include "dfa/native_query.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <string_view>

namespace dfa::cli {
enum class SourceMap { Off, Full, Delta };
inline std::optional<SourceMap> source_mode(std::string_view value) {
    if (value=="on" || value=="full") return SourceMap::Full;
    if (value=="delta" || value=="compact") return SourceMap::Delta;
    if (value=="off") return SourceMap::Off;
    return {};
}

enum class Action {
    Query, Session, Compact, Header, HeaderFirst, Module, Dump, Project, Gpu,
    Limit, Skip, From, Source, Search, SearchIn, SearchIndex, IgnoreCase, Encoding, SearchLimit,
    MaxDepth, Language, Json, JsonV2, Errors, Help, Version, Next, SearchNext,
    Wait, Cancel, Status, Count
};

struct Command {
    using M=NativeMode;
    enum Flag : unsigned {
        Optional=1, AddressCursor=2, From=4, Site=8, Source=16, Filter=32
    };
    Action action;
    std::string_view name,argument,description;
    M mode=M::None;
    unsigned flags=0;
    constexpr bool has(Flag bit) const { return (flags&bit)!=0; }
    constexpr bool cli() const { return action<Action::Next; }
    constexpr bool session() const {
        return action==Action::Query || action==Action::Search || action==Action::SearchIn ||
               action==Action::Source || action==Action::Help || !cli();
    }
    std::string option() const {
        if (!cli()) return {};
        auto value="--"+std::string(name);
        if (!argument.empty()) {
            if (has(Optional)) value+='[';
            value+='=';
            value+=argument;
            if (has(Optional)) value+=']';
        }
        return value;
    }
    std::string syntax() const {
        if (!session()) return {};
        std::string value(name);
        if (action==Action::SearchIn) return value+" REGION TEXT";
        if (action==Action::Source) return value+" on|off|delta";
        if (action==Action::Help) return value+" [COMMAND]";
        if (action==Action::Next) return value+" [source-map[=off|full|delta]]";
        if (!argument.empty()) {
            value+=' ';
            if (has(Optional)) value+='[';
            value+=argument;
            if (has(Optional)) value+=']';
        }
        if (action==Action::Query) {
            if (has(AddressCursor)) value+=mode==M::LinearAssembly ? " [LIMIT|all]" : " [LIMIT]";
            else value+=has(From) ? " [LIMIT [SKIP [FROM]]]" : " [LIMIT [SKIP]]";
            if (mode==M::References) value+=" [&]";
            if (has(Source)) value+=" [source-map[=off|full|delta]]";
        }
        return value;
    }
};

// Native verbs, session-only commands and process options share the same
// spellings and capabilities. The --help=commands output is also embedded
// verbatim in docs/CLI.md and checked by the command-contract test.
struct CommandRegistry {
    using A=Action;
    using C=Command;
    using M=NativeMode;
    static constexpr Command entries[]={
        {A::Query,"explain","ADDR","Explain an entry, instruction, call:ADDR or caller:ADDR[,N]",M::Explain,C::From|C::Source},
        {A::Query,"decompile","ADDR","Read pseudo-code for a function or fragment",M::Decompile,C::From|C::Source},
        {A::Query,"asm","ADDR","Decode consecutive instructions",M::Assembly,C::AddressCursor},
        {A::Query,"function-asm","ADDR[,ADDR...]","Reachable instructions for up to 4096 functions",M::FunctionAssembly},
        {A::Query,"linear-asm","ADDR|START..END|SECTION|all","Linear disassembly, including unvisited bytes",M::LinearAssembly,C::AddressCursor},
        {A::Query,"bytes","ADDR|START..END","Original bytes, off:HEX works on any file",M::Bytes,C::AddressCursor},
        {A::Query,"xref","TARGET","References, call:ADDR for direct callers, str:OFF for strings",M::References,C::Site},
        {A::Query,"calls","FUNCTION","Reachable calls, direct:FUNCTION lists individual direct sites",M::Calls,C::Site},
        {A::Query,"fields","FUNCTION","Observed field offsets, widths and accesses",M::Fields,C::Site},
        {A::Query,"handlers","FUNCTION","Exception landing pads, catch and cleanup targets",M::Handlers,C::Site},
        {A::Query,"branch","ADDR","Branch and flag producers",M::Branch,C::From},
        {A::Query,"origin","ADDR,OPERAND","Register or stack input, also caller:ADDR[,N],OPERAND",M::Origin,C::From},
        {A::Query,"guards","ADDR","Branch edges leading to ADDR or caller:ADDR[,N]",M::Guards,C::From|C::Site},
        {A::Query,"functions","FILTER","Discover function entries",M::Functions,C::Optional|C::Site|C::Filter},
        {A::Query,"exports","FILTER","List exported names and addresses",M::Exports,C::Optional|C::Site|C::Filter},
        {A::Query,"symbols","FILTER","List known symbols",M::Symbols,C::Optional|C::Site|C::Filter},
        {A::Query,"switches","ADDR","List switch sites, optionally in one function",M::Switches,C::Optional|C::Site},
        {A::Query,"ghidra","ADDR","Optional external Rizin/Ghidra backend on Windows",M::Ghidra},
        {A::Search,"search","TEXT","Find literal strings, repeat the CLI option for several terms",M::Search},
        {A::SearchIn,"search-in","REGION","Limit search to a section or HEX..HEX file range",M::Search},
        {A::SearchNext,"search-next","","Continue the last literal search",M::SearchNext},
        {A::Session,"session","","Read one command and write one JSON object per line",M::Session},
        {A::Compact,"session-compact","","Use concise session output",M::Session},
        {A::Next,"next","","Continue the last successful page"},
        {A::Wait,"wait","","Read the pending xref result"},
        {A::Cancel,"cancel","","Cancel a pending xref and discard its result"},
        {A::Status,"status","","Check whether an xref is idle, running or ready"},
        {A::Header,"header","paths|modules","Header, embedded paths or minidump modules",M::None,C::Optional},
        {A::HeaderFirst,"header-first","","Include the input header before a native query"},
        {A::Module,"module","NAME|0xBASE|va:ADDR","Select a minidump module"},
        {A::Dump,"dump-image","OUT.dmp","Write only the selected module's captured bytes"},
        {A::Project,"project","FILE","Read names, prototypes, fields and notes from UTF-8 text"},
        {A::Gpu,"gpu","auto|off|on","Select device policy, with CPU fallback"},
        {A::Limit,"native-limit","1..4096|all","Rows per page, all for linear-asm only"},
        {A::Skip,"native-skip","0..4294967295","Skip rows in this view. Use --from=ADDR to align explain and decompile"},
        {A::From,"from","ADDR","Start a body or evidence trace at this instruction"},
        {A::Source,"source-map","full|delta|off","Instruction RVAs per pseudo-code line, implies JSON",M::None,C::Optional},
        {A::SearchIndex,"search-index","","Build a reusable search index"},
        {A::IgnoreCase,"search-ignore-case","","Ignore case in standalone and session searches"},
        {A::Encoding,"search-encoding","auto|utf16le|utf16be","Choose automatic detection or one exact wide byte order"},
        {A::SearchLimit,"search-limit","N","Stop after N standalone search matches"},
        {A::MaxDepth,"max-depth","0..1024","Directory recursion depth for --search"},
        {A::Language,"report-lang","en|zh","Language of text headers and search summaries"},
        {A::Json,"json","v1|v2","JSON output, default v1",M::None,C::Optional},
        {A::JsonV2,"json-v2","","Hex addresses, coverage, cursors and structured errors"},
        {A::Errors,"json-errors","","Write structured errors to stderr, including stream failures"},
        {A::Help,"help","commands|json","Usage, command table or machine-readable grammar",M::None,C::Optional},
        {A::Version,"version","","Print the program version"}
    };
    static constexpr const Command *named(std::string_view name) {
        for (const auto &c:entries) if (c.name==name) return &c;
        return nullptr;
    }
    static constexpr const Command *query(M mode) {
        for (const auto &c:entries) if (c.mode==mode && c.action==A::Query) return &c;
        return nullptr;
    }
    static constexpr bool supports(M mode,C::Flag flag) {
        const auto *c=query(mode);
        return c && c->has(flag);
    }
    static constexpr bool valid() {
        for (const auto &a:entries) {
            for (const auto &b:entries) {
                if (&a==&b) continue;
                if (a.name==b.name || (a.action==A::Query && b.action==A::Query && a.mode==b.mode)) return false;
            }
        }
        return true;
    }
};
static_assert(CommandRegistry::valid());
inline bool site_rows(NativeMode mode) { return CommandRegistry::supports(mode,Command::Site); }
inline bool accepts_from(NativeMode mode) { return CommandRegistry::supports(mode,Command::From); }
inline bool pages_by_address(NativeMode mode) { return CommandRegistry::supports(mode,Command::AddressCursor); }
inline bool has_sources(NativeMode mode) { return CommandRegistry::supports(mode,Command::Source); }
inline bool uses_filter(NativeMode mode) { return CommandRegistry::supports(mode,Command::Filter); }
} // namespace dfa::cli
