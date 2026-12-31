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
    if (value=="full") return SourceMap::Full;
    if (value=="delta") return SourceMap::Delta;
    if (value=="off") return SourceMap::Off;
    return {};
}

enum class Action {
    Query, Sort, Session, Detail, Header, Module, Dump, Project,
    Limit, Budget, Skip, From, Source, Search, Region, SearchIndex, IgnoreCase, Encoding, SearchLimit,
    MaxDepth, Json, Help, Version, Next,
    Wait, Cancel, Status, Count
};

inline std::optional<NativeMode> body_detail(std::string_view value) {
    if (value=="compact") return NativeMode::Explain;
    if (value=="full") return NativeMode::Decompile;
    return {};
}

// The 96-function full-body corpus averages about 10 tokens per row.
// Reserve two more for addresses. Keep every row (and its qualifications)
// indivisible, including a single long row that exceeds the estimate.
struct PageBudget {
    static constexpr unsigned tokens_per_row=12;
    static constexpr unsigned max_rows=4096;
    static constexpr unsigned rows(unsigned n) {
        const auto count=n/tokens_per_row;
        return count ? count>max_rows ? max_rows : count : 1u;
    }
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
        return action==Action::Query || action==Action::Search ||
               action==Action::Source || action==Action::Help || !cli();
    }
    std::string option() const {
        if (!cli()) return {};
        auto value="--"+std::string(name);
        if (action==Action::Search) return value+" TEXT";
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
        if (action==Action::Search) return value+" [region=REGION] TEXT";
        if (action==Action::Source) return value+" "+std::string(argument);
        if (action==Action::Help) return value+" [COMMAND]";
        if (action==Action::Next) return value+" [source-map[=off|full|delta]]";
        if (mode==M::Explain) value+=" [detail=compact|full]";
        if (!argument.empty()) {
            value+=' ';
            if (has(Optional)) value+='[';
            value+=argument;
            if (has(Optional)) value+=']';
        }
        if (action==Action::Query) {
            if (mode==M::Assembly) value+=" [LIMIT|all [SKIP]]";
            else if (has(AddressCursor)) value+=" [LIMIT]";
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
        {A::Query,"explain","ADDR","Explain an entry, instruction, context:ADDR, layout:ADDR, slice:back|forward:ADDR,VALUE, call:ADDR or caller:ADDR[,N]",M::Explain,C::From|C::Source},
        {A::Detail,"detail","compact|full","Choose a compact view (default) or full details for --explain or --header"},
        {A::Query,"asm","ADDR|func:ADDR[,ADDR...]|START..END|section:NAME|linear:ADDR|all",
         "Decode at ADDR, follow reachable code with func: (SKIP allowed), or sweep bytes (LIMIT all allowed)",M::Assembly,C::AddressCursor},
        {A::Query,"bytes","ADDR|START..END","Original bytes, off:HEX works on any file",M::Bytes,C::AddressCursor},
        {A::Query,"xref","TARGET","References, call:ADDR for direct callers, str:OFF for strings",M::References,C::Site},
        {A::Query,"calls","FUNCTION","Reachable calls and direct tail jumps, direct:FUNCTION restricts to physical CALL instructions",M::Calls,C::Site},
        {A::Query,"fields","FUNCTION","Observed field offsets, widths and accesses",M::Fields,C::Site},
        {A::Query,"handlers","FUNCTION","Exception landing pads, catch and cleanup targets",M::Handlers,C::Site},
        {A::Query,"branch","ADDR","Branch and flag producers",M::Branch,C::From},
        {A::Query,"origin","ADDR,OPERAND","Register or stack input, also caller:ADDR[,N],OPERAND",M::Origin,C::From},
        {A::Query,"guards","ADDR","Branch edges leading to ADDR or caller:ADDR[,N]",M::Guards,C::From|C::Site},
        {A::Query,"list","KIND[:FILTER][,KEY=VALUE...]","functions, exports, symbols, switches, strings, imports, sections or summary:ADDR. Keys: sort, min-length, max-length, min-refs",M::List,C::Site|C::Filter},
        {A::Sort,"sort","size|refs|switches|calls|strings","Order a discovery list by descending metric"},
        {A::Query,"functions","FILTER","Discover function entries",M::Functions,C::Optional|C::Site|C::Filter},
        {A::Query,"exports","FILTER","List exported names and addresses",M::Exports,C::Optional|C::Site|C::Filter},
        {A::Query,"symbols","FILTER","List known symbols",M::Symbols,C::Optional|C::Site|C::Filter},
        {A::Query,"switches","ADDR","List switch sites, optionally in one function",M::Switches,C::Optional|C::Site},
        {A::Search,"search","TEXT","Find literal strings, repeat --search for several terms",M::Search},
        {A::Region,"region","REGION","Limit --search to a section or a HEX..HEX file range"},
        {A::Session,"session","full|refs","One JSON reply per line. full separates rows, refs packs JSON v2 rows (tools/expand_session.py)",M::Session,C::Optional},
        {A::Next,"next","","Continue the current page, including search results"},
        {A::Wait,"wait","","Read the pending xref result"},
        {A::Cancel,"cancel","","Cancel a pending xref and discard its result"},
        {A::Status,"status","","Check whether an xref is idle, running or ready"},
        {A::Header,"header","paths|modules","Header, embedded paths or minidump modules",M::None,C::Optional},
        {A::Module,"module","NAME|0xBASE|va:ADDR","Select a minidump module"},
        {A::Dump,"dump-image","OUT.dmp","Write only the selected module's captured bytes"},
        {A::Project,"project","FILE","UTF-8 .dfa text, one declaration per line: 1000 i32 parse(Packet* p) or Packet+4 u32 size or 1010 ; note. Use --project=FILE at startup and explain parse in session."},
        {A::Budget,"budget","tokens:N","Approximate native page size (12 tokens per row, minimum one row). May exceed N."},
        {A::Limit,"native-limit","1..4096|all","Rows per page (default 12), all only for a linear sweep"},
        {A::Skip,"native-skip","0..4294967295","Replay a returned skip cursor in the same view"},
        {A::From,"from","ADDR","Start a body or evidence trace at this instruction"},
        {A::Source,"source-map","full|delta|off","Instruction RVAs per pseudo-code line, implies JSON",M::None,C::Optional},
        {A::SearchIndex,"search-index","","Build a reusable search index"},
        {A::IgnoreCase,"search-ignore-case","","Ignore case in standalone and session searches"},
        {A::Encoding,"search-encoding","auto|utf16le|utf16be","Choose automatic detection or one exact wide byte order"},
        {A::SearchLimit,"search-limit","N","Stop after N standalone search matches"},
        {A::MaxDepth,"max-depth","0..1024","Directory recursion depth for --search"},
        {A::Json,"json","v1|v2","JSON v2 by default with hex addresses, coverage, cursors and structured errors. v1 uses numeric addresses",M::None,C::Optional},
        {A::Help,"help","commands|json|project","Usage, command table or machine-readable grammar",M::None,C::Optional},
        {A::Version,"version","","Print the program version"}
    };
    static constexpr const Command *named(std::string_view name) {
        for (const auto &c:entries) if (c.name==name) return &c;
        return nullptr;
    }
    static constexpr const Command *query(M mode) {
        if (mode==M::Decompile) mode=M::Explain;
        if (mode==M::Strings || mode==M::Imports || mode==M::Sections || mode==M::FunctionSummary)
            mode=M::List;
        if (mode==M::FunctionAssembly || mode==M::LinearAssembly) mode=M::Assembly;
        for (const auto &c:entries) if (c.mode==mode && c.action==A::Query) return &c;
        return nullptr;
    }
    static constexpr bool supports(M mode,C::Flag flag) {
        if (mode==M::FunctionAssembly && flag==C::AddressCursor) return false;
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
inline bool uses_filter(NativeMode mode) { return mode!=NativeMode::FunctionSummary && CommandRegistry::supports(mode,Command::Filter); }
} // namespace dfa::cli
