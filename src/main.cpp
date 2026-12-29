#include "header_cli.hpp"
#include "cli_args_win.hpp"
#include "cli_session.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/path_utf8.hpp"
#include "dfa/pe.hpp"
#include "dfa/minidump.hpp"
#include "dfa/search.hpp"
#include <stdexcept>

namespace dfa::cli {
namespace {
using Mode = NativeMode;
struct Options {
    std::filesystem::path path, project, snapshot;
    Mode mode = Mode::None;
    std::string address, from;
    std::uint32_t limit = default_native_limit, skip = 0;
    bool json = false, zh = false, compact = false, header = false, header_first = false;
    bool all_rows = false, overview = true, paths = false, modules = false, v2 = false;
    bool encoding_option=false;
    SourceMap source=SourceMap::Off;
    GpuMode gpu = GpuMode::Auto;
    SearchOptions search;
};

template<class T> T number(std::string_view value, T lo, T hi, std::string_view name) {
    T n{};
    const auto r = std::from_chars(value.data(), value.data() + value.size(), n);
    if (r.ec != std::errc{} || r.ptr != value.data() + value.size() || n < lo || n > hi)
        throw std::invalid_argument("invalid " + std::string(name) + " (expected decimal " +
            std::to_string(lo) + ".." + std::to_string(hi) +
            (name == "--native-limit" ? ", or all with --linear-asm)" : ")"));
    return n;
}

Options parse(const std::vector<std::string> &args,const Command *&current) {
    Options o;
    bool literal=false;
    std::optional<bool> json_version;
    auto version=[&](bool v2) {
        if (json_version && *json_version!=v2)
            throw std::invalid_argument("conflicting JSON versions, choose --json=v1 or --json-v2");
        json_version=v2;
        o.v2=v2;
        o.json=true;
    };
    std::array<bool,static_cast<unsigned>(Action::Count)> seen{};
    auto mode=[&](Mode m,std::string_view val) {
        if (o.mode!=Mode::None) throw std::invalid_argument("expected one native query and a location");
        o.mode=m;
        o.address=val;
    };
    for (std::string_view arg:args) {
        current=nullptr;
        if (literal || !arg.starts_with("--")) {
            if (!o.path.empty()) throw std::invalid_argument("expected one input path");
            o.path=path_from_utf8(arg);
            continue;
        }
        if (arg=="--") { literal=true; continue; }
        const auto equal=arg.find('=');
        const bool assigned=equal!=arg.npos;
        const auto key=arg.substr(0,equal);
        const auto value=assigned ? arg.substr(equal+1) : std::string_view{};
        current=CommandRegistry::named(key.substr(2));
        if (!current || !current->cli())
            throw std::invalid_argument("unknown or incomplete option: "+std::string(arg));
        auto invalid=[&] {
            if (current->action==Action::Limit)
                throw std::invalid_argument("invalid --native-limit (expected decimal 1..4096, or all with --linear-asm)");
            throw std::invalid_argument("expected "+current->option());
        };
        if (assigned ? current->argument.empty() || value.empty() :
            !current->argument.empty() && !current->has(Command::Optional)) invalid();
        const auto u32=[&](std::uint32_t low,std::uint32_t high=UINT32_MAX) { return number(value,low,high,key); };
        const auto action=current->action;
        auto &used=seen[static_cast<unsigned>(action)];
        if (used && action!=Action::Query && action!=Action::Search && action!=Action::Json &&
            action!=Action::JsonV2 && action!=Action::Errors)
            throw std::invalid_argument("duplicate option: "+std::string(key));
        used=true;
        switch (action) {
        case Action::Query: mode(current->mode,value); break;
        case Action::Json:
            if (assigned && value!="v1" && value!="v2") invalid();
            if (assigned) version(value=="v2");
            o.json=true;
            break;
        case Action::JsonV2: version(true); break;
        case Action::Errors: break;
        case Action::Source:
            o.source=assigned ? source_mode(value).value_or(SourceMap::Off) : SourceMap::Full;
            if (assigned && !source_mode(value)) invalid();
            o.json=true;
            break;
        case Action::Header:
            if (assigned && value!="paths" && value!="modules") invalid();
            o.header=true;
            o.paths=value=="paths";
            o.modules=value=="modules";
            break;
        case Action::Dump: o.snapshot=path_from_utf8(value); break;
        case Action::Module: o.search.module=value; break;
        case Action::HeaderFirst: o.header_first=true; break;
        case Action::Project: o.project=path_from_utf8(value); break;
        case Action::Language:
            if (value!="en" && value!="zh") invalid();
            o.zh=value=="zh";
            break;
        case Action::Session: case Action::Compact:
            mode(Mode::Session,"-");
            o.compact=action==Action::Compact;
            break;
        case Action::Gpu:
            if (value=="on") o.gpu=GpuMode::On;
            else if (value=="off") o.gpu=GpuMode::Off;
            else if (value!="auto") invalid();
            break;
        case Action::From: o.from=value; break;
        case Action::Limit:
            o.all_rows=value=="all";
            o.limit=o.all_rows ? 4096 : u32(1,4096);
            o.overview=false;
            break;
        case Action::Skip: o.skip=u32(0); o.overview=false; break;
        case Action::Search:
            if (o.search.needle.empty()) o.search.needle=value;
            else o.search.extra_needles.emplace_back(value);
            break;
        case Action::SearchIn: o.search.region=value; break;
        case Action::IgnoreCase: o.search.ignore_case=true; break;
        case Action::Encoding:
            o.encoding_option=true;
            o.search.big_only=value=="utf16be";
            o.search.little_only=value=="utf16le";
            if (!o.search.big_only && !o.search.little_only && value!="auto")
                throw std::invalid_argument("invalid --search-encoding (expected auto, utf16le or utf16be)");
            break;
        case Action::SearchIndex: o.search.build_index=true; break;
        case Action::SearchLimit: o.search.max_matches=number<std::uint64_t>(value,1,UINT64_MAX,key); break;
        case Action::MaxDepth: o.search.max_depth=u32(0,1024); break;
        default: invalid();
        }
    }
    current=nullptr;
    if (o.path.empty()) throw std::invalid_argument("expected an input file or search directory");
    if (seen[static_cast<unsigned>(Action::Source)]) {
        if (o.mode==Mode::None && !o.header && o.search.needle.empty() && o.snapshot.empty())
            mode(Mode::Explain,"entry");
        if (!has_sources(o.mode) && o.mode!=Mode::Session)
            throw std::invalid_argument("--source-map requires --explain, --decompile or a session");
    }
    if (o.modules && (o.paths || !o.search.module.empty()))
        throw std::invalid_argument("--header=modules cannot be combined with --module or --header=paths");
    if (o.header && (o.mode!=Mode::None || o.header_first))
        throw std::invalid_argument("--header cannot be combined with a native query or --header-first");
    if (o.header_first && !o.search.needle.empty())
        throw std::invalid_argument("--header-first requires a file or a native query");
    if (!o.snapshot.empty() && (o.mode!=Mode::None || o.header || o.header_first ||
        !o.search.needle.empty() || !o.project.empty()))
        throw std::invalid_argument("--dump-image reads one Windows minidump, optionally with --module");
    if (!o.project.empty() && (o.header || !o.search.needle.empty()))
        throw std::invalid_argument("--project requires a native query or session");
    if (!o.search.needle.empty() && (o.mode!=Mode::None || o.header))
        throw std::invalid_argument("--search cannot be combined with another action");
    if (!o.search.region.empty() && o.search.needle.empty()) throw std::invalid_argument("--search-in requires --search");
    if (o.search.needle.empty() && (((o.search.build_index || o.search.ignore_case || o.encoding_option) && o.mode!=Mode::Session) ||
        o.search.max_matches || o.search.max_depth!=UINT32_MAX))
        throw std::invalid_argument("search options require --search");
    if (!o.from.empty() && !accepts_from(o.mode))
        throw std::invalid_argument("--from requires --explain, --decompile, --branch, --origin or --guards");
    if (o.all_rows && o.mode==Mode::Session) {
        // "all" changes only the default for linear-asm. It must not
        // expand an unrelated explain, xref or search to 4096 rows.
        o.limit=default_native_limit;
        o.overview=!seen[static_cast<unsigned>(Action::Skip)];
    } else if (o.all_rows && o.mode!=Mode::LinearAssembly) {
        throw std::invalid_argument("--native-limit=all requires a --linear-asm selection or session");
    }
    if (o.skip && pages_by_address(o.mode))
        throw std::invalid_argument("use the next address for assembly and byte queries");
    current=CommandRegistry::query(o.mode);
    if (o.v2) {
        for (const auto &error:{explicit_address(o.address,o.mode),explicit_address(o.from,Mode::Assembly)})
            if (!error.empty()) throw std::invalid_argument(error);
    }
    o.search.json_lines=o.json;
    o.search.json_v2=o.v2;
    o.search.gpu=o.gpu;
    o.search.chinese_labels=o.zh;
    return o;
}

int search(const Options &o, bool json_errors) {
    const auto s = search_tree_streaming(o.path, o.search);
    if (!s.error.empty()) throw std::runtime_error(s.error);
    if (!s.files) throw std::runtime_error("no readable regular input files found");
    if (o.v2) {
        if (!s.matches) std::cout<<'{'<<v2_version<<",\"hits\":[";
        std::cout<<"],\"limited\":"<<(s.limit_reached ? "true" : "false")<<",\"next\":null";
        v2_coverage(std::cout,"searched",{},{
            s.partial ? "incomplete image" : "",
            s.unreadable ? "unreadable input files" : "",
            s.limit_reached ? "match limit reached" : ""});
        std::cout<<"}\n";
    }
    const auto warning=[&] {
        std::cerr<<'{';
        if (o.v2) std::cerr<<v2_version<<',';
        std::cerr<<"\"warning\":\"partial_search\",";
    };
    if (s.partial) {
        if (json_errors || o.v2) {
            warning();
            std::cerr<<"\"reason\":\"incomplete image\"}\n";
        } else std::cerr << (o.zh ? "仅搜索了可用的镜像字节\n" : "partial search (available image bytes only)\n");
    }
    if (s.unreadable) {
        const auto path = path_utf8(s.first_unreadable);
        if (json_errors || o.v2) {
            warning();
            std::cerr << "\"unreadable\":" << s.unreadable
                      << ",\"first_path\":\"" << cli_json_escape(path) << "\"}\n";
        } else std::cerr << (o.zh ? "搜索未完成：无法读取的路径数=" : "Search incomplete: unreadable=") << s.unreadable
                       << (o.zh ? "  首个路径=" : "  first=") << path << '\n';
    }
    if (!o.json) {
        if (o.zh) std::cout << (s.limit_reached ? "已达到搜索上限：文件数=" : s.unreadable ? "搜索部分完成：文件数=" : "搜索完成：文件数=") << s.files
                            << (s.limit_reached ? " 输入文件字节数=" : " 字节数=") << s.bytes << " 命中数=" << s.matches << '\n';
        else std::cout << (s.limit_reached ? "Search limit reached: files=" : s.unreadable ? "Search partial: files=" : "Search complete: files=") << s.files
                       << (s.limit_reached ? " input_file_bytes=" : " bytes=") << s.bytes << " matches=" << s.matches << '\n';
    }
    return s.matches ? 0 : 1;
}
// A plain listing already shows its representation. Retain facts that
// affect interpretation, such as a conditional target or a cut-off path.
// Structured clients receive the original scope and per-row qualifiers.
void write_text_scope(std::string_view scope,bool empty) {
    bool printed=false;
    while (!scope.empty()) {
        const auto end=scope.find("; ");
        auto part=scope.substr(0,end);
        scope=end==scope.npos ? std::string_view{} : scope.substr(end+2);
        if (empty && part=="reachable calls") part="no calls on this page";
        if (!empty && (part=="pseudo-C" || part=="assembly" || part=="inline assembly" ||
            part=="reachable calls" || part=="observed field accesses" || part=="conditional field accesses" ||
            part=="Win64 inputs" || part=="SysV integer inputs" || part=="LSDA lists no landing pads")) continue;
        if (printed) std::cout << "; ";
        std::cout << part;
        printed=true;
    }
    if (printed) std::cout << '\n';
}

void group_field_condition(std::vector<NativeLine> &lines) {
    if (lines.size()<2) return;
    for (std::string_view suffix:{" (first pass)"," (if saved args intact)"}) {
        if (!std::ranges::all_of(lines,[&](const NativeLine &line){return line.text.ends_with(suffix);})) continue;
        std::cout << suffix.substr(1) << '\n';
        for (auto &line:lines) line.text.resize(line.text.size()-suffix.size());
        return;
    }
}

bool default_entry_view(std::span<const std::uint8_t> data) {
    if (minidump_file(data)) return true;
    if (data.size() >= 2 && data[0] == 'M' && data[1] == 'Z') {
        const auto pe = read_pe_layout(data);
        return pe.valid && pe.pe64 && pe.machine == 0x8664;
    }
    return has_native_entry(data);
}

int run(Options o,bool json_errors) {
    if (!o.snapshot.empty()) {
        MappedFile input(o.path);
        if (!input.valid()) throw std::runtime_error(input.error());
        if (!minidump_file(input.bytes())) throw std::runtime_error("--dump-image requires a Windows minidump input");
        const auto module=read_dump_module(input.bytes(),o.search.module);
        write_dump_module(o.snapshot,input.bytes(),module);
        if (o.json) {
            std::cout<<"{\"module\":\""<<cli_json_escape(module.name)<<"\",\"captured_bytes\":"<<module.captured;
            if (o.v2) {
                std::cout<<','<<v2_version<<",\"at\":\"va:"<<hex_address(module.base)<<"\",\"next\":null";
                v2_coverage(std::cout,"captured",{},{module.captured<module.size ? "incomplete module capture" : ""});
            }
            std::cout<<"}\n";
        } else std::cout<<module.name<<"  "<<module.captured<<(o.zh ? " 字节\n" : " bytes\n");
        return 0;
    }
    if (!o.search.needle.empty()) return search(o,json_errors);
    const bool stream=o.address=="-";
    const bool wrap=o.v2 && o.header_first && !stream;
    std::ostringstream header;
    if (o.header || o.header_first || o.mode==Mode::None) {
        MappedFile input(o.path);
        if (!input.valid()) throw std::runtime_error(input.error());
        if (o.header || o.header_first) {
            if (o.modules) print_modules(input.bytes(),o.json,o.limit,o.skip,o.v2);
            else print_header(input.bytes(),o.json,o.zh,dump_query_selector(input.bytes(),o.search.module,o.address),
                              o.paths ? o.limit : 0,o.skip,o.v2,wrap ? header : std::cout);
            if (o.header) return 0;
            if (stream) std::cout.flush();
        }
        if (o.mode==Mode::None && o.project.empty() && o.search.module.empty() && !default_entry_view(input.bytes())) {
            if (!o.header_first) print_header(input.bytes(),o.json,o.zh,{},0,0,o.v2);
            if (wrap) std::cout<<header.str();
            return 0;
        }
    }
    auto prefix=[&] {
        if (!wrap) return;
        auto text=header.str();
        if (text.ends_with('\n')) text.pop_back();
        std::cout<<'{'<<v2_version<<",\"header\":"<<text<<",\"result\":";
    };
    if (o.mode==Mode::None) { o.mode=Mode::Explain; o.address="entry"; }
    JsonFormat format{o.v2,false,false,json_errors,o.source};
    format.location=o.address;
    int status=0;
    const auto path=path_utf8(o.path);
    format.path=path;
    auto answer=visit_native_session(o.path,o.mode,[&](const SessionLookup &lookup) {
        if (stream) {
            const StreamOptions settings{o.mode,o.limit,o.skip,o.from,
                                         o.compact,o.overview,o.v2,json_errors,o.all_rows,o.source,path,
                                         o.search.big_only,o.search.little_only};
            return read_native_addresses(lookup,settings,status);
        }
        if (o.all_rows) return write_full_listing(lookup,o.address,o.json,o.v2,prefix,wrap);
        NativeRequest request{o.mode,o.address,o.limit,o.skip,o.from,!o.json,o.overview};
        request.source_map=o.source!=SourceMap::Off;
        request.handler_owner=o.v2;
        return lookup(request);
    },o.gpu,o.search.ignore_case,o.project,o.search.module,o.address);
    if (!answer.error.empty()) throw std::runtime_error(answer.error);
    if (stream || o.all_rows) return status;
    if (o.json) {
        prefix();
        write_native_json(answer,o.mode,o.limit,o.skip,format,!wrap);
        if (wrap) std::cout<<"}\n";
    } else {
        for (const auto &item : answer.functions) {
            std::cout << item.requested_address << '\n';
            write_native_lines(item.lines,false);
            if (item.error.empty()) write_text_scope(item.scope,item.lines.empty());
            else if (!json_errors) std::cout << item.error << '\n';
            if (item.resume_rva) std::cout << "resume_from 0x" << std::hex << *item.resume_rva << std::dec << '\n';
            if (item.limited) std::cout << "continue --native-skip=" << std::uint64_t(o.skip)+o.limit << '\n';
        }
        if (!answer.byte_dump.empty()) std::cout << answer.byte_dump << '\n';
        if (o.mode==Mode::Fields) group_field_condition(answer.lines);
        if (answer.selected_call) write_native_lines({&*answer.selected_call,1},false);
        write_native_lines(answer.lines,false);
        write_text_scope(answer.scope,answer.lines.empty());
        if (answer.resume_rva) {
            std::cout << (o.mode==Mode::FunctionAssembly ? "resume_from 0x" : "fragment --from=0x")
                      << std::hex << *answer.resume_rva << std::dec << '\n';
        }
        if (!answer.next_address.empty()) std::cout << "next " << answer.next_address << '\n';
        else if (answer.next_rva) std::cout << "continue --asm=0x" << std::hex << *answer.next_rva << std::dec << '\n';
        else if (answer.limited) std::cout << "continue --native-skip=" << std::uint64_t(answer.selected_page_skip.value_or(o.skip)) + answer.rows_consumed(o.limit) << '\n';
    }
    if (json_errors)
        for (const auto &item:answer.functions) if (!item.error.empty()) {
            std::cerr<<json_error(3,"native",item.error,o.v2,path,CommandRegistry::query(o.mode))<<'\n';
            status=3;
        }
    return status;
}
}
} // namespace dfa::cli

int main(int argc, char **argv) {
    using namespace dfa::cli;
#ifdef _WIN32
    const ConsoleEncoding console_encoding;
    const auto wide = windows_utf8_args();
    const std::vector<std::string> args(wide.empty() ? wide.begin() : wide.begin() + 1, wide.end());
#else
    const std::vector<std::string> args(argv + 1, argv + argc);
#endif
    const auto options_end=std::find(args.begin(),args.end(),"--");
    auto enabled=[&](std::string_view name){return std::find(args.begin(),options_end,name)!=options_end;};
    bool v2=enabled("--json-v2") || enabled("--json=v2");
    if (enabled("--help") || enabled("--help=commands") || enabled("--help=json")) {
        help(enabled("--help=json") ? "json" : enabled("--help=commands") ? "commands" : "",v2);
        return 0;
    }
    if (enabled("--version")) { std::cout<<"dfa " DFA_VERSION "\n"; return 0; }
    const bool json_errors=enabled("--json-errors");
    std::string_view stage="argument_parsing";
    std::string input;
    const Command *command=nullptr;
    try {
        auto options=parse(args,command);
        v2=options.v2;
        input=dfa::path_utf8(options.path);
        if (!options.snapshot.empty()) stage="dump_image";
        else if (!options.search.needle.empty()) stage="search";
        else if (options.header) stage="header";
        else stage="native";
        const auto status=run(std::move(options),json_errors);
        std::cout.flush();
        if (!std::cout) { stage="output"; throw std::runtime_error("standard output write failed"); }
        return status;
    } catch (const std::exception &e) {
        if (!std::cout) stage="output";
        const auto code=stage=="argument_parsing" ? 2 : stage=="output" ? 4 : 3;
        if (json_errors || v2) std::cerr<<json_error(code,stage,e.what(),v2,input,command)<<'\n';
        else std::cerr<<e.what()<<'\n';
        return code;
    }
}
