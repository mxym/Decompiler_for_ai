#include "archive_cli.hpp"
#include "cli_args_win.hpp"
#include "cli_output.hpp"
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
    bool json = false, zh = false, compact = false, header = false, header_first = false, list = false;
    bool extract = false, budget_set = false, all_rows = false, overview = true, paths = false, modules = false;
    GpuMode gpu = GpuMode::Auto;
    std::optional<std::uint32_t> zip_limit, zip_skip;
    SearchOptions search;
    ExtractOptions extraction;
};

void help() {
    std::cout <<
        "dfa " DFA_VERSION " | static decompiler for AI\n"
        "dfa FILE [--explain=ADDR | --asm=ADDR | --function-asm=ADDR | --decompile=ADDR]\n"
        "dfa FILE --xref=TARGET [--native-limit=1..4096] [--native-skip=N] [--json]\n"
        "dfa FILE --header[=paths|modules]       Header, embedded paths or dump module list\n"
        "dfa DUMP.dmp [--module=NAME|0xBASE|va:ADDRESS]  Select a module (point VA or first)\n"
        "dfa DUMP.dmp --dump-image=OUT.dmp      Save only that module's captured bytes\n"
        "dfa FILE --calls=FUNCTION               Reachable calls made by one function\n"
        "dfa FILE --explain=call:ADDR            Body page containing this direct call instruction\n"
        "dfa FILE --explain=caller:ADDR[,N]      Nth direct call to ADDR and its body page (default 1)\n"
        "dfa FILE --origin=caller:ADDR[,N],OPERAND | --guards=caller:ADDR[,N]\n"
        "dfa FILE --fields=FUNCTION              Observed field offsets, widths and accesses\n"
        "dfa FILE --explain=FUNCTION --from=RVA      Explain the reachable body from this instruction\n"
        "dfa FILE --branch=ADDR | --origin=ADDR,OPERAND [--from=ADDR]  (rax, xmm1.f32, mem32[rsp+32], mem64[rbp-8])\n"
        "dfa FILE --guards=ADDR [--from=ENTRY]   Branch edges leading to an instruction\n"
        "dfa FILE --handlers=FUNCTION            Exception landing pads, catch and cleanup targets\n"
        "dfa FILE --function-asm=ADDR,ADDR,...   Decode requested functions together\n"
        "dfa FILE --linear-asm=ADDR|START..END|SECTION|all [--native-limit=all]\n"
        "dfa FILE --bytes=ADDR|START..END        Read original bytes (off:HEX works on any file)\n"
        "dfa FILE --session[-compact]       Read MODE ADDRESS [LIMIT [SKIP]] per line (LIMIT 1..4096)\n"
        "                                  explain, decompile, branch, origin, guards accept FROM after SKIP\n"
        "                                  next (continue the last page) | search TEXT | search-in REGION TEXT | search-next\n"
        "                                  xref TARGET [LIMIT [SKIP]] & (background) | wait (read its result)\n"
        "dfa FILE --search=TEXT --search-in=SECTION|START..END  Hex file offsets\n"
        "dfa FILE|DIR --search=TEXT [--search=TEXT] [--search-index] [--search-limit=N]\n"
        "dfa ZIP --zip-list [--zip-skip=N] [--zip-limit=N]\n"
        "dfa ZIP --zip-member=N --explain=entry [--zip-member-bytes=N]\n"
        "dfa ZIP --extract [--recursive] [--artifact-root=DIR] [--artifact-bytes=N]\n"
        "        [--artifact-depth=N] [--artifact-nodes=N]\n"
        "  --project=FILE  Read names, signatures, fields and notes from UTF-8 text\n"
        "Other options: --header-first, --json-errors, --search-ignore-case,\n"
        "               --gpu=auto|off|on, --report-lang=en|zh, --version. Addresses: entry, RVA, va:HEX, off:HEX.\n"
        "The default x86-64 PE, ELF or Mach-O view explains the entry point. Use --xref=- for batch lookups.\n";
}
template<class T> T number(std::string_view value, T lo, T hi, std::string_view name) {
    T n{};
    const auto r = std::from_chars(value.data(), value.data() + value.size(), n);
    if (r.ec != std::errc{} || r.ptr != value.data() + value.size() || n < lo || n > hi)
        throw std::invalid_argument("invalid " + std::string(name) + " (expected decimal " +
            std::to_string(lo) + ".." + std::to_string(hi) +
            (name == "--native-limit" ? ", or all with --linear-asm)" : ")"));
    return n;
}

Options parse(const std::vector<std::string> &args) {
    Options o;
    bool literal = false, extraction_option = false;
    auto mode = [&](Mode m, std::string_view val) {
        if (o.mode != Mode::None || val.empty()) throw std::invalid_argument("expected one native query and a location");
        o.mode = m;
        o.address = val;
    };
    for (std::string_view arg : args) {
        if (literal || !arg.starts_with("--")) {
            if (!o.path.empty()) throw std::invalid_argument("expected one input path");
            o.path = path_from_utf8(arg);
            continue;
        }
        const auto equal = arg.find('=');
        const auto key = arg.substr(0, equal);
        const auto value = equal == arg.npos ? std::string_view{} : arg.substr(equal + 1);
        const auto u32 = [&](std::uint32_t low, std::uint32_t high = UINT32_MAX) { return number(value, low, high, key); };
        const auto u64 = [&] { return number<std::uint64_t>(value, 1, UINT64_MAX, key); };
        if (arg == "--") literal = true;
        else if (arg == "--json") o.json = true;
        else if (arg == "--json-errors") continue;
        else if (arg == "--header") o.header = true;
        else if (arg == "--header=paths") o.header = o.paths = true;
        else if (arg == "--header=modules") o.header = o.modules = true;
        else if (key == "--dump-image" && !value.empty() && o.snapshot.empty()) o.snapshot=path_from_utf8(value);
        else if (key == "--module" && !value.empty() && o.search.module.empty()) o.search.module = value;
        else if (arg == "--header-first") o.header_first = true;
        else if (key == "--project" && !value.empty() && o.project.empty()) o.project = path_from_utf8(value);
        else if (arg == "--report-lang=zh" || arg == "--report-lang=en") o.zh = value == "zh";
        else if (arg == "--session" || arg == "--session-compact") { mode(Mode::Session, "-"); o.compact = arg == "--session-compact"; }
        else if (key == "--asm") mode(Mode::Assembly, value);
        else if (key == "--linear-asm") mode(Mode::LinearAssembly, value);
        else if (key == "--bytes") mode(Mode::Bytes, value);
        else if (key == "--explain") mode(Mode::Explain, value);
        else if (key == "--calls") mode(Mode::Calls, value);
        else if (key == "--fields") mode(Mode::Fields, value);
        else if (key == "--function-asm") mode(Mode::FunctionAssembly, value);
        else if (key == "--decompile") mode(Mode::Decompile, value);
        else if (key == "--ghidra") mode(Mode::Ghidra, value);
        else if (key == "--xref") mode(Mode::References, value);
        else if (key == "--origin") mode(Mode::Origin, value);
        else if (key == "--branch") mode(Mode::Branch, value);
        else if (key == "--guards") mode(Mode::Guards, value);
        else if (key == "--handlers") mode(Mode::Handlers, value);
        else if (arg == "--gpu=on") o.gpu = GpuMode::On;
        else if (arg == "--gpu=off") o.gpu = GpuMode::Off;
        else if (arg == "--gpu=auto") o.gpu = GpuMode::Auto;
        else if (key == "--from" && !value.empty()) o.from = value;
        else if (key == "--native-limit" && value == "all") { o.all_rows = true; o.limit = 4096; }
        else if (key == "--native-limit") { o.limit = u32(1, 4096); o.overview = false; o.all_rows = false; }
        else if (key == "--native-skip") { o.skip = u32(0); o.overview = false; }
        else if (arg == "--zip-list") o.list = true;
        else if (key == "--zip-skip") o.zip_skip = u32(0);
        else if (key == "--zip-limit") o.zip_limit = u32(1, kZipListMaxRows);
        else if (key == "--zip-member") o.search.zip_member = u32(0);
        else if (key == "--zip-member-bytes") { o.search.zip_member_bytes = u64(); o.budget_set = true; }
        else if (key == "--search" && !value.empty()) {
            if (o.search.needle.empty()) o.search.needle = value;
            else o.search.extra_needles.emplace_back(value);
        }
        else if (key == "--search-in" && !value.empty() && o.search.region.empty()) o.search.region = value;
        else if (arg == "--search-ignore-case") o.search.ignore_case = true;
        else if (arg == "--search-index") o.search.build_index = true;
        else if (key == "--search-limit") o.search.max_matches = u64();
        else if (key == "--max-depth") o.search.max_depth = u32(0, 1024);
        else if (arg == "--extract") o.extract = true;
        else if (arg == "--recursive") o.extraction.recursive = true;
        else if (key == "--artifact-root" && !value.empty()) { o.extraction.output = path_from_utf8(value); extraction_option = true; }
        else if (key == "--artifact-bytes") { o.extraction.bytes = u64(); extraction_option = true; }
        else if (key == "--artifact-nodes") { o.extraction.nodes = u32(1); extraction_option = true; }
        else if (key == "--artifact-depth") { o.extraction.depth = u32(0, 1024); extraction_option = true; }
        else throw std::invalid_argument("unknown or incomplete option: " + std::string(arg));
    }
    if (o.path.empty()) throw std::invalid_argument("expected an input file or search directory");
    if (o.modules && (o.paths || !o.search.module.empty()))
        throw std::invalid_argument("--header=modules cannot be combined with --module or --header=paths");
    if (o.header && (o.mode!=Mode::None || o.search.zip_member || o.header_first))
        throw std::invalid_argument("--header cannot be combined with a native query, --zip-member or --header-first");
    if (o.header_first && (!o.search.needle.empty() || o.extract))
        throw std::invalid_argument("--header-first requires a file or a native query");
    if (!o.snapshot.empty() && (o.mode!=Mode::None || o.header || o.header_first || o.list || o.extract ||
        !o.search.needle.empty() || o.search.zip_member || !o.project.empty()))
        throw std::invalid_argument("--dump-image reads one Windows minidump, optionally with --module");
    if (!o.search.module.empty() && (o.list || o.extract || (o.header_first && o.search.zip_member)))
        throw std::invalid_argument("--module requires a minidump query");
    if (!o.project.empty() && (o.header || o.extract || o.list || !o.search.needle.empty()))
        throw std::invalid_argument("--project requires a native query or session");
    if ((o.zip_skip || o.zip_limit) && !o.list) throw std::invalid_argument("ZIP pagination requires --zip-list");
    if (o.budget_set && !o.search.zip_member) throw std::invalid_argument("--zip-member-bytes requires --zip-member");
    if (!o.search.needle.empty() && (o.mode != Mode::None || o.extract || o.extraction.recursive || o.list || o.header))
        throw std::invalid_argument("--search cannot be combined with another action");
    if (!o.search.region.empty() && o.search.needle.empty()) throw std::invalid_argument("--search-in requires --search");
    if (o.search.needle.empty() && (((o.search.build_index || o.search.ignore_case) && o.mode != Mode::Session) || o.search.max_matches))
        throw std::invalid_argument("search options require --search");
    if (o.list && (o.mode != Mode::None || o.extract || o.search.zip_member || o.header || o.header_first))
        throw std::invalid_argument("--zip-list cannot be combined with another action");
    if (o.extract && (o.mode != Mode::None || o.search.zip_member || o.header))
        throw std::invalid_argument("--extract cannot be combined with a point query");
    if (!o.extract && (o.extraction.recursive || extraction_option)) throw std::invalid_argument("archive options require --extract");
    if (!o.from.empty() && !accepts_from(o.mode))
        throw std::invalid_argument("--from requires --explain, --decompile, --branch, --origin or --guards");
    if (o.all_rows && (o.mode != Mode::LinearAssembly || o.address == "-"))
        throw std::invalid_argument("--native-limit=all requires one --linear-asm selection");
    if (o.skip && pages_by_address(o.mode))
        throw std::invalid_argument("use the next address for assembly and byte queries");
    o.search.json_lines = o.json;
    o.search.gpu = o.gpu;
    o.search.chinese_labels = o.zh;
    return o;
}

int search(const Options &o, bool json_errors) {
    const auto s = search_tree_streaming(o.path, o.search);
    if (!s.error.empty()) throw std::runtime_error(s.error);
    if (!s.files) throw std::runtime_error("no readable regular input files found");
    if (s.partial) {
        if (json_errors) std::cerr << "{\"warning\":\"partial_search\",\"reason\":\"incomplete image\"}\n";
        else std::cerr << (o.zh ? "仅搜索了可用的镜像字节\n" : "partial search (available image bytes only)\n");
    }
    if (s.unreadable) {
        const auto path = path_utf8(s.first_unreadable);
        if (json_errors)
            std::cerr << "{\"warning\":\"partial_search\",\"unreadable\":" << s.unreadable
                      << ",\"first_path\":\"" << cli_json_escape(path) << "\"}\n";
        else std::cerr << (o.zh ? "搜索未完成：无法读取的路径数=" : "Search incomplete: unreadable=") << s.unreadable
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
        const auto end=scope.starts_with("RVA within ZIP member ") ? scope.npos : scope.find("; ");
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

int run(Options o, bool json_errors) {
    if (!o.snapshot.empty()) {
        MappedFile input(o.path);
        if (!input.valid()) throw std::runtime_error(input.error());
        if (!minidump_file(input.bytes())) throw std::runtime_error("--dump-image requires a Windows minidump input");
        const auto module=read_dump_module(input.bytes(),o.search.module);
        write_dump_module(o.snapshot,input.bytes(),module);
        if (o.json) std::cout << "{\"module\":\"" << cli_json_escape(module.name)
                              << "\",\"captured_bytes\":" << module.captured << "}\n";
        else std::cout << module.name << "  " << module.captured << (o.zh ? " 字节\n" : " bytes\n");
        return 0;
    }
    if (o.list) {
        const auto page = list_zip_members(o.path, o.zip_skip.value_or(0), o.zip_limit.value_or(32));
        if (!page.error.empty()) throw std::runtime_error(page.error);
        write_zip_list(page, o.json, o.zh);
        return 0;
    }
    if (!o.search.needle.empty()) return search(o, json_errors);
    if (o.extract) {
        const auto error = inspect_archive(o.path, &o.extraction, o.json);
        if (!error.empty()) throw std::runtime_error(error);
        return 0;
    }
    if (o.header || o.header_first || (o.mode == Mode::None && !o.search.zip_member)) {
        MappedFile input(o.path);
        if (!input.valid()) throw std::runtime_error(input.error());
        if (o.header || o.header_first) {
            if (o.modules) print_modules(input.bytes(),o.json,o.limit,o.skip);
            else print_header(input.bytes(),o.json,o.zh,dump_query_selector(input.bytes(),o.search.module,o.address),
                              o.paths ? o.limit : 0,o.skip);
            if (o.header) return 0;
        }
        if (o.mode == Mode::None && !o.search.zip_member) {
            const auto format = format_of(input.bytes());
            if (format == "ZIP") {
                const auto error = inspect_archive(o.path, nullptr, o.json);
                if (!error.empty()) throw std::runtime_error(error);
                return 0;
            }
            if (o.project.empty() && o.search.module.empty() && !minidump_file(input.bytes()) &&
                format != "PE64-x86-64" &&
                !((format=="ELF" || format=="Mach-O") && has_native_entry(input.bytes()))) {
                if (!o.header_first) print_header(input.bytes(), o.json, o.zh);
                return 0;
            }
        }
    }
    if (o.mode == Mode::None) { o.mode = Mode::Explain; o.address = "entry"; }
    const bool stream = o.address == "-";
    auto answer = visit_native_session(o.path, o.search.zip_member, o.mode, [&](const SessionLookup &lookup) {
        if (o.all_rows) {
            std::string cursor = o.address, scope;
            bool first = true;
            for (;;) {
                const auto page = lookup({o.mode, cursor, o.limit, 0, {}});
                if (!page.error.empty()) return page;
                if (first) {
                    scope = page.scope;
                    if (o.json) std::cout << "{\"lines\":[";
                }
                write_native_lines(page.lines,o.json,false,!first);
                first=false;
                if (!page.limited) {
                    if (o.json) std::cout << "],\"limited\":false,\"scope\":\"" << cli_json_escape(scope) << "\"}\n";
                    else if (!scope.empty()) std::cout << scope << '\n';
                    std::cout.flush();
                }
                if (!std::cout) throw std::runtime_error("could not write full assembly output");
                if (!page.limited)
                    return NativeAnswer{};
                cursor = page.next_address;
            }
        }
        return stream ? read_native_addresses(lookup, o.mode, o.limit, o.skip, o.from, o.compact,o.overview)
                      : lookup({o.mode, o.address, o.limit, o.skip, o.from,!o.json,o.overview});
    }, o.search.zip_member_bytes, o.gpu, o.search.ignore_case,o.project,o.search.module,o.address);
    if (!answer.error.empty()) throw std::runtime_error(answer.error);
    if (stream || o.all_rows) return 0;
    if (o.json) write_native_json(answer, o.mode, o.limit, o.skip);
    else {
        for (const auto &item : answer.functions) {
            std::cout << item.requested_address << '\n';
            write_native_lines(item.lines,false);
            if (item.error.empty()) write_text_scope(item.scope,item.lines.empty());
            else std::cout << item.error << '\n';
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
    return 0;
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
    const auto options_end = std::find(args.begin(), args.end(), "--");
    if (std::find(args.begin(), options_end, "--help") != options_end) { help(); return 0; }
    if (std::find(args.begin(), options_end, "--version") != options_end) { std::cout << "dfa " DFA_VERSION "\n"; return 0; }
    const bool json_errors = std::find(args.begin(), options_end, "--json-errors") != options_end;
    std::string_view stage = "argument_parsing";
    std::string input;
    try {
        auto options = parse(args);
        input = dfa::path_utf8(options.path);
        if (!options.snapshot.empty()) stage = "dump_image";
        else if (!options.search.needle.empty()) stage = "search";
        else if (options.list) stage = "zip_list";
        else if (options.extract) stage = "extract";
        else if (options.header) stage = "header";
        else stage = "native";
        const auto status = run(std::move(options), json_errors);
        std::cout.flush();
        if (!std::cout) { stage = "output"; throw std::runtime_error("standard output write failed"); }
        return status;
    } catch (const std::exception &e) {
        if (!std::cout) stage="output";
        const auto code = stage == "argument_parsing" ? 2 : stage == "output" ? 4 : 3;
        if (json_errors) {
            const auto kind = code == 2 ? "usage" : code == 4 ? "internal" : "input";
            std::cerr << "{\"error_schema_version\":\"1.0\",\"error\":{\"kind\":\"" << kind
                      << "\",\"code\":" << code << ",\"stage\":\"" << stage << "\",\"message\":\""
                      << cli_json_escape(e.what()) << '"';
            if (!input.empty()) std::cerr << ",\"path\":\"" << cli_json_escape(input) << '"';
            std::cerr << "}}\n";
        } else std::cerr << e.what() << '\n';
        return code;
    }
}
