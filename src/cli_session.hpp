#pragma once
#include "cli_selection.hpp"
#include <chrono>
#include <future>
#include <limits>

namespace dfa::cli {
inline std::string_view trim_left(std::string_view s) {
    return s.substr(std::min(s.size(),s.find_first_not_of(" \t")));
}
inline std::string_view trim_right(std::string_view s) {
    return s.substr(0,s.find_last_not_of(" \t")+1);
}
inline std::string_view take_word(std::string_view &text) {
    const auto word=text.substr(0,text.find_first_of(" \t"));
    text=trim_left(text.substr(word.size()));
    return word;
}

struct SessionCommand {
    const Command *spec=nullptr;
    std::optional<SourceMap> map;
    bool background=false,explicit_limit=false,all=false;
    const Command *help_item=nullptr;

    std::string parse(std::string_view row,NativeRequest &q,NativeMode detail) {
        using M=NativeMode;
        row=trim_left(row);
        const auto verb=take_word(row);
        if (verb.empty()) return "expected a session command";
        spec=CommandRegistry::named(verb);
        if (!spec || !spec->session()) {
            auto n=std::min<std::size_t>(verb.size(),48);
            while (n<verb.size() && n && (static_cast<unsigned char>(verb[n])&0xc0u)==0x80u) --n;
            return "unknown session command: "+std::string(verb.substr(0,n));
        }
        q.mode=spec->mode;
        q.location={};
        if (spec->action==Action::Search) {
            if (row.starts_with("region=")) {
                q.from=take_word(row).substr(7);
                if (q.from.empty()) return "expected region=REGION before the search text";
            }
            // Whitespace normally separates fields. An explicit "-- " keeps
            // every following byte, including leading/trailing spaces.
            if (row.starts_with("-- ") || row.starts_with("--\t")) row.remove_prefix(3);
            if (row.empty()) return "expected search text";
            q.location=row;
            return {};
        }
        row=trim_right(row);
        if (spec->action==Action::Help) {
            if (!row.empty()) {
                help_item=CommandRegistry::named(row);
                if (!help_item || (!help_item->session() && help_item->action!=Action::Project)) return "expected help [COMMAND]";
            }
            return {};
        }
        if (spec->action==Action::Source) {
            map=source_mode(row);
            if (!map) return "expected "+spec->syntax();
            return {};
        }
        if (q.mode==M::References && row.ends_with('&')) {
            background=true;
            row=trim_right(row.substr(0,row.size()-1));
        }
        if (spec->has(Command::Source) || spec->action==Action::Next) {
            const auto pos=row.find_last_of(" \t")+1;
            const auto last=row.substr(pos);
            if (last=="source-map" || last.starts_with("source-map=")) {
                map=last=="source-map" ? SourceMap::Full : source_mode(last.substr(11));
                if (!map) return "expected source-map[=full|delta|off]";
                row=trim_right(row.substr(0,pos));
            }
        }
        if (spec->action!=Action::Query)
            return row.empty() ? std::string{} : std::string(verb)+" takes no arguments";

        if (q.mode==M::Explain) {
            q.mode=detail;
            if (row.starts_with("detail=")) {
                const auto choice=body_detail(take_word(row).substr(7));
                if (!choice) return "expected detail=compact|full";
                q.mode=*choice;
            }
        }
        q.location=take_word(row);
        if (spec->has(Command::Optional)) {
            if (q.location=="-") q.location={};
        } else if (q.location.empty()) return "expected an address after "+std::string(verb);
        if (q.mode==M::List) {
            ListOptions listing;
            if (auto error=listing.parse(q.mode,q.location); !error.empty()) return error;
            listing.apply(q);
        }
        if (auto error=assembly_view(q.mode,q.location); !error.empty()) return error;
        if (q.mode==M::Calls && q.location.starts_with("direct:")) {
            q.location.remove_prefix(7);
            q.direct_calls=true;
        }
        if (!row.empty()) {
            explicit_limit=true;
            q.overview=false;
            const auto count=take_word(row);
            if (q.mode==M::LinearAssembly && count=="all") all=true;
            else if (!parse_decimal(count,q.limit) || !q.limit || q.limit>4096)
                return "LIMIT must be a decimal integer from 1 to 4096";
        }
        if (!row.empty() && !parse_decimal(take_word(row),q.skip))
            return "SKIP must be a decimal integer from 0 to 4294967295";
        if (q.skip && pages_by_address(q.mode)) return "use next or the next address for asm and bytes";
        if (!row.empty()) {
            if (!accepts_from(q.mode)) return "FROM requires explain, branch, origin or guards";
            q.from=take_word(row);
        }
        return row.empty() ? std::string{} : "too many session query fields";
    }
};

class PendingReference {
    std::stop_source stop_;
    std::future<NativeAnswer> work_;
    SessionPage job_{};
public:
    bool active() const { return work_.valid(); }
    std::string_view status() const {
        if (!active()) return "idle";
        return work_.wait_for(std::chrono::seconds{0})==std::future_status::ready ? "ready" : "running";
    }
    void start(const SessionLookup &lookup,const NativeRequest &q) {
        job_={q.mode,std::string(q.location),{},q.limit,q.skip};
        stop_=std::stop_source{};
        work_=std::async(std::launch::async,[&lookup,job=job_,token=stop_.get_token(),detail=q.describe_memory] {
            NativeRequest request{job.mode,job.address,job.limit,job.skip,{},detail};
            request.stop=token;
            return lookup(request);
        });
    }
    NativeAnswer wait(NativeRequest &q) {
        q.mode=job_.mode;
        q.location=job_.address;
        q.limit=job_.limit;
        q.skip=job_.skip;
        return work_.get();
    }
    void cancel() {
        if (!active()) return;
        stop_.request_stop();
        work_.wait();
        work_={};
    }
    ~PendingReference() { cancel(); }
};

struct StreamOptions {
    NativeMode mode;
    std::uint32_t limit,skip;
    std::string_view from;
    bool compact,overview,v2,all;
    NativeMode detail;
    SourceMap source;
    std::string_view path;
    bool big_only=false,little_only=false;
    std::uint32_t budget_rows=0;
    bool refs=false;
};

inline NativeAnswer read_native_addresses(const SessionLookup &lookup,StreamOptions options) {
    using M=NativeMode;
    const bool mixed=options.mode==M::Session;
    const bool compact=options.compact;
    SessionAddresses addresses(options.v2,compact);
    std::optional<SessionPage> page;
    PendingReference pending;
    std::string prior_scope;
    bool legacy_focus=false;
    const auto response=[&](std::string_view key,std::string_view value) {
        std::cout<<'{';
        if (options.v2) std::cout<<v2_version<<',';
        std::cout<<'"'<<key<<"\":\""<<value<<"\"}\n";
    };
    std::size_t line=0;
    char row[65537];
    while (std::cout) {
        NativeRequest request{options.mode,{},options.limit,options.skip,options.from,compact,options.overview};
        NativeAnswer answer;
        SessionCommand command;
        SessionAddresses::Selection selection;
        std::string location,from;
        bool collected=false;
        unsigned code=2;
        ++line;
        if (std::cin.getline(row,sizeof(row))) {
            auto n=static_cast<std::size_t>(std::cin.gcount())-(std::cin.eof() ? 0 : 1);
            if (n && row[n-1]=='\r') --n;
            request.location={row,n};
            if (!valid_utf8(request.location)) answer.error="expected a UTF-8 query";
            else if (mixed) answer.error=command.parse(request.location,request,options.detail);
            else {
                answer.error=assembly_view(request.mode,request.location);
                if (answer.error.empty() && options.all && request.mode!=M::LinearAssembly)
                    answer.error="all requires a linear assembly selection";
                if (answer.error.empty() && options.v2) answer.error=explicit_address(request.location,request.mode);
            }
        } else if (std::cin.bad()) {
            answer.error="could not read native query input";
            return answer;
        } else if (std::cin.eof()) {
            break;
        } else {
            std::cin.clear();
            std::cin.ignore(std::numeric_limits<std::streamsize>::max(),'\n');
            answer.error="address line too long";
        }
        auto source=options.source;
        bool control=false;
        try {
            if (mixed && answer.error.empty()) {
                switch (command.spec->action) {
                case Action::Wait:
                    if (!pending.active()) answer.error="no pending xref";
                    else {
                        prior_scope.clear();
                        collected=true;
                        code=3;
                        answer=pending.wait(request);
                    }
                    break;
                case Action::Status:
                    response("xref",pending.status());
                    control=true;
                    break;
                case Action::Cancel:
                    if (!pending.active()) answer.error="no pending xref";
                    else {
                        pending.cancel();
                        response("cancelled","xref");
                        control=true;
                    }
                    break;
                case Action::Help:
                    command_json(std::cout,true,command.help_item,options.v2);
                    control=true;
                    break;
                case Action::Source:
                    options.source=*command.map;
                    if (page) page->source_override.reset();
                    response("source_map",options.source==SourceMap::Full ? "full" :
                        options.source==SourceMap::Delta ? "delta" : "off");
                    control=true;
                    break;
                case Action::Next:
                    if (!page) answer.error="no next page";
                    else if (command.map && !has_sources(page->mode))
                        answer.error="source-map requires an explain page";
                    else {
                        request={page->mode,page->address,page->limit,page->skip,page->from,compact,false};
                        request.selected_reader=page->selected_reader;
                        selection.verified_reader=page->verified_reader;
                        if (selection.verified_reader) request.reader_entries={&request.selected_reader,1};
                        request.function_batch=page->function_batch;
                        request.direct_calls=page->direct_calls;
                        request.captured_hit=page->captured_hit;
                        page->listing.apply(request);
                        if (!command.map) command.map=page->source_override;
                    }
                    break;
                default:
                    // V1 uses explicit full pages for the function's home
                    // view. Short previews still follow the chosen call.
                    answer.error=addresses.resolve(request,location,from,selection,
                        legacy_focus && (!command.explicit_limit || request.limit<default_native_limit));
                    break;
                }
            }
            if (command.background && answer.error.empty()) {
                if (pending.active()) answer.error="an xref is already pending";
                else {
                    code=3;
                    pending.start(lookup,request);
                    response("pending","xref");
                    control=true;
                }
            }
            if (options.budget_rows && !collected && answer.error.empty()) {
                if (command.all) answer.error="--budget cannot be combined with an all sweep";
                request.limit=std::min(request.limit,options.budget_rows);
                request.overview=false;
            }
            if (!collected && answer.error.empty()) answer.error=select_section(lookup,request);
            const bool session_all=options.all && (!mixed ||
                (command.spec && command.spec->action==Action::Query && !command.explicit_limit));
            if (!collected && answer.error.empty() && request.mode==M::LinearAssembly &&
                (command.all || session_all)) {
                code=3;
                LinearListing listing(lookup);
                answer=write_full_listing(lookup,request.location,true,options.v2,mixed ? &listing : nullptr);
                if (answer.error.empty()) {
                    if (mixed) addresses.remember(std::move(listing));
                    page.reset();
                    control=true;
                }
            }
            if (control) {
                prior_scope.clear();
                std::cout.flush();
                continue;
            }
            if (!collected && answer.error.empty()) {
                source=command.map.value_or(options.source);
                request.terse_blocks=compact;
                request.source_map=has_sources(request.mode) && source!=SourceMap::Off;
                request.hit_details=options.v2;
                request.handler_owner=options.v2;
                request.split_blocks=options.v2;
                request.search_big_endian=options.big_only;
                request.search_little_endian=options.little_only;
                request.pending_xref=pending.status()=="running";
                request.wait_for_xref=!options.v2;
                code=3;
                answer=lookup(request);
            }
        } catch (const std::exception &e) {
            answer.error=e.what();
            code=3;
        }
        if (!answer.error.empty()) {
            prior_scope.clear();
            if (answer.error=="row reference outside the previous result") legacy_focus=false;
            if (options.v2) {
                const auto error=json_error(code,mixed ? "session" : "batch",answer.error,options.v2,options.path,
                                            mixed ? command.spec : CommandRegistry::query(options.mode),line);
                std::cout<<error<<'\n';
            } else std::cout<<"{\"error\":\""<<cli_json_escape(answer.error)<<"\"}\n";
            std::cout.flush();
            continue;
        }
        if (compact && request.mode==M::Calls) compact_import_calls(answer.lines);
        if (compact && request.mode==M::Fields) compact_field_sites(answer.lines);
        JsonFormat format{options.v2,mixed,compact,source};
        format.pack_rows=options.refs;
        format.previous_scope=compact && !options.v2 ? &prior_scope : nullptr;
        format.path=options.path;
        format.stage=mixed ? "session" : "batch";
        format.line=line;
        format.location=request.location;
        if (mixed) format.handles=addresses.remember(answer,request,selection);
        write_native_json(answer,request.mode,request.limit,request.skip,format);
        if (mixed) {
            legacy_focus=true;
            page=SessionPage::after(request,answer,compact);
            if (page) {
                page->verified_reader=selection.verified_reader && page->selected_reader;
                page->source_override=command.map;
                page->listing={request.sort,request.min_length,request.max_length,request.min_refs};
                page->captured_hit=request.captured_hit && page->address==request.location;
            }
        }
        std::cout.flush();
    }
    return {};
}
} // namespace dfa::cli
