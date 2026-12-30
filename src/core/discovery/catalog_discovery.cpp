#include "catalog_discovery.hpp"
#include "shape_evidence.hpp"

#include "../cfg/transfer_coverage.hpp"
#include "../native_cppname.hpp"
#include "../native_exception.hpp"
#include "../native_function.hpp"
#include "../native_refs.hpp"
#include "../native_xref_decode.hpp"
#include <algorithm>
#include <ranges>
#include <unordered_set>

namespace dfa::native::discovery {
namespace {
using U32=std::uint32_t;
using View=std::string_view;
using Bytes=std::span<const std::uint8_t>;
constexpr unsigned section_exec=0x20000000u;
constexpr unsigned section_read=0x40000000u;
constexpr unsigned section_write=0x80000000u;
constexpr unsigned preview_bytes=64;

char lower(char c) { return c>='A' && c<='Z' ? char(c+('a'-'A')) : c; }
bool equal(char a,char b) { return lower(a)==lower(b); }

void page(NativeAnswer &answer,const NativeRequest &request,std::vector<NativeLine> &rows) {
    const auto first=std::min<std::size_t>(request.skip,rows.size());
    const auto last=first+std::min<std::size_t>(request.limit,rows.size()-first);
    answer.lines.insert(answer.lines.end(),std::make_move_iterator(rows.begin()+first),std::make_move_iterator(rows.begin()+last));
    answer.limited|=last<rows.size();
}

struct StringRow {
    U32 at,length,refs=0;
    Bytes bytes;
    bool wide;
};

bool printable(unsigned c) { return (c>=0x20 && c<=0x7e) || c=='\n' || c=='\r' || c=='\t'; }

std::string string_text(Bytes bytes,bool wide,std::size_t length) {
    std::string text;
    const unsigned unit=wide ? 2 : 1;
    for (std::size_t i=0;i<std::min(length,bytes.size()/unit);++i) {
        switch (bytes[i*unit]) {
        case '"': text+="\\\""; break;
        case '\\': text+="\\\\"; break;
        case '\n': text+="\\n"; break;
        case '\r': text+="\\r"; break;
        case '\t': text+="\\t"; break;
        default: text+=char(bytes[i*unit]); break;
        }
    }
    return text;
}

}

// Ask the shared index for its count without allocating one NativeLine
// per edge. Limit zero and a skip ask if a further row exists.
U32 reference_count(const Image &image,ReferenceIndex &index,const std::filesystem::path &cache,U32 at,bool &partial) {
    auto sample=index.find(image,cache,at,0,0,xref::Detail::Silent);
    partial|=sample.partial_xref;
    if (!sample.limited) return 0;
    U32 lo=1,hi=1;
    auto more=[&](U32 skip) {
        auto found=index.find(image,cache,at,0,skip,xref::Detail::Silent);
        partial|=found.partial_xref;
        return found.limited;
    };
    while (more(hi)) {
        if (hi>=UINT32_MAX/2) { hi=UINT32_MAX; break; }
        lo=hi+1;
        hi*=2;
    }
    while (lo<hi) {
        const U32 middle=lo+(hi-lo)/2;
        if (more(middle)) lo=middle+1;
        else hi=middle;
    }
    return lo;
}

bool matches(View name,View filter) {
    if (filter.empty() || filter=="*") return true;
    if (filter.find('*')==filter.npos)
        return std::search(name.begin(),name.end(),filter.begin(),filter.end(),equal)!=name.end();
    // Match left-to-right; a literal next to an end anchors that end.
    if (const auto first=filter.find('*');first) {
        if (name.size()<first || !std::equal(filter.begin(),filter.begin()+first,name.begin(),equal)) return false;
        name.remove_prefix(first);
        filter.remove_prefix(first);
    }
    if (const auto last=filter.rfind('*')+1;last<filter.size()) {
        const auto n=filter.size()-last;
        if (name.size()<n || !std::equal(filter.begin()+last,filter.end(),name.end()-n,equal)) return false;
        name.remove_suffix(n);
        filter.remove_suffix(n);
    }
    while (filter.size()>1) {
        filter.remove_prefix(1);
        const auto part=filter.find('*');
        const auto at=std::search(name.begin(),name.end(),filter.begin(),filter.begin()+part,equal);
        if (part && at==name.end()) return false;
        name.remove_prefix(std::size_t(at-name.begin())+part);
        filter.remove_prefix(part);
    }
    return true;
}

FunctionMetrics function_metrics(const Image &image,FlowSession &flow,FlowRange range,ContextData *data,std::string *hint) {
    std::optional<ShapeEvidence> shape;
    if (hint && !image.is_macho() && !image.legacy_text) shape.emplace();
    FunctionMetrics result;
    if (range.end && *range.end>range.start) result.size=*range.end-range.start;
    const auto *code=&flow.catalog_listing(range);
    if (code->ops.empty()) {
        result.partial="body unavailable";
        return result;
    }
    result.measured=true;
    result.instructions=code->ops.size();
    if (!code->partial.empty()) result.partial=code->partial;
    if (code->overlapping) note_incomplete(result.partial,"overlapping instruction streams");
    if (code->resume) note_incomplete(result.partial,"body analysis limit");
    if (code->switch_limited) note_incomplete(result.partial,"switch domain incomplete");
    std::string returns;
    append_return_gap(returns,image,code->ops);
    if (!returns.empty()) note_incomplete(result.partial,returns.substr(2));
    TailEdges tails(image,range,*code);
    std::unordered_set<U32> switches,strings,targets;
    for (const auto &[ip,table]:code->switches) if (!table.targets.empty()) switches.insert(ip);
    for (const auto &[ip,table]:code->byte_tables) switches.insert(ip);
    for (const auto &[ip,table]:code->conditional_tables)
        if (table.preview.count || !table.selected.empty()) switches.insert(ip);
    for (const auto &op:code->ops) {
        if (op.flow==Flow::Call) ++result.calls;
        if (op.flow==Flow::Jump) {
            const auto tail=tails.classify(op);
            if (tail==TailEdge::Direct) ++result.calls;
            if (tail==TailEdge::Unverified) note_incomplete(result.partial,"unverified tail transfer");
        }
        const auto bytes=image.at(op.ip,true);
        ZydisDecodedInstruction decoded;
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&decoded,operands)) ||
            decoded.length!=op.length || decoded.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (shape) shape->observe(image,op,decoded,operands);
        for (unsigned j=0;j<decoded.operand_count_visible;++j) {
            const auto at=xref::static_address(image,op.ip,decoded,operands[j]);
            if (!at || strings.contains(*at)) continue;
            const auto literal=image.literal(*at);
            if (!literal.empty()) strings.insert(*at);
            if (!data || operands[j].type!=ZYDIS_OPERAND_TYPE_MEMORY || targets.contains(*at)) continue;
            if (targets.size()>=context_rows_per_source) { data->limited=true; continue; }
            targets.insert(*at);
            auto text="data 0x"+hex_rva(*at);
            if (auto name=debug::label(image,*at,false,256); !name.empty()) text+=" "+name;
            if (!literal.empty()) text+=" "+literal;
            data->rows.push_back({op.ip,std::move(text)});
        }
    }
    if (data && has_stack_dispatch(code->switches))
        for (auto &row:data->rows) row.text.append(" ").append(stack_dispatch_assumption);
    result.switches=static_cast<U32>(switches.size());
    if (shape && !code->overlapping) *hint=shape->text(code->switches);
    result.strings=static_cast<U32>(strings.size());
    return result;
}

NativeAnswer function_summary(const Image &image,FlowSession &flow,const NativeRequest &request,ExceptionCache *exceptions,ContextData *data) {
    NativeAnswer answer;
    const auto at=image.resolve(request.location.empty() ? View("entry") : request.location);
    if (!at || image.at(*at,true).empty()) {
        answer.error="expected executable function address or symbol";
        return answer;
    }
    const auto owner=image.function_home(*at);
    const auto range=owner ? FlowRange{owner->first,owner->second} : FlowRange{*at,{}};
    std::string hint;
    auto metrics=function_metrics(image,flow,range,data,&hint);
    auto raw=image.display_name(range.start,1024);
    if (raw.empty()) raw=debug::label(image,range.start,true,256);
    auto name=short_symbol(raw);
    if (name.empty()) name=raw.empty() ? "sub_"+hex_rva(range.start) : raw;
    std::string label=name+" "+(metrics.size ? std::to_string(metrics.size)+" B" : "size=unknown")+
        (image.sysv_abi() ? " SysV AMD64" : " Win64");
    const auto count=[&](U32 n) { return metrics.measured ? std::to_string(n) : "unknown"; };
    label+=" calls="+count(metrics.calls)+" strings="+count(metrics.strings)+" switches="+count(metrics.switches);
    if (const auto runtime=image.runtime_piece(range.start);runtime && exception_key(image,*runtime)) {
        if (exceptions) {
            const auto &eh=exceptions->get(*runtime,true);
            label+=" EH="+(eh.format.empty() ? std::string("present") : eh.format)+
                   " paths="+std::to_string(eh.paths.size());
            if (!eh.trusted() || eh.split_incomplete || std::ranges::any_of(eh.paths,[](const auto &p) {
                    return p.pc_incomplete || p.exits_incomplete;
                })) note_incomplete(metrics.partial,"exception paths incomplete");
        } else label+=" EH=present";
    } else label+=" EH=none observed";
    if (!hint.empty()) label+=" ["+hint+"]";
    if (!owner) note_incomplete(metrics.partial,"function bounds unverified");
    if (!metrics.partial.empty()) label+=" (partial: "+metrics.partial+")";
    answer.scope="function summary; calls include verified direct tails; strings count directly referenced literals";
    if (!metrics.partial.empty()) answer.scope+="; partial: "+metrics.partial;
    if (!request.skip && request.limit) {
        auto &row=answer.lines.emplace_back(NativeLine{range.start,std::move(label)});
        row.raw_name=std::move(raw);
    } else answer.limited=!request.skip;
    return answer;
}

NativeAnswer string_page(const Image &image,const NativeRequest &request,ReferenceIndex *index,
                         const std::filesystem::path &cache) {
    NativeAnswer answer;
    answer.scope="null-terminated ASCII and UTF-16LE strings; refs count direct references to the start";
    std::vector<StringRow> strings;
    bool scan_limited=false;
    std::size_t scanned=0;
    const auto &filter=request.location;
    const auto scan=[&](U32 base,Bytes bytes,unsigned unit,unsigned alignment) {
        for (std::size_t begin=alignment,pos=alignment;pos+unit<=bytes.size();pos+=unit) {
            if (printable(bytes[pos]) && (unit==1 || !bytes[pos+1])) continue;
            const auto length=(pos-begin)/unit;
            if (length && length>=request.min_length && length<=request.max_length && !bytes[pos] &&
                (unit==1 || !bytes[pos+1])) {
                const auto contents=bytes.subspan(begin,pos-begin);
                const auto text=[&]() {
                    std::string narrow;
                    if (unit==1) return std::string(reinterpret_cast<const char *>(contents.data()),length);
                    narrow.reserve(length);
                    for (std::size_t i=0;i<contents.size();i+=2) narrow+=char(contents[i]);
                    return narrow;
                };
                if ((filter.empty() || filter=="*" || matches(text(),filter)) && begin<=UINT32_MAX-base) {
                    if (strings.size()>=max_string_rows) { scan_limited=true; return; }
                    strings.push_back({base+static_cast<U32>(begin),static_cast<U32>(length),0,contents,unit==2});
                }
            }
            begin=pos+unit;
        }
    };
    for (const auto &section:image.pe.sections) {
        if (scan_limited) break;
        if (!(section.characteristics&section_read) || (section.characteristics&section_exec) || section.missing_raw_pointer)
            continue;
        const auto actual=std::min<std::size_t>(image.physical_at(section.rva).size(),section.file_bytes(image.bytes.size()));
        const auto bytes=image.physical_at(section.rva).first(std::min<std::size_t>(actual,max_string_scan_bytes-scanned));
        for (const auto unit:{1u,2u}) {
            for (unsigned alignment=0;alignment<unit && !scan_limited;++alignment) scan(section.rva,bytes,unit,alignment);
        }
        scanned+=bytes.size();
        if (bytes.size()<actual) scan_limited=true;
    }
    std::sort(strings.begin(),strings.end(),[](const auto &a,const auto &b) {
        if (a.at!=b.at) return a.at<b.at;
        return a.wide>b.wide;
    });
    // A single character at the head of a wide string also looks like
    // a null-terminated ASCII byte. Keep the longer observation.
    strings.erase(std::unique(strings.begin(),strings.end(),[](const auto &a,const auto &b) {return a.at==b.at;}),strings.end());
    if (index && (request.min_refs || request.sort==NativeSort::Refs)) {
        // Bulk lookups share one in-memory index and avoid repeated disk validation.
        for (auto &row:strings) row.refs=reference_count(image,*index,{},row.at,answer.partial_xref);
        std::erase_if(strings,[&](const auto &row) {return row.refs<request.min_refs;});
    }
    if (request.sort==NativeSort::Size || request.sort==NativeSort::Refs) {
        std::stable_sort(strings.begin(),strings.end(),[&](const auto &a,const auto &b) {
            return request.sort==NativeSort::Size ? a.length>b.length : a.refs>b.refs;
        });
    }
    const auto first=std::min<std::size_t>(request.skip,strings.size());
    const auto last=first+std::min<std::size_t>(request.limit,strings.size()-first);
    for (auto i=first;i<last;++i) {
        const auto &row=strings[i];
        const bool ranked=request.min_refs || request.sort==NativeSort::Refs;
        bool partial=false;
        const auto count=index ? ranked ? row.refs : reference_count(image,*index,cache,row.at,partial) : 0;
        answer.partial_xref|=partial;
        const bool complete=index && !(ranked ? answer.partial_xref : partial);
        std::string label=row.wide ? "utf16le " : "ascii ";
        label+=std::to_string(row.length)+(complete || !index ? " chars refs=" : " chars refs>=");
        if (!index) label+="unknown";
        if (index) label+=std::to_string(count);
        label+=" \""+string_text(row.bytes,row.wide,preview_bytes)+(row.length>preview_bytes ? "...\"" : "\"");
        answer.lines.push_back({row.at,std::move(label)});
    }
    if (scan_limited) answer.scope+="; partial string scan (budget reached)";
    answer.limited=scan_limited || last<strings.size();
    return answer;
}

NativeAnswer section_page(const Image &image,const NativeRequest &request) {
    struct Row { NativeLine line; U32 size; };
    std::vector<Row> sections;
    const auto add=[&](View name,U32 at,U32 size,const PeSection &mapping) {
        if (!matches(name,request.location)) return;
        const auto flags=mapping.characteristics;
        const std::string mode{flags&section_read ? 'r' : '-',flags&section_write ? 'w' : '-',flags&section_exec ? 'x' : '-'};
        const auto offset=at>=mapping.rva ? at-mapping.rva : 0;
        const auto backed=mapping.file_bytes(image.bytes.size());
        auto text=std::string(name)+" "+mode+" size=0x"+hex_rva(size)+" file_size=0x"+
                  hex_rva(offset<backed ? std::min(size,backed-offset) : 0);
        if (offset<backed && !mapping.missing_raw_pointer) text+=" file_offset=0x"+hex_rva(mapping.raw_offset+offset);
        sections.push_back({{at,std::move(text)},size});
    };
    if (image.is_elf() && !image.symbols->sections.empty()) {
        for (const auto &section:image.symbols->sections) {
            const auto mapping=std::ranges::find_if(image.pe.sections,[&](const auto &segment) {
                return section.rva>=segment.rva && section.rva-segment.rva<segment.virtual_bytes();
            });
            if (mapping!=image.pe.sections.end()) add(section.name,section.rva,section.size,*mapping);
        }
    } else for (const auto &section:image.pe.sections)
        add(section.name,section.rva,section.virtual_bytes(),section);
    std::sort(sections.begin(),sections.end(),[&](const auto &a,const auto &b) {
        if (request.sort==NativeSort::Size && a.size!=b.size) return a.size>b.size;
        if (a.line.rva!=b.line.rva) return a.line.rva<b.line.rva;
        return a.line.text<b.line.text;
    });
    NativeAnswer answer;
    answer.scope="mapped sections";
    std::vector<NativeLine> rows;
    rows.reserve(sections.size());
    for (auto &section:sections) rows.push_back(std::move(section.line));
    page(answer,request,rows);
    return answer;
}
}
