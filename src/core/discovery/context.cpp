#include "catalog_discovery.hpp"
#include "container_summary.hpp"
#include "../native_function.hpp"

namespace dfa::native::discovery {
namespace {
std::string evidence(const NativeLine &row) {
    // These qualify the observed access only. No inferred member type,
    // object extent, dynamic reachability or disjointness is asserted.
    using Field=NativeLine::Field;
    if (row.field==Field::Conflicting) return "field[overlap] ";
    if (row.field==Field::Conditional) return row.forwarded ? "field[via,conditional] " : "field[conditional] ";
    if (row.forwarded) return "field[via,possible] ";
    return row.field==Field::Observed ? "field[observed] " : "field[candidate] ";
}
}

NativeAnswer context_page(const Image &image,FlowSession &flow,const NativeRequest &request,
                          ExceptionCache &exceptions,const SessionLookup &query) {
    NativeAnswer result;
    auto location=request.location.substr(sizeof("context:")-1);
    if (location.empty() || !request.from.empty() || request.function_batch) {
        result.error="context: requires one function address without --from";
        return result;
    }
    ContextData data;
    result=function_summary(image,flow,{NativeMode::FunctionSummary,location,1,0,{}},&exceptions,&data);
    if (!result.error.empty() || result.lines.empty()) return result;
    const auto root=result.lines.front().rva;
    const auto addr="0x"+hex_rva(root);
    // The card carries the summary counts. Avoid repeating identical
    // qualifications from the two requests, especially long EH descriptions.
    const auto summary=result.scope;
    result.scope="local context; field access evidence only";
    if (const auto gap=summary.find("; partial:");gap!=summary.npos) result.scope+=summary.substr(gap);
    std::vector<std::string> scopes;
    const auto qualify=[&](std::string_view scope) {
        while (!scope.empty()) {
            const auto stop=scope.find("; ");
            const auto part=scope.substr(0,stop);
            if (!part.empty() && std::ranges::find(scopes,part)==scopes.end()) {
                scopes.emplace_back(part);
                result.scope+="; ";
                result.scope+=part;
            }
            if (stop==scope.npos) break;
            scope.remove_prefix(stop+2);
        }
    };
    // Do not create a reverse index for a local view. The same continuation
    // is offered on an empty cache and after an unrelated xref search.
    result.lines.push_back({root,"callers unqueried: --xref=call:"+addr});
    auto collect=[&](NativeMode mode,std::string label) {
        NativeRequest child{mode,addr,context_rows_per_source,0,{}};
        child.overview=false;
        auto part=query(child);
        if (!part.error.empty()) {
            result.scope+="; partial: "+label+" "+part.error;
            part.lines.clear();
        } else {
            // Retain child scopes in full: they can contain EH, conditional
            // aliasing, metadata and budget qualifications at the same time.
            qualify(part.scope);
            if (part.limited) result.scope+="; partial: use --"+label+"="+addr+" --native-skip="+
                                            std::to_string(context_rows_per_source);
        }
        return std::move(part.lines);
    };
    auto fields=collect(NativeMode::Fields,"fields");
    auto calls=collect(NativeMode::Calls,"calls");
    if (data.limited) result.scope+="; partial: data reference limit, see --asm=func:"+addr;
    auto emit=[&](NativeLine &line,std::string prefix) {
        line.text.insert(0,prefix);
        result.lines.push_back(std::move(line));
    };
    // Apply the external page after grouping. Each source has already
    // consumed its independent quota, including for resume requests.
    auto declarations=container_summary(image,root,request.mode==NativeMode::Decompile);
    if (!declarations.empty()) result.scope+="; declared container types";
    for (auto &item:declarations)
        result.lines.push_back(std::move(item));
    for (auto &field:fields) emit(field,evidence(field));
    for (auto &call:calls) emit(call,"call site ");
    for (auto &row:data.rows) result.lines.push_back(std::move(row));
    const auto start=std::min<std::size_t>(request.skip,result.lines.size());
    const auto end=start+std::min<std::size_t>(result.lines.size()-start,request.limit);
    result.limited=end<result.lines.size();
    result.lines.resize(end);
    result.lines.erase(result.lines.begin(),result.lines.begin()+start);
    return result;
}
}
