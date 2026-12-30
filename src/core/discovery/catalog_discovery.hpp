#pragma once

#include "../native_flow.hpp"

namespace dfa::native {
class ReferenceIndex;
struct ExceptionCache;

namespace discovery {
inline constexpr unsigned max_ranked_function_bodies=8192;
inline constexpr unsigned max_ranked_instructions=1u<<20;
// Bounds a first-passage string directory, including nonmatching input.
inline constexpr unsigned max_string_scan_bytes=64u<<20;
inline constexpr unsigned max_string_rows=16384;

struct FunctionMetrics {
    std::uint32_t size=0,calls=0,strings=0,switches=0;
    std::string partial;
    std::size_t instructions=0;
    bool measured=false;
};

bool matches(std::string_view name,std::string_view filter);
std::uint32_t reference_count(const Image &image,ReferenceIndex &index,const std::filesystem::path &cache,
                              std::uint32_t target,bool &partial);
// Bound each context source independently to avoid a calls-heavy function
// crowding out field evidence. Beyond 64 rows refer to the original query.
inline constexpr unsigned context_rows_per_source=64;
struct ContextData {
    std::vector<NativeLine> rows;
    bool limited=false;
};
FunctionMetrics function_metrics(const Image &image,FlowSession &flow,FlowRange range,ContextData *data=nullptr,
                                 std::string *hint=nullptr);
NativeAnswer function_summary(const Image &image,FlowSession &flow,const NativeRequest &request,ExceptionCache *exceptions,
                              ContextData *data=nullptr);
NativeAnswer context_page(const Image &,FlowSession &,const NativeRequest &,ExceptionCache &,const SessionLookup &);
NativeAnswer string_page(const Image &image,const NativeRequest &request,ReferenceIndex *index,
                        const std::filesystem::path &cache);
NativeAnswer section_page(const Image &image,const NativeRequest &request);
}
}
