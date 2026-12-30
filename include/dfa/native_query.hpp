#pragma once

#include <cstdint>
#include <filesystem>
#include <functional>
#include <optional>
#include <span>
#include <stop_token>
#include <string>
#include <string_view>
#include <vector>

namespace dfa {
bool has_native_entry(std::span<const std::uint8_t> bytes);
inline constexpr std::uint32_t default_native_limit=12;
enum class NativeMode { None, Assembly, References, Branch, Origin, Explain, Decompile, FunctionAssembly, Ghidra,
                        Session, Search, SearchNext, Guards, LinearAssembly, Bytes, Handlers, Calls, Fields,
                        Functions, Exports, Symbols, Switches, List, Strings, Imports, Sections, FunctionSummary };
enum class NativeSort { Address, Size, Refs, Switches, Calls, Strings };

// A text hit can identify bytes in the middle of an instruction. Use
// this one contract for explicit str: offsets and session hit handles.
inline constexpr bool search_instruction(NativeMode mode) {
    return mode==NativeMode::Assembly || mode==NativeMode::Explain || mode==NativeMode::Decompile ||
           mode==NativeMode::Origin || mode==NativeMode::Guards || mode==NativeMode::Branch;
}

struct NativeLine {
    std::uint32_t rva;
    std::string text;
    std::uint32_t reader_entry = UINT32_MAX;
    // Internal. A grouped page has already placed its per-instruction notes.
    bool comments_rendered = false;
    // The optional source groups follow the order of marked lines.
    bool has_sources = false;
    // Some origin rows require a conditional preservation proof. Keep
    // this separate from instruction text until after joins and paging.
    bool needs_array_bounds = false;
    // Keep the actual subscript, including non-contiguous 32-bit indices.
    std::uint32_t state_value = 0;
    std::string raw_name{};
    // Internal provenance, independent of labels or user-provided text.
    enum class Field { None, Observed, Conditional, Conflicting };
    Field field=Field::None;
    bool forwarded=false;
};

// One group per rendered block. Each newline-separated text row owns
// the RVAs up to its exclusive end. Empty rows have no instruction.
struct NativeSourceMap {
    std::vector<std::uint32_t> rvas;
    std::vector<std::uint32_t> ends;
};

struct NativeAnswer {
    std::vector<NativeLine> lines;
    std::string scope;
    std::string error;
    bool limited = false;
    std::optional<std::uint32_t> next_rva;
    bool partial_xref = false;
    struct Hit {
        std::uint64_t offset;
        std::string_view encoding;
        bool mapped = false;
        std::uint32_t size=0;
        std::optional<std::uint32_t> rva{};
        std::uint64_t va=0;
        std::string section{},context{};
        bool segment=false;
        bool captured=false;
    };
    std::vector<Hit> hits;
    bool native_hits = false, partial_search = false;
    std::string requested_address;
    std::vector<NativeAnswer> functions;
    std::optional<std::uint32_t> resume_rva;
    std::string next_address;
    std::string byte_dump;
    unsigned outline_rows = 0;
    // A state row is a conditional expression, even when two rows point
    // to one instruction. Session @N must keep the physical selector.
    std::uint32_t state_origin = UINT32_MAX;
    bool dispatch_directory = false;
    std::vector<std::uint64_t> reader_entries;
    // A branch overview can stop before a long switch listing. Its next
    // page starts at the first unshown body row, even if the preview is empty.
    std::optional<std::uint32_t> preview_body_rows;
    // Internal, exclusive upper bound of a proven empty target interval.
    // Zero when the index cannot rule out a reference at the queried RVA.
    std::uint32_t xref_gap_end = 0;
    // Internal to the Session transport; not written on the wire.
    std::uint64_t direct_call_owner = 0;
    std::optional<std::uint32_t> direct_ref_target = std::nullopt;
    std::optional<std::uint32_t> selected_page_skip = std::nullopt;
    // A separately rooted call has no ordinary-flow handler context.
    bool cleanup_call = false;
    // Physical evidence for a caller: lookup. It is not a body row and
    // does not change the row limit, row numbers, or continuation offset.
    bool caller_lookup = false;
    std::optional<NativeLine> selected_call = std::nullopt;
    std::vector<NativeSourceMap> sources;
    bool src_truncated = false;
    std::string entry_hint{};
    // Conditional previews follow the last ordinary body row.
    std::uint32_t arm_site=0,arm_base=0;
    std::uint32_t rows_consumed(std::uint32_t limit) const {
        return preview_body_rows.value_or(limit-outline_rows);
    }
};

// Call the lookup sequentially inside the visitor. All addresses refer to the
// same open file.
struct NativeRequest {
    NativeMode mode;
    std::string_view location;
    std::uint32_t limit, skip;
    std::string_view from;
    bool describe_memory = false;
    bool overview = true;
    std::span<const std::uint64_t> reader_entries{};
    std::uint64_t selected_reader = 0;
    // A compact continuation can have just one unfinished batch member.
    bool function_batch = false;
    bool terse_blocks = false;
    bool direct_calls = false;
    std::uint64_t direct_call_owner = 0;
    std::optional<std::uint32_t> direct_ref_target = std::nullopt;

    // Collect addresses only for rendered pseudo-code on this request.
    bool source_map = false;
    // Background reference walks must stop before their owning session closes.
    std::stop_token stop{};
    bool hit_details=false;
    bool handler_owner=false;
    // An explicitly selected calls/xref row can point to a data access or
    // an indirect branch. It may select a page, never assert a call edge.
    std::uint32_t selected_instruction=UINT32_MAX;
    bool search_big_endian=false, search_little_endian=false;
    // A session can ask for a retryable response only when a foreground
    // lookup needs the same unfinished background reference index.
    bool pending_xref=false, wait_for_xref=true;
    bool captured_hit=false;
    NativeSort sort=NativeSort::Address;
    std::uint32_t min_length=4, max_length=UINT32_MAX, min_refs=0;
    bool split_blocks=false;

    bool selects_caller() const {
        return (mode==NativeMode::Explain || mode==NativeMode::Origin || mode==NativeMode::Guards) &&
               location.starts_with("caller:");
    }
};
// Reference lookups may run alongside a foreground query within the visitor's
// lifetime. Other queries share interactive state and must be serialized.
using SessionLookup = std::function<NativeAnswer(const NativeRequest &)>;
using SessionVisitor = std::function<NativeAnswer(const SessionLookup &)>;
NativeAnswer visit_native_session(const std::filesystem::path &path, NativeMode mode, const SessionVisitor &visitor,
                                  bool search_ignore_case = false,
                                  const std::filesystem::path &project = {}, std::string_view module = {},
                                  std::string_view initial_location = {}, bool legacy_text=false);
using NativeLookup = std::function<NativeAnswer(std::string_view)>;
using NativeVisitor = std::function<NativeAnswer(const NativeLookup &)>;
NativeAnswer visit_native_queries(const std::filesystem::path &path, NativeMode mode, std::uint32_t limit,
                                  const std::string &from, std::uint32_t skip,
                                  const NativeVisitor &visitor);

NativeAnswer query_native_file(const std::filesystem::path &path, NativeMode mode, const std::string &location,
                               std::uint32_t limit, const std::string &from = {}, std::uint32_t skip = 0);
} // namespace dfa
