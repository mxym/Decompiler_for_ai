#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"
#include <array>
#include <memory>

namespace dfa::native {
// Extra work only after a verified jump into an inherited cold frame.
// The same budget covers all siblings and all nested landing pads.
inline constexpr unsigned split_landing_budget=16384;
struct ExceptionMetadataBudget {
    // FH4 nested display is bounded independently of ordinary root discovery.
    static constexpr unsigned fh4_frames=4, fh4_children=24, fh4_inline=2, fh4_inline_bytes=240;
    // Maximum combined CIE/FDE bytes and remembered CFI states on one query.
    static constexpr unsigned cfi_bytes=4096, cfi_state_depth=16;
};
std::uint32_t exception_key(const Image &,const Image::RuntimePiece &);
// A fragment or a secondary piece does not own the primary landing edges.
inline bool primary_range(const Image::RuntimePiece &p,std::uint32_t start,std::optional<std::uint32_t> end) {
    return p.entry==start && p.begin==start && p.end==end && p.entry_end==end;
}
struct CFGExceptionEdges;
struct ExceptionPaths {
    struct Path {
        std::uint32_t entry;
        std::string kind, detail;
        // One protected PC range uses [begin,end). Disjoint intervals use
        // ranges instead. Empty and zero means no PC range is known.
        std::uint32_t begin=0, end=0, filter=0;
        // FH4 encodes zero to two resumes. FH3 can return a different
        // address on each verified path through one catch funclet.
        std::vector<std::uint32_t> continuations;
        std::vector<std::pair<std::uint32_t,std::uint32_t>> ranges;
        bool pc_incomplete=false, exits_incomplete=false;
        // Child actions belong to the catch funclet's own physical frame.
        // They are shown by handlers and never seed the parent's CFG.
        std::vector<Path> nested;
        bool nested_parent_unverified=false;
        bool mapped() const { return end || !ranges.empty(); }
        bool protects(std::uint32_t at) const;
        bool resumes_at(std::uint32_t at) const;
        std::string text(bool inline_nested=false) const;
    };
    std::string format;
    std::vector<Path> paths;
    bool gnu_roots = false;
    bool seh_roots = false;
    bool msvc_roots = false;
    // Actual handler actions, independent of the amount of text requested.
    bool cleanup_only = false;
    bool split_incomplete = false;
    // Descriptive CFI rows (e.g., a return-address rule), independent of
    // language-specific handler actions and protected-call activation.
    std::vector<Path> unwind_notes;
    bool unwind_incomplete=false;
    bool trusted() const { return gnu_roots || seh_roots || msvc_roots; }
    std::shared_ptr<const CFGExceptionEdges> graph_edges() const;
    std::string scope() const;
    NativeAnswer page(unsigned limit,unsigned skip) const;
};
ExceptionPaths elf_exception_paths(const Image &image,std::uint32_t entry,std::uint32_t end,bool details=false);
ExceptionPaths elf_body_paths(const Image &image,std::uint32_t entry,std::uint32_t end);
bool inherited_landing(const Image &,const Image::RuntimePiece &hot,const Image::RuntimePiece &cold);
std::optional<std::pair<std::uint32_t,std::uint32_t>>
primary_mingw_frame(const Image &image,const Image::RuntimePiece &cold);
// One pass over one image's .pdata. Only cache personality identities:
// protected ranges, filters, and targets must validate for each owner.
struct ExceptionRootScan {
    enum class Language : std::uint8_t;
    struct Personality {
        Language language;
        std::uint8_t gate; // Bits tested in the owning row's HandlerData, zero for a direct handler.
        bool scopes;
        std::uint32_t forwarded;
        Personality(Language lang={},std::uint8_t bits=0,bool table=false,std::uint32_t callee=0)
            : language(lang),gate(bits),scopes(table),forwarded(callee) {}
    };
    explicit ExceptionRootScan(const Image &im) : image(im) {}
    ExceptionPaths get(const Image::RuntimePiece &piece,bool known_gnu);
    ExceptionPaths gnu_cleanup(const Image::RuntimePiece &piece);
    ExceptionPaths describe(const Image::RuntimePiece &piece,bool details);
    std::vector<std::uint32_t> split_entries(const Image::RuntimePiece &cold);
private:
    friend struct ExceptionCache;
    Language identify(const Image::RuntimePiece &piece);
    const Image &image;
    std::array<std::pair<std::uint32_t,Personality>,8> handlers;
    std::size_t next=0;
};
struct ExceptionCache {
    explicit ExceptionCache(const Image &image) : scan(image) {}
    // Body views can include a sibling's intervals. A handlers request
    // always describes the physical record, in either order of access.
    const ExceptionPaths &get(const Image::RuntimePiece &piece,bool details=false) {
        if (entry!=piece.entry || data!=piece.handler_data || detailed!=details) {
            detailed=details;
            paths=!details && scan.image.is_elf() ? elf_body_paths(scan.image,piece.entry,piece.entry_end) :
                  scan.image.is_elf() ? elf_exception_paths(scan.image,piece.entry,piece.entry_end,true) :
                  scan.describe(piece,details);
            entry=piece.entry;
            data=piece.handler_data;
        }
        return paths;
    }
    std::span<const std::uint32_t> split_entries(const Image::RuntimePiece &cold) {
        if (cold.entry!=split_entry) {
            incoming=scan.split_entries(cold);
            split_entry=cold.entry;
        }
        return incoming;
    }
private:
    std::uint32_t split_entry=0;
    std::vector<std::uint32_t> incoming;
    ExceptionRootScan scan;
    std::optional<std::uint32_t> entry;
    std::uint32_t data=0;
    bool detailed=false;
    ExceptionPaths paths;
};
} // namespace dfa::native
