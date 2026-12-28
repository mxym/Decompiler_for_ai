#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"
#include <array>

namespace dfa::native {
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
    };
    std::string format;
    std::vector<Path> paths;
    bool gnu_roots = false;
    bool seh_roots = false;
    bool msvc_roots = false;
    // Actual handler actions, independent of the amount of text requested.
    bool cleanup_only = false;
    NativeAnswer page(unsigned limit,unsigned skip) const;
};
// One pass over one image's .pdata. Only cache personality identities:
// protected ranges, filters, and targets must validate for each owner.
struct ExceptionRootScan {
    enum class Language : std::uint8_t;
    struct Personality {
        Language language;
        std::uint8_t gate; // Bits tested in the owning row's HandlerData, zero for a direct handler.
        Personality(Language lang={},std::uint8_t bits=0) : language(lang),gate(bits) {}
    };
    explicit ExceptionRootScan(const Image &im) : image(im) {}
    ExceptionPaths get(const Image::RuntimePiece &piece,bool known_gnu);
    ExceptionPaths describe(const Image::RuntimePiece &piece,bool details);
    std::vector<std::uint32_t> split_entries(const Image::RuntimePiece &cold);
private:
    Language identify(const Image::RuntimePiece &piece);
    const Image &image;
    std::array<std::pair<std::uint32_t,Personality>,8> handlers;
    std::size_t next=0;
};
struct ExceptionCache {
    explicit ExceptionCache(const Image &image) : scan(image) {}
    // Body views consume only roots and protected intervals on MinGW.
    // A later handlers request upgrades the same entry to the full view.
    const ExceptionPaths &get(const Image::RuntimePiece &piece,bool details=false) {
        if (entry!=piece.entry || data!=piece.handler_data || (details && deferred)) {
            paths=scan.describe(piece,details);
            entry=piece.entry;
            data=piece.handler_data;
            deferred=!details && paths.gnu_roots;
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
    bool deferred=false;
    ExceptionPaths paths;
};
} // namespace dfa::native
