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
    NativeAnswer page(unsigned limit,unsigned skip) const;
};
ExceptionPaths exception_paths(const Image &image,const Image::RuntimePiece &piece,bool known_gnu=false);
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
private:
    const Image &image;
    std::array<std::pair<std::uint32_t,Personality>,8> handlers{};
    std::size_t next=0;
};
struct ExceptionCache {
    std::optional<std::uint32_t> entry;
    ExceptionPaths paths;
    const ExceptionPaths &get(const Image &image,const Image::RuntimePiece &piece) {
        if (entry!=piece.entry) { paths=exception_paths(image,piece); entry=piece.entry; }
        return paths;
    }
};
} // namespace dfa::native
