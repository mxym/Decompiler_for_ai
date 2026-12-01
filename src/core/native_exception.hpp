#pragma once
#include "native_image.hpp"
#include "dfa/native_query.hpp"

namespace dfa::native {
struct ExceptionPaths {
    struct Path { std::uint32_t entry; std::string kind, detail; };
    std::string format;
    std::vector<Path> paths;
    bool gnu_roots = false;
    NativeAnswer page(unsigned limit,unsigned skip) const;
};
ExceptionPaths exception_paths(const Image &image,const Image::RuntimePiece &piece,bool known_gnu=false);
struct ExceptionCache {
    std::optional<std::uint32_t> entry;
    ExceptionPaths paths;
    const ExceptionPaths &get(const Image &image,const Image::RuntimePiece &piece) {
        if (entry!=piece.entry) { paths=exception_paths(image,piece); entry=piece.entry; }
        return paths;
    }
};
} // namespace dfa::native
