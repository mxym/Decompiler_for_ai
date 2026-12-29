#pragma once

#include "native_image.hpp"

namespace dfa::native {
// The exception directory can be much larger than a local decode window.
// A short window is not a short directory. Locate only the 12-byte rows
// actually probed by binary search or visited by a reference scan.
class RuntimeTable {
    const Image &image;
    std::span<const std::uint8_t> head;
    std::size_t length;
public:
    explicit RuntimeTable(const Image &input) : image(input) {
        const auto &dir=image.pe.exception;
        head=image.at(dir.rva);
        length=std::min<std::size_t>(head.size(),dir.size);
        if (image.windows && length<dir.size)
            length=std::min(dir.size,image.available_end(dir.rva,head.size())-dir.rva);
    }
    struct Metadata {
        bool chained=false;
        std::optional<Image::RuntimePiece> handler;
    };
    Metadata metadata(std::uint32_t begin,std::uint32_t end,std::uint32_t unwind) const;
    std::size_t size() const { return length; }
    std::size_t count() const { return length/12; }
    std::size_t after(std::uint32_t rva) const;
    Metadata metadata_at(std::size_t i) const;
    const std::uint8_t *row(std::size_t i) const {
        const auto offset=i*12;
        if (offset+12<=head.size()) return head.data()+offset;
        // A complete row lies in the same verified, unbroken virtual run.
        return image.at(image.pe.exception.rva+static_cast<std::uint32_t>(offset)).data();
    }
};
} // namespace dfa::native
