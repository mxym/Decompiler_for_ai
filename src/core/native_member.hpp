#pragma once
#include "dfa/native_query.hpp"
#include "dfa/mapped_file.hpp"
#include <span>

namespace dfa::native {
struct StoredMember {
    const MappedFile &archive;
    std::size_t offset;
    std::span<const std::uint8_t> bytes;
    bool read(std::size_t pos, std::span<std::uint8_t> out) const {
        return pos <= bytes.size() && out.size() <= bytes.size() - pos && archive.read_at(offset + pos, out);
    }
};
using MemberVisitor =
    std::function<NativeAnswer(const std::filesystem::path &, const StoredMember *, std::uint32_t crc, std::string_view name)>;
NativeAnswer with_zip_member(const std::filesystem::path &archive, std::uint32_t member, std::uint64_t inflate_limit,
                             bool direct_stored, const MemberVisitor &visit);
} // namespace dfa::native
