#pragma once

#include "dfa/pe.hpp"
#include <algorithm>
#include <charconv>
#include <limits>
#include <mutex>
#include <optional>
#include <string_view>

namespace dfa::native {
struct Image {
    std::span<const std::uint8_t> bytes;
    PeDirectoryInfo import_directory;
    PeXrefDirectories xref_dirs;
    PeInfo pe;

    // Built on the first RIP-relative indirect call/jump in the session.
    struct ImportRange {
        std::uint32_t first, lookup, name, count;
    };
    mutable std::optional<std::vector<ImportRange>> imports;
    mutable std::once_flag import_once;
    std::string import_slot_name(std::uint32_t slot) const;

    explicit Image(std::span<const std::uint8_t> data) : bytes(data), pe(read_pe_layout(data, &import_directory, &xref_dirs)) {}

    std::span<const std::uint8_t> at(std::uint32_t rva, bool executable = false) const {
        if (rva >= pe.image_size)
            return {};
        for (const auto &section : pe.sections) {
            if (rva < section.rva || (executable && !(section.characteristics & 0x20000000u)))
                continue;
            const auto delta = rva - section.rva;
            const auto span = section.vsize ? std::min(section.raw_size, section.vsize) : section.raw_size;
            if (delta >= span)
                continue;
            const auto offset = std::uint64_t(section.raw_offset) + delta;
            if (offset >= bytes.size())
                return {};
            const auto count = std::min<std::uint64_t>({span - delta, bytes.size() - offset, pe.image_size - rva});
            return bytes.subspan(static_cast<std::size_t>(offset), static_cast<std::size_t>(count));
        }
        return {};
    }

    bool contiguous_code(std::uint32_t start, std::size_t length) const {
        const auto end = std::uint64_t(start) + length;
        return std::none_of(pe.sections.begin(), pe.sections.end(), [&](const auto &section) {
            return (section.characteristics & 0x20000000u) && section.rva > start && section.rva < end;
        });
    }

    std::optional<std::uint32_t> from_va(std::uint64_t va) const {
        if (va < pe.image_base || va - pe.image_base >= pe.image_size)
            return {};
        return static_cast<std::uint32_t>(va - pe.image_base);
    }

    std::optional<std::uint32_t> resolve(std::string_view value) const {
        if (value == "entry")
            return pe.entry_rva;
        // Pseudo-C displays image-relative symbols that can be pasted back
        // into a query even when the preferred PE base is unusually low.
        const bool label = value.starts_with('L');
        const bool symbol = label || value.starts_with("sub_") || value.starts_with("fn_") || value.starts_with("image+");
        if (label) {
            value.remove_prefix(1);
            if (value.ends_with(':')) value.remove_suffix(1);
        } else if (symbol) {
            value.remove_prefix(value.starts_with("sub_") ? 4 : value.starts_with("fn_") ? 3 : 6);
        }
        const bool offset = !symbol && value.starts_with("off:");
        const bool va = !symbol && value.starts_with("va:");
        const bool explicit_rva = !symbol && (value.starts_with("rva:") || value.starts_with("+0x") || value.starts_with("+0X"));
        if (symbol && value.empty()) return {};
        if (value.starts_with('+') && explicit_rva)
            value.remove_prefix(1);
        else if (offset || va || explicit_rva)
            value.remove_prefix(value.find(':') + 1);
        if (value.starts_with("0x") || value.starts_with("0X"))
            value.remove_prefix(2);
        std::uint64_t n = 0;
        const auto result = std::from_chars(value.data(), value.data() + value.size(), n, 16);
        if (result.ec != std::errc{} || result.ptr != value.data() + value.size())
            return {};
        if (va)
            return from_va(n);
        if (!offset) {
            if (n < pe.image_size)
                return static_cast<std::uint32_t>(n);
            return explicit_rva || symbol ? std::nullopt : from_va(n);
        }
        if (n >= bytes.size())
            return {};
        for (const auto &section : pe.sections) {
            if (n < section.raw_offset || n - section.raw_offset >= section.raw_size)
                continue;
            const auto rva = section.rva + (n - section.raw_offset);
            if (rva < pe.image_size && !at(static_cast<std::uint32_t>(rva)).empty())
                return static_cast<std::uint32_t>(rva);
        }
        return {};
    }
};
} // namespace dfa::native
