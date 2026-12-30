#pragma once

#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

namespace dfa::native {
struct Image;

enum class LifecycleSource : std::uint8_t {
    PeTls, PeCrtXi, PeCrtXc, PeCrtXp, PeCrtXt,
    ElfIfunc, ElfIrelative, ElfPreinitArray, ElfInit, ElfInitArray, ElfFini, ElfFiniArray
};

struct LifecycleRoot {
    std::uint32_t rva;
    LifecycleSource source;
    // Callback table cell or relocation destination, when available.
    std::optional<std::uint32_t> slot;
};

struct LifecycleRoots {
    std::vector<LifecycleRoot> entries;
    bool complete=true;
    // These flags let xrefs retain the existing diagnostics for TLS and ELF.
    bool tls_complete=true;
    bool crt_complete=true;
};

std::string_view lifecycle_source_name(LifecycleSource source);
const LifecycleRoots &lifecycle_roots(const Image &image);
bool pe_crt_sentinel(std::string_view name);
} // namespace dfa::native
