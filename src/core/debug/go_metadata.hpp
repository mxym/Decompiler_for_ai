#pragma once

#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <vector>

namespace dfa::native {
struct Image;

struct GoMetadataBudget {
    // Go's linker places buildinfo at the start of a data section or near
    // the front of the first writable LOAD. Stay within that mapped range.
    static constexpr unsigned buildinfo_search_bytes=64u<<10;
    static constexpr unsigned version_bytes=256, module_bytes=1u<<20;
    // Bound bytes inspected by one full header and the independent preview.
    static constexpr unsigned name_bytes=1024, type_links=16384, field_rows=32768;
    static constexpr unsigned visible_types=24, visible_fields=24, visible_build_rows=16;
};

// Also used by Win64 Go symbol discovery as the cheap format gate.
bool go_inline_buildinfo_header(std::span<const std::uint8_t> bytes);

struct GoBuildInfo {
    std::uint32_t rva=0;
    unsigned minor=0;
    std::string_view version,path,module,module_version;
    std::vector<std::string_view> dependencies,settings;
    unsigned dependency_count=0,setting_count=0;
    bool module_incomplete=false;
};
std::optional<GoBuildInfo> read_go_buildinfo(const Image &image,bool full);

struct GoTypeField {
    std::uint32_t rva;
    std::uint64_t offset;
    std::string_view name,type;
    bool embedded;
};
struct GoStructType {
    std::uint32_t rva;
    std::uint64_t size;
    std::string_view name;
    unsigned field_count;
    std::vector<GoTypeField> fields;
};
struct GoTypePreview {
    // An unavailable preview retains its reason. Independently decoded
    // records remain usable when another descriptor is damaged or limited.
    std::string_view status;
    std::uint64_t link_count=0;
    unsigned structs=0;
    std::vector<GoStructType> types;
};
GoTypePreview read_go_types(const Image &image,const GoBuildInfo &build);
} // namespace dfa::native
