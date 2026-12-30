#pragma once
#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <string_view>
#include <string>
#include <vector>

namespace dfa {
struct PeSection {
    std::string name;
    std::uint32_t rva = 0, vsize = 0;
    std::uint64_t raw_offset = 0;
    std::uint32_t raw_size = 0, characteristics = 0;
    bool missing_raw_pointer = false;
    // A dump can split one logical PE section into several captured runs.
    std::uint16_t dump_section = 0;
    std::uint32_t virtual_bytes() const { return vsize ? vsize : raw_size; }
    std::uint32_t file_bytes(std::uint64_t size) const {
        if (raw_offset >= size) return 0;
        const auto available = size - raw_offset;
        const auto n = vsize && vsize < raw_size ? vsize : raw_size;
        return n > available ? static_cast<std::uint32_t>(available) : n;
    }
    std::string_view missing_reason(std::uint32_t offset) const {
        if (dump_section) return "not captured";
        if (missing_raw_pointer) return "raw_offset=0";
        if (!raw_size) return "raw_size=0";
        return offset >= raw_size ? "virtual tail" : "truncated section";
    }
};
struct PeDirectoryInfo {
    bool present = false;
    std::uint32_t rva = 0, size = 0;
};
struct PeXrefDirectories { PeDirectoryInfo exports, tls, load_config, iat, delay_imports, relocations; };
struct PeFileRange {
    std::uint64_t offset = 0, size = 0;
};
struct PeInfo {
    bool valid = false, pe64 = false;
    std::uint16_t machine = 0, subsystem = 0;
    std::uint32_t entry_rva = 0, image_size = 0, headers_size = 0;
    std::uint64_t image_base = 0, overlay_offset = 0, overlay_size = 0;
    std::vector<PeSection> sections;
    PeDirectoryInfo exception, debug;
    // Unlike the other data directories, the security entry stores a file offset.
    PeFileRange certificate;
    std::uint64_t file_image_end = 0;
    std::string error;
    // The complete headers and section bytes suffice for image-only
    // lookups. A symbol/debug stream can also depend on unmapped bytes.
    bool self_contained = false;
};
enum class PeCertificateStatus { Absent, Unverified, Malformed, OutOfBounds, OverlapsImage, Budget };
struct PeFileTail {
    // An attribute certificate table can divide the overlay into two runs.
    std::array<PeFileRange,2> overlay{};
    PeCertificateStatus certificate = PeCertificateStatus::Absent;
    std::size_t certificate_entries = 0;
};
struct PeFileTailBudget {
    // Header-only structural validation reads at most this many 8-byte record
    // headers. Exhaustion keeps the declared interval unclassified.
    static constexpr std::size_t certificate_entries = 4096;
};
PeFileTail read_pe_file_tail(std::span<const std::uint8_t> data, const PeInfo &pe);
struct PeCodeView {
    std::span<const std::uint8_t> guid;
    std::uint32_t age;
    std::string_view path;
};
struct PeCodeViews {
    std::vector<PeCodeView> entries;
    bool incomplete = false;
};
// Views borrow the input mapping. Never follow embedded paths. The plural
// form is for reporting. Local symbol lookup requires a unique identity.
PeCodeViews read_pe_codeviews(std::span<const std::uint8_t> data, const PeInfo &pe);
std::optional<PeCodeView> read_pe_codeview(std::span<const std::uint8_t> data, const PeInfo &pe);
std::string pe_section_label(const PeSection &section);
PeInfo read_pe_layout(std::span<const std::uint8_t> data, PeDirectoryInfo *imports = nullptr,
                      PeXrefDirectories *xref = nullptr);
} // namespace dfa
