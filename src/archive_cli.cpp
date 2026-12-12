#include "archive_cli.hpp"
#include "cli_output.hpp"
#include "dfa/container_ingress.hpp"
#include "dfa/mapped_file.hpp"
#include "dfa/path_utf8.hpp"
#include "dfa/pe.hpp"
#include "dfa/sha256.hpp"
#include <algorithm>
#include <cstring>
#include <fstream>
#include <unordered_set>

namespace dfa::cli {
std::string format_of(std::span<const std::uint8_t> data) {
    if (data.size() >= 2 && data[0] == 'M' && data[1] == 'Z') {
        const auto pe = read_pe_layout(data);
        if (pe.valid) return pe.pe64 && pe.machine == 0x8664 ? "PE64-x86-64" : "PE";
    }
    if (has_strict_zip_eocd(data)) return "ZIP";
    if (data.size() >= 4 && !std::memcmp(data.data(), "\x7f" "ELF", 4)) return "ELF";
    if (data.size() >= 4 && !std::memcmp(data.data(), "\xcf\xfa\xed\xfe", 4)) return "Mach-O";
    if (data.size() >= 8 && !std::memcmp(data.data(), "\0asm\1\0\0\0", 8)) return "Wasm";
    return "data";
}
namespace {
bool real_directory(const std::filesystem::path &dir, std::error_code &ec) {
    const auto status = std::filesystem::symlink_status(dir, ec);
    if (ec || !std::filesystem::is_directory(status)) return false;
#ifdef _WIN32
    const auto flags = GetFileAttributesW(dir.c_str());
    if (flags == INVALID_FILE_ATTRIBUTES || (flags & FILE_ATTRIBUTE_REPARSE_POINT)) return false;
#endif
    return true;
}
bool ensure_directory(const std::filesystem::path &dir) {
    std::error_code ec;
    std::filesystem::create_directory(dir, ec);
    if (ec && ec != std::errc::file_exists) return false;
    return real_directory(dir, ec);
}
bool own_root(const std::filesystem::path &root, const std::filesystem::path &input) {
    std::error_code ec;
    const auto parent = root.parent_path();
    if (!parent.empty()) {
        std::filesystem::create_directories(parent, ec);
        if (ec) return false;
    }
    const bool created = std::filesystem::create_directory(root, ec);
    if (ec || !real_directory(root, ec)) return false;
    const auto marker = root / ".dfa-owner";
    const auto full = std::filesystem::absolute(input, ec);
    if (ec) return false;
    const auto key = path_utf8(full.lexically_normal());
    const auto identity = sha256_bytes({reinterpret_cast<const std::uint8_t *>(key.data()), key.size()});
    if (created) {
        std::ofstream file(marker, std::ios::binary);
        file << identity << '\n';
        file.close();
        return bool(file);
    }
    if (!std::filesystem::is_regular_file(std::filesystem::symlink_status(marker, ec)) || ec) return false;
    std::ifstream file(marker, std::ios::binary);
    std::string line;
    return std::getline(file, line) && line == identity;
}
struct Child {
    std::string name, format;
    NativeAnswer entry;
};
struct Report {
    std::uint64_t members = 0, verified = 0, omitted = 0, bytes = 0;
    bool partial = false;
    std::vector<Child> children;
    std::string first_issue;
    void issue(const std::string &message) {
        partial = true;
        if (first_issue.empty()) first_issue = message;
    }
};
struct Walk {
    const ExtractOptions &opt;
    std::filesystem::path output;
    std::uint64_t remaining;
    std::uint32_t nodes;
    std::unordered_set<std::string> visited;
    Report report;

    std::string archive(std::span<const std::uint8_t> bytes, const std::string &name, const std::string &hash,
                        const std::filesystem::path &dir, unsigned depth) {
        ContainerIngressLimits limits;
        limits.max_input_bytes = std::max<std::uint64_t>(bytes.size(), limits.max_input_bytes);
        limits.max_total_materialized_bytes = opt.bytes;
        limits.max_member_uncompressed_bytes = opt.bytes;
        limits.max_total_declared_uncompressed_bytes = std::max(limits.max_total_declared_uncompressed_bytes, opt.bytes);
        ZipBatchReader reader(bytes, name, hash, limits);
        const auto &info = reader.inventory();
        if (!info.structurally_valid) return info.failure_reason.empty() ? "invalid ZIP" : info.failure_reason;
        if (!depth) report.members = info.member_count;
        if (!ensure_directory(dir)) return "cannot open extraction directory";
        auto batch = reader.extract(dir, remaining, nodes);
        if (!batch.error.empty()) return batch.error;
        remaining -= std::min(remaining, batch.output_bytes);
        remaining -= std::min(remaining, batch.failed_work_bytes);
        nodes -= std::min<std::uint64_t>(nodes, batch.files.size() + std::uint64_t(batch.failed_work_files));
        report.verified += batch.files.size();
        report.bytes += batch.output_bytes;
        report.omitted += batch.omitted_count;
        if (batch.omitted_count || batch.budget_exhausted || !batch.warnings.empty())
            report.issue(batch.warnings.empty() ? "extraction budget reached" : batch.warnings.front());
        if (!opt.recursive) return {};
        for (const auto &file : batch.files) {
            const auto label = name + "!" + file.member_name;
            MappedFile child(file.output_path);
            if (!child.valid()) { report.issue(child.error()); continue; }
            const auto format = format_of(child.bytes());
            if (format == "PE64-x86-64" ||
                ((format=="ELF" || format=="Mach-O") && has_native_entry(child.bytes()))) {
                auto entry = query_native_file(file.output_path, NativeMode::Explain, "entry", 3);
                if (!entry.error.empty()) report.issue(entry.error);
                report.children.push_back({label, format, std::move(entry)});
            } else if (format == "ZIP") {
                report.children.push_back({label, format, {}});
                if (depth >= opt.depth || !nodes || !remaining) { report.issue("recursive budget reached"); continue; }
                if (!visited.insert(file.uncompressed_sha256).second) continue;
                const auto children = output / "children";
                if (!ensure_directory(children) || !ensure_directory(children / file.uncompressed_sha256)) {
                    report.issue("cannot open recursive output directory");
                    continue;
                }
                auto problem = archive(child.bytes(), label, file.uncompressed_sha256,
                                       children / file.uncompressed_sha256 / "members", depth + 1);
                if (!problem.empty()) report.issue(problem);
            } else if (format != "data") report.children.push_back({label, format, {}});
        }
        return {};
    }
};
}
std::string inspect_archive(const std::filesystem::path &path, const ExtractOptions *extract, bool json) {
    if (!extract) {
        auto page = list_zip_members(path, 0, 1);
        if (!page.error.empty()) return page.error;
        if (json) std::cout << "{\"format\":\"ZIP\",\"members\":" << page.total << "}\n";
        else std::cout << "ZIP  " << page.total << " members\n";
        return {};
    }
    MappedFile input(path);
    if (!input.valid()) return input.error();
    if (!has_strict_zip_eocd(input.bytes())) return "input is not a ZIP archive";
    auto root = extract->output;
    if (root.empty()) { root = path; root += ".dfa"; }
    if (!own_root(root, path)) return "output root is unavailable or belongs to another input";
    Walk walk{*extract, root, extract->bytes, extract->nodes, {}, {}};
    const auto identity = sha256_bytes(input.bytes());
    walk.visited.insert(identity);
    auto issue = walk.archive(input.bytes(), path_utf8(path.filename()), identity, root / "members", 0);
    if (!issue.empty()) return issue;
    const auto &r = walk.report;
    if (json) {
        std::cout << "{\"format\":\"ZIP\",\"members\":" << r.members << ",\"verified_files\":" << r.verified
                  << ",\"output_bytes\":" << r.bytes << ",\"omitted\":" << r.omitted
                  << ",\"partial\":" << (r.partial ? "true" : "false")
                  << ",\"output_directory\":\"" << cli_json_escape(path_utf8(root / "members")) << '"';
        if (!r.first_issue.empty()) std::cout << ",\"first_issue\":\"" << cli_json_escape(r.first_issue) << '"';
        if (extract->recursive) {
            std::cout << ",\"children\":[";
            bool comma = false;
            for (const auto &c : r.children) {
                if (comma) std::cout << ',';
                comma = true;
                std::cout << "{\"name\":\"" << cli_json_escape(c.name) << "\",\"format\":\"" << c.format << '"';
                if (!c.entry.lines.empty()) {
                    std::cout << ",\"entry\":[";
                    for (std::size_t i = 0; i < c.entry.lines.size(); ++i) {
                        if (i) std::cout << ',';
                        std::cout << "{\"rva\":" << c.entry.lines[i].rva << ",\"text\":\""
                                  << cli_json_escape(c.entry.lines[i].text) << "\"}";
                    }
                    std::cout << ']';
                }
                std::cout << '}';
            }
            std::cout << ']';
        }
        std::cout << "}\n";
    } else {
        std::cout << r.verified << " files, " << r.bytes << " bytes, " << r.omitted << " omitted\n";
        for (const auto &c : r.children) std::cout << c.format << "  " << c.name << '\n';
        if (!r.first_issue.empty()) std::cout << r.first_issue << '\n';
    }
    return {};
}
} // namespace dfa::cli
