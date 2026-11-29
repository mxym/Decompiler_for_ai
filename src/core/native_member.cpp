#include "native_member.hpp"
#include "native_cache.hpp"
#include "dfa/container_ingress.hpp"
#include "dfa/zip_name.hpp"
#include "dfa/zip_directory.hpp"
#include "dfa/mapped_file.hpp"
#include "miniz.h"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdlib>
#include <fstream>
#include <vector>

namespace dfa {
namespace {
// Bound miniz allocations before it reads an untrusted central directory.
struct Zip {
    struct alignas(std::max_align_t) Allocation {
        std::size_t size;
    };
    static constexpr std::size_t budget = 64u << 20;
    std::size_t used = 0;
    mz_zip_archive reader{};
    std::span<const std::uint8_t> bytes;
    std::size_t base = 0;

    static void *resize(void *self, void *ptr, std::size_t count, std::size_t width) {
        auto &total = static_cast<Zip *>(self)->used;
        auto *old = ptr ? static_cast<Allocation *>(ptr) - 1 : nullptr;
        const auto previous = old ? old->size : 0;
        if (width && count > (budget - (total - previous)) / width)
            return nullptr;
        const auto size = count * width;
        auto *block = static_cast<Allocation *>(std::realloc(old, sizeof(Allocation) + size));
        if (!block)
            return nullptr;
        total = total - previous + size;
        block->size = size;
        return block + 1;
    }
    static void *alloc(void *self, std::size_t count, std::size_t width) {
        return resize(self, nullptr, count, width);
    }
    static void release(void *self, void *ptr) {
        if (!ptr)
            return;
        auto *block = static_cast<Allocation *>(ptr) - 1;
        static_cast<Zip *>(self)->used -= block->size;
        std::free(block);
    }
    Zip() {
        reader.m_pAlloc = alloc;
        reader.m_pRealloc = resize;
        reader.m_pFree = release;
        reader.m_pAlloc_opaque = this;
    }
    ~Zip() {
        if (reader.m_pState)
            mz_zip_reader_end(&reader);
    }
    bool open(std::span<const std::uint8_t> source) {
        bytes = source;
        const auto size = zip_detail::reader_size(source);
        const auto init = [&] {
            return mz_zip_reader_init_mem(&reader, bytes.data(), size - base, MZ_ZIP_FLAG_DO_NOT_SORT_CENTRAL_DIRECTORY);
        };
        if (init()) return true;
        const auto prefix = classic_zip_prefix_base(bytes);
        if (!prefix) return false;
        base = static_cast<std::size_t>(*prefix);
        bytes = bytes.subspan(base);
        return init();
    }
    std::string entry(std::uint32_t index, mz_zip_archive_file_stat &info, std::string &name) {
        if (!mz_zip_reader_file_stat(&reader, index, &info))
            return "cannot read central-directory entry for ZIP member " + std::to_string(index);
        const auto offset = info.m_local_header_ofs;
        if (offset > bytes.size() || bytes.size() - offset < 30)
            return "invalid ZIP local header offset";
        if (!zip_detail::read_member_name(bytes, reader.m_central_directory_file_ofs + info.m_central_dir_ofs,
                                          offset, info.m_bit_flag, name))
            return "invalid ZIP member name";
        return {};
    }
};
constexpr auto zip_open_error = "invalid ZIP or central directory exceeded its memory budget";
struct Sink {
    std::ofstream stream;
    std::uint64_t size, written = 0;
    static std::size_t write(void *self, mz_uint64 offset, const void *bytes, std::size_t n) {
        auto &out = *static_cast<Sink *>(self);
        if (offset != out.written || n > out.size - out.written)
            return 0;
        out.stream.write(static_cast<const char *>(bytes), static_cast<std::streamsize>(n));
        if (!out.stream)
            return 0;
        out.written += n;
        return n;
    }
};
struct Scratch {
    std::filesystem::path dir;
    ~Scratch() {
        if (dir.empty())
            return;
        std::error_code ec;
        std::filesystem::remove(dir / "member.bin", ec);
        std::filesystem::remove(dir, ec);
    }
};
bool verify_stored(const native::StoredMember &member, std::uint32_t expected) {
    const auto length = member.bytes.size();
    if (length < (8u << 20)) return mz_crc32(0, member.bytes.data(), length) == expected;
    std::vector<std::uint8_t> buffer(1u << 20);
    mz_ulong crc = 0;
    for (std::size_t pos = 0; pos < length;) {
        const auto count = std::min(buffer.size(), length - pos);
        if (!member.read(pos, std::span(buffer).first(count))) return false;
        crc = mz_crc32(crc, buffer.data(), count);
        pos += count;
    }
    return crc == expected;
}
bool admit(const std::filesystem::path &root, std::uint64_t bytes) {
    constexpr std::uint64_t capacity = UINT64_C(1) << 30;
    if (bytes > capacity) return false;
    std::error_code ec;
    std::size_t files = 0;
    for (std::filesystem::directory_iterator i(root, ec), end; i != end && !ec; i.increment(ec)) {
        if (i->path().extension() != ".bin") continue;
        if (++files >= 512) return false;
        const auto n = i->file_size(ec);
        if (ec || n > capacity - bytes) return false;
        bytes += n;
    }
    return !ec;
}
} // namespace

ZipDirectoryPage list_zip_members(const std::filesystem::path &path, std::uint32_t skip, std::uint32_t limit) {
    ZipDirectoryPage page;
    if (!limit || limit > kZipListMaxRows) {
        page.error = "invalid ZIP page limit";
        return page;
    }
    MappedFile mapped(path);
    Zip zip;
    if (!mapped.valid() || !zip.open(mapped.bytes())) {
        page.error = mapped.valid() ? zip_open_error : mapped.error();
        return page;
    }
    page.total = mz_zip_reader_get_num_files(&zip.reader);
    auto index = std::min(skip, page.total);
    const auto count = std::min(limit, page.total - index);
    constexpr std::size_t name_budget = 64u << 10;
    std::size_t name_bytes = 0;
    while (page.members.size() < count) {
        mz_zip_archive_file_stat info{};
        std::string name;
        page.error = zip.entry(index, info, name);
        if (!page.error.empty()) return page;
        // A single long name still gets a complete row and advances the cursor.
        if (!page.members.empty() && name_bytes + name.size() > name_budget) break;
        name_bytes += name.size();
        page.members.push_back({index, std::move(name), info.m_comp_size, info.m_uncomp_size, info.m_method,
                                bool(info.m_is_directory), bool(info.m_is_encrypted)});
        ++index;
    }
    if (index < page.total) page.next_skip = index;
    return page;
}

namespace native {
NativeAnswer with_zip_member(const std::filesystem::path &archive, std::uint32_t member, std::uint64_t inflate_limit,
                             bool direct_stored, const MemberVisitor &visit) {
    NativeAnswer out;
    MappedFile mapped(archive);
    if (!mapped.valid()) {
        out.error = mapped.error();
        return out;
    }
    Zip zip;
    if (!zip.open(mapped.bytes())) {
        out.error = zip_open_error;
        return out;
    }
    const auto count = mz_zip_reader_get_num_files(&zip.reader);
    if (member >= count) {
        out.error = "ZIP member " + std::to_string(member) + " is out of range (archive contains " +
                    std::to_string(count) + " members)";
        return out;
    }
    mz_zip_archive_file_stat info{};
    std::string name;
    out.error = zip.entry(member, info, name);
    if (!out.error.empty()) return out;
    const auto archive_bytes = zip.bytes;
    const auto offset = info.m_local_header_ofs;
    if (info.m_is_directory || info.m_is_encrypted || !info.m_is_supported) {
        auto end = std::min<std::size_t>(name.size(), 120);
        while (end < name.size() && (static_cast<unsigned char>(name[end]) & 0xc0) == 0x80) --end;
        auto label = name.substr(0, end);
        std::replace_if(label.begin(), label.end(), [](unsigned char c) { return c < 32 || c == 127; }, '?');
        if (end < name.size()) label += "...";
        out.error = "ZIP member " + std::to_string(member) + " (" + label + "): ";
        if (info.m_is_encrypted) out.error += "encrypted member";
        else if (info.m_is_directory) out.error += "directory entry";
        else if (info.m_method != 0 && info.m_method != 8)
            out.error += "unsupported compression method " + std::to_string(info.m_method);
        else out.error += "unsupported ZIP flags " + std::to_string(info.m_bit_flag);
        return out;
    }
    const auto* h = archive_bytes.data() + offset;
    auto u16 = [](const std::uint8_t* s) { return s[0] | unsigned(s[1]) << 8; };
    const auto header_size = 30u + u16(h + 26) + u16(h + 28);
    if (u16(h) != 0x4b50 || u16(h + 2) != 0x0403 || u16(h + 8) != info.m_method ||
        u16(h + 6) != info.m_bit_flag || header_size > archive_bytes.size() - offset ||
        info.m_comp_size > archive_bytes.size() - offset - header_size ||
        (info.m_method == 0 && info.m_comp_size != info.m_uncomp_size)) {
        out.error = "invalid ZIP member header or payload bounds";
        return out;
    }
    const auto start = zip.base + static_cast<std::size_t>(offset) + header_size;
    if (direct_stored && info.m_method == 0) {
        const auto view = mapped.bytes().subspan(start, static_cast<std::size_t>(info.m_comp_size));
        const StoredMember contents{mapped, start, view};
        // Bind a successful full CRC to the same archive identity used
        // for extracted members and to this exact central-directory entry.
        const auto proof = cache_path(archive, mapped.size(),
                                      "stored-crc-v1:" + std::to_string(member) + ":" + std::to_string(start) + ":" +
                                          std::to_string(view.size()) + ":" + std::to_string(info.m_crc32),
                                      CacheStamp::Precise);
        static constexpr std::array<std::uint8_t, 8> verified{'A', 'R', 'Z', 'I', 'P', 'O', 'K', 1};
        MappedFile stamp(proof);
        if (stamp.valid() && std::ranges::equal(stamp.bytes(), verified))
            return visit(archive, &contents, info.m_crc32, name);
        if (!verify_stored(contents, info.m_crc32)) {
            out.error = "member extraction or CRC verification failed";
            return out;
        }
        save_cache(proof, verified);
        return visit(archive, &contents, info.m_crc32, name);
    }
    if (info.m_uncomp_size > inflate_limit) {
        out.error = "ZIP member exceeds --zip-member-bytes extraction budget";
        return out;
    }
    // Read the current central entry before consulting extracted bytes. ZIPs
    // with equal length may be regenerated inside a single filesystem tick.
    const auto purpose = "zip-member-v3:" + std::to_string(member) + ":" + std::to_string(start) + ":" +
                         std::to_string(info.m_comp_size) + ":" + std::to_string(info.m_crc32) + ":" +
                         std::to_string(info.m_method) + ":" + std::to_string(info.m_uncomp_size);
    const auto key = cache_path(archive, mapped.size(), purpose, CacheStamp::Precise);
    std::error_code ec;
    const auto root = key.parent_path().parent_path() / "dfa-members-v1";
    auto file = root / key.filename();
    file.replace_extension(".bin");
    auto complete = [&] {
        return !key.empty() && std::filesystem::is_regular_file(std::filesystem::symlink_status(file, ec)) &&
               std::filesystem::file_size(file, ec) == info.m_uncomp_size && !ec;
    };
    if (complete()) return visit(file, {}, info.m_crc32, name);
    Scratch scratch;
    if (!key.empty()) std::filesystem::create_directories(root, ec);
    auto staging_parent = root;
    bool persistent = !key.empty() && !ec;
    if (!persistent) {
        staging_parent = std::filesystem::temp_directory_path(ec);
        if (ec) {
            out.error = "cannot locate ZIP member staging directory";
            return out;
        }
    }
    const auto nonce = std::chrono::steady_clock::now().time_since_epoch().count();
    for (int i = 0; i < 16; ++i) {
        auto candidate = staging_parent / ("dfa-stage-" + std::to_string(nonce) + "-" + std::to_string(i));
        if (std::filesystem::create_directory(candidate, ec)) {
            scratch.dir = candidate;
            break;
        }
    }
    if (scratch.dir.empty()) {
        out.error = "cannot create member staging directory";
        return out;
    }
    auto temp = scratch.dir / "member.bin";
    Sink sink{std::ofstream(temp, std::ios::binary), info.m_uncomp_size};
    if (!sink.stream || !mz_zip_reader_extract_to_callback(&zip.reader, member, Sink::write, &sink, 0) ||
        sink.written != info.m_uncomp_size) {
        out.error = "member extraction or CRC verification failed";
        return out;
    }
    sink.stream.close();
    if (!sink.stream) {
        out.error = "could not finish writing member";
        return out;
    }
    // Publish only CRC-checked output. At capacity, this query uses the
    // temporary member and releases it on return.
    const auto lock = root / "publishing";
    if (persistent && std::filesystem::create_directory(lock, ec)) {
        if (admit(root, info.m_uncomp_size) && !std::filesystem::exists(file, ec))
            std::filesystem::rename(temp, file, ec);
        std::filesystem::remove(lock, ec);
    }
    return visit(complete() ? file : temp, {}, info.m_crc32, name);
}
} // namespace native
} // namespace dfa
