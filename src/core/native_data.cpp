#include "native_image.hpp"
#include "dfa/zip_name.hpp"
#include <bit>
#include <cmath>
#include <cstring>
#include <map>

namespace dfa::native {
// Dump RVAs can be adjacent despite unrelated file offsets. Keep physical
// mappings for byte offsets and searches, but provide a stable lookahead
// across record boundaries when a decoder needs the next instruction.
// Only the last window of a physical fragment needs this slow path.
struct Image::DumpWindows {
    struct Run { std::uint32_t first,end; std::size_t section; };
    std::vector<Run> runs;
    std::mutex lock;
    std::map<std::uint32_t,std::vector<std::uint8_t>> buffers;
    const Run *find(std::uint32_t rva) const {
        const auto it=std::upper_bound(runs.begin(),runs.end(),rva,
            [](auto ip,const auto &run){return ip<run.first;});
        if (it==runs.begin() || it[-1].end<=rva) return nullptr;
        return &it[-1];
    }
};

void Image::prepare_dump_windows() {
    if (dump->continued_to.empty()) return;
    auto pages=std::make_shared<DumpWindows>();
    const auto &s=pe.sections;
    for (std::size_t i=0,j;i<s.size();i=j) {
        j=i+1;
        if (!s[i].raw_size) continue;
        auto end=s[i].rva+s[i].raw_size;
        while (j<s.size() && s[j].raw_size && s[j].rva==end && s[j].dump_section==s[i].dump_section)
            end+=s[j++].raw_size;
        if (j>i+1) pages->runs.push_back({s[i].rva,end,i});
    }
    if (!pages->runs.empty()) windows=std::move(pages);
}

std::uint32_t Image::available_end(std::uint32_t rva,std::size_t available) const {
    if (windows)
        if (const auto run=windows->find(rva)) return run->end;
    return rva+static_cast<std::uint32_t>(available);
}

// A forward scan must not populate a permanent random-access
// buffer at every page boundary. Never extend past the logical run.
std::span<const std::uint8_t> Image::stream_at(std::uint32_t rva,std::uint32_t end,
                                               std::span<std::uint8_t> scratch) const {
    const auto raw=physical_at(rva);
    if (raw.size()>=end-rva) return raw.first(end-rva);
    if (raw.size()>=15 || raw.empty()) return raw;
    const auto n=std::min<std::size_t>(end-rva,scratch.size());
    auto it=std::upper_bound(pe.sections.begin(),pe.sections.end(),rva,
                             [](auto ip,const auto &s){return ip<s.rva;})-1;
    std::size_t copied=0;
    while (copied<n && it!=pe.sections.end() && it->rva<=rva+copied) {
        const auto delta=rva+copied-it->rva;
        if (delta>=it->raw_size) break;
        const auto size=std::min(n-copied,it->raw_size-delta);
        std::memcpy(scratch.data()+copied,bytes.data()+it->raw_offset+delta,size);
        copied+=size;
        ++it;
    }
    return scratch.first(copied);
}

std::span<const std::uint8_t> Image::joined_at(std::uint32_t rva,std::span<const std::uint8_t> raw) const {
    const auto run=windows->find(rva);
    if (!run || run->end-rva<=raw.size()) return raw;
    // Aligned tiles with one tile of lookahead guarantee that even a
    // request for the final byte gets a full inferred-function window.
    // No memory is allocated for holes or for unqueried joins.
    const auto first=std::max(run->first,rva&~(lookahead-1u));
    const auto count=std::min(run->end-first,lookahead*2);
    std::lock_guard guard(windows->lock);
    auto &buffer=windows->buffers[first];
    if (buffer.empty()) {
        // The run was formed only from adjacent, validated section pieces.
        auto it=std::upper_bound(pe.sections.begin()+run->section,pe.sections.end(),first,
                                 [](auto ip,const auto &section){return ip<section.rva;})-1;
        buffer.reserve(count);
        while (buffer.size()<count) {
            const auto delta=first+buffer.size()-it->rva;
            const auto n=std::min(it->raw_size-delta,count-buffer.size());
            const auto *p=bytes.data()+it->raw_offset+delta;
            buffer.insert(buffer.end(),p,p+n);
            ++it;
        }
    }
    return std::span<const std::uint8_t>(buffer).subspan(rva-first);
}

// read_dump_layout already verified ordering and absence of overlap.
// Return the first physical piece of a run so an interior record boundary
// cannot masquerade as the start of a leaf function.
const PeSection *Image::dump_section_at(std::uint32_t rva,std::size_t size) const {
    if (windows) if (const auto run=windows->find(rva))
        return size<=run->end-rva ? &pe.sections[run->section] : nullptr;
    const auto it=std::upper_bound(pe.sections.begin(),pe.sections.end(),rva,
                                   [](auto ip,const auto &s){return ip<s.rva;});
    if (it==pe.sections.begin()) return nullptr;
    const auto &s=it[-1];
    const auto delta=rva-s.rva;
    return delta<s.vsize && size<=s.vsize-delta ? &s : nullptr;
}

const PeSection *Image::readonly_section(std::uint32_t rva, std::size_t size, bool allow_code) const {
    if (!size || size > pe.image_size || rva > pe.image_size - size) return nullptr;
    const auto end = std::uint64_t(rva) + size;
    if (dump) {
        const auto *s=dump_section_at(rva,size);
        if (!s || (s->characteristics&0xc0000000u)!=0x40000000u ||
            (!allow_code && (s->characteristics&0x20000000u)) || at(rva).size()<size) return nullptr;
        return s;
    }
    const PeSection *found = nullptr;
    for (const auto &s : pe.sections) {
        const auto virtual_size = s.vsize ? s.vsize : s.raw_size;
        if (rva >= std::uint64_t(s.rva) + virtual_size || end <= s.rva) continue;
        if (found || rva < s.rva || end - s.rva > std::min(s.raw_size, virtual_size) ||
            std::uint64_t(s.raw_offset) + (end - s.rva) > bytes.size() ||
            !(s.characteristics & 0x40000000u) || (s.characteristics & 0x80000000u) ||
            (!allow_code && (s.characteristics & 0x20000000u))) return nullptr;
        found = &s;
    }
    return found;
}

namespace {
bool printable(unsigned c) { return c == '\t' || c == '\n' || c == '\r' || (c >= 32 && c != 127); }

// With no pointee type, require a zero high byte all the way to the
// terminator. Otherwise a short array followed by numeric data can
// appear to be a valid mixed-script UTF-16 string.
bool wide_text(const Image &image,std::uint32_t rva,std::span<const std::uint8_t> bytes,std::string &out) {
    if ((rva&1) || bytes.size()<8) return false;
    const auto end=std::min<std::size_t>(bytes.size(),98);
    for (unsigned i=0;i+1<end;i+=2) {
        const auto c=bytes[i];
        if (bytes[i+1]) return false;
        if (!c) return i>=6 && image.readonly_section(rva,i+2);
        if (!printable(c) || c>=128) return false;
        out+=static_cast<char>(c);
    }
    return false;
}

template<class T> std::optional<std::string> finite_text(T value) {
    if (!std::isfinite(value)) return {};
    char buffer[64];
    const auto [end, error] = std::to_chars(buffer, buffer + sizeof(buffer), value);
    if (error != std::errc{}) return {};
    return std::string(buffer, end);
}

template<class T> T value_at(const std::uint8_t *data) {
    T value;
    std::memcpy(&value,data,sizeof(value));
    return value;
}

template<class T> std::optional<std::string> finite_literal(const std::uint8_t *data) {
    return finite_text(value_at<T>(data));
}

bool fixed_scalar(const Image &image,std::uint32_t rva,unsigned size) {
    const auto overlaps=[&](std::uint64_t at,std::uint64_t width) {
        return at<std::uint64_t(rva)+size && rva<at+width;
    };
    const auto &dirs=image.xref_dirs;
    if (image.import_directory.present && !dirs.iat.present) {
        // A DLL with no imports can still have a null descriptor and
        // alignment padding. Require all declared bytes to be physically
        // present. Neither virtual zero fill nor a missing page suffices.
        const auto &imports=image.import_directory;
        const auto raw=image.at(imports.rva);
        if (imports.size<20 || imports.size>4096 || imports.size>raw.size() ||
            !std::all_of(raw.begin(),raw.begin()+imports.size,[](auto b){return b==0;})) return false;
    }
    if (dirs.delay_imports.present ||
        (dirs.iat.present && overlaps(dirs.iat.rva,dirs.iat.size)) || image.guard_slots().overlaps(rva))
        return false;
    if (dirs.tls.present) {
        const auto tls=image.at(dirs.tls.rva);
        if (dirs.tls.size<24 || tls.size()<24) return false;
        if (auto index=image.from_va(value_at<std::uint64_t>(tls.data()+16)); index && overlaps(*index,4)) return false;
    }
    const auto &dir=dirs.relocations;
    if (!dir.present) return true;
    // A local query can check a small relocation table. Keep the memory
    // operand when substituting a constant would require a large index.
    if (dir.size>(64u<<10)) return false;
    auto blocks=image.at(dir.rva);
    if (blocks.size()<dir.size) return false;
    blocks=blocks.first(dir.size);
    while (!blocks.empty()) {
        if (blocks.size()<8) return false;
        const auto page=value_at<std::uint32_t>(blocks.data());
        const auto length=value_at<std::uint32_t>(blocks.data()+4);
        if ((page&4095) || length<8 || (length&3) || length>blocks.size()) return false;
        if (overlaps(page,4096+7)) {
            for (unsigned i=8;i<length;i+=2) {
                const auto entry=value_at<std::uint16_t>(blocks.data()+i);
                const auto type=entry>>12;
                if (type && overlaps(std::uint64_t(page)+(entry&4095),8)) return false;
                if (type==4) i+=2; // HIGHADJ consumes one additional word.
            }
        }
        blocks=blocks.subspan(length);
    }
    return true;
}
}

std::optional<std::uint64_t> Image::fixed_word(std::uint32_t rva,unsigned bits) const {
    if (sysv_abi() || (bits!=32 && bits!=64)) return {};
    const auto *section=readonly_section(rva,bits/8);
    if (!section || !fixed_scalar(*this,rva,bits/8) || !loader_unchanged(rva,bits/8)) return {};
    const auto *data=windows ? at(rva).data() : bytes.data()+section->raw_offset+(rva-section->rva);
    return bits==32 ? value_at<std::uint32_t>(data) : value_at<std::uint64_t>(data);
}

std::optional<std::uint64_t> Image::fixed_float_bits(std::uint32_t rva,unsigned bits) const {
    if (const auto value=fixed_word(rva,bits)) {
        if (bits==32 ? std::isfinite(std::bit_cast<float>(std::uint32_t(*value))) :
                       std::isfinite(std::bit_cast<double>(*value))) return value;
    }
    return {};
}

std::string Image::float_text(std::uint64_t value,unsigned bits) {
    auto text=bits==32 ? finite_text(std::bit_cast<float>(std::uint32_t(value))) :
                         finite_text(std::bit_cast<double>(value));
    if (!text) return {};
    if (*text=="-0") *text="-0.0";
    return *text;
}

std::optional<std::string> Image::float_literal(std::uint32_t rva, unsigned bits,bool substitute) const {
    if (bits != 32 && bits != 64) return {};
    // Use the same loader and relocation proof when displaying an
    // origin and when substituting an immutable PE scalar.
    if (!sysv_abi()) {
        const auto raw=fixed_float_bits(rva,bits);
        if (!raw) return {};
        return float_text(*raw,bits);
    }
    const auto *section = readonly_section(rva, bits / 8);
    if (!section || (substitute && !fixed_scalar(*this,rva,bits/8))) return {};
    const auto *data = bytes.data() + section->raw_offset + (rva - section->rva);
    return bits == 32 ? finite_literal<float>(data) : finite_literal<double>(data);
}

bool NativeSymbols::scalar_candidate(const Image &image) const {
    // Every mapping costs at least one ELF64 program header. Check even
    // this lower bound before computing the selected load's address.
    return !scalar_rejected.load(std::memory_order_acquire) && format==Format::Elf &&
           image.symbols.get()==this && image.pe.sections.size()<=(scalar_limit-64)/56;
}

std::optional<NativeSymbols::FileScalar> NativeSymbols::file_scalar(
    const Image &image,std::uint32_t rva,unsigned bits) {
    if (!scalar_candidate(image) || (bits!=32 && bits!=64)) return {};
    const auto bytes=scalar_bytes(image,rva,bits/8);
    if (bytes.empty()) return {};
    const auto *data=bytes.data();
    // Keep signed zero, denormals and exceptional payloads in memory form.
    const auto exponent=bits==32 ? (value_at<std::uint32_t>(data)>>23)&255u :
                                  (value_at<std::uint64_t>(data)>>52)&2047u;
    if (!exponent || exponent==(bits==32 ? 255u : 2047u)) return {};
    // A negative fast path is not proof of success. All eligible readers
    // must synchronize with the same completed check before using a value.
    std::call_once(scalar_once,[&] {
        if (!scalar_layout(image)) scalar_rejected.store(true,std::memory_order_release);
    });
    if (scalar_rejected.load(std::memory_order_acquire)) return {};
    auto literal=bits==32 ? finite_literal<float>(data) : finite_literal<double>(data);
    if (!literal) return {};
    return FileScalar{rva,bits,std::move(*literal)};
}

std::optional<Image::StringSpan> Image::string_span(std::uint32_t hit, bool wide) const {
    // Embedded documents and message catalogs routinely exceed a page. Bound
    // both walks even when a large section consists entirely of printable data.
    constexpr std::size_t budget=8u<<20;
    const unsigned unit = wide ? 2 : 1;
    const auto *section = readonly_section(hit, unit);
    if (!section) return {};
    const auto bytes = at(section->rva);
    const auto pos = hit - section->rva;
    if (pos >= bytes.size() || bytes.size() - pos < unit) return {};
    const auto character = [&](std::size_t n) -> unsigned {
        return wide ? bytes[n] | (unsigned(bytes[n+1]) << 8) : bytes[n];
    };
    auto begin = pos;
    while (begin >= unit && pos - begin < budget && printable(character(begin-unit))) begin -= unit;
    if (pos-begin >= budget || (begin >= unit && character(begin-unit))) return {};
    auto end = std::size_t(pos);
    while (bytes.size()-end >= unit && end-begin < budget && printable(character(end))) end += unit;
    // All aligned hits inside this printable run share its start and the
    // same forward scan budget. A missing terminator or invalid encoding
    // rules out that start for the whole run, but not an exact reference.
    const bool terminated = bytes.size()-end >= unit && character(end) == 0;
    if (end == pos || !readonly_section(section->rva+begin, end-begin+(terminated ? unit : 0))) return {};
    StringSpan span{section->rva+begin,section->rva+static_cast<std::uint32_t>(end),wide,false};
    if (!terminated) return span;
    if (!wide) {
        const std::string_view text(reinterpret_cast<const char *>(bytes.data()+begin), end-begin);
        if (!zip_detail::valid_utf8(text)) return span;
    } else {
        for (std::size_t i = begin; i < end; i += 2) {
            const auto c = character(i);
            if (c < 0xd800 || c > 0xdfff) continue;
            if (c >= 0xdc00 || i+2 >= end) return span;
            const auto low = character(i+2);
            if (low < 0xdc00 || low > 0xdfff) return span;
            i += 2;
        }
    }
    span.verified=true;
    return span;
}

std::string Image::literal(std::uint32_t rva) const {
    if (!readonly_section(rva, 1)) return {};
    const auto bytes = at(rva);
    const auto bound = std::min<std::size_t>(bytes.size(), 97);
    std::size_t n = 0;
    while (n < bound && printable(bytes[n])) ++n;
    std::string decoded;
    std::string_view text;
    if (n==1 && n<bound && !bytes[n]) {
        if (!wide_text(*this,rva,bytes,decoded)) return {};
        text=decoded;
    } else {
        if (n<2 || n==bound || bytes[n] || !readonly_section(rva,n+1)) return {};
        text={reinterpret_cast<const char *>(bytes.data()),n};
        if (!zip_detail::valid_utf8(text)) return {};
    }
    if (text.find("*/")!=text.npos) return {};
    std::string result=decoded.empty() ? "\"" : "u\"";
    for (const char c : text) {
        switch (c) {
        case '\\': result += "\\\\"; break;
        case '"': result += "\\\""; break;
        case '\n': result += "\\n"; break;
        case '\r': result += "\\r"; break;
        case '\t': result += "\\t"; break;
        default: result += c;
        }
    }
    return result + '"';
}
} // namespace dfa::native
