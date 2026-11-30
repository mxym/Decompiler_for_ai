#include "native_decode.hpp"
#include "native_image.hpp"
#include <cstring>

namespace dfa::native {
namespace {
template<class T> T integer(const std::uint8_t *p) {
    T value;
    std::memcpy(&value,p,sizeof(value));
    return value;
}

std::string_view identifier(std::span<const std::uint8_t> bytes) {
    const auto bounded = bytes.first(std::min<std::size_t>(bytes.size(), 257));
    for (std::size_t i=0; i<bounded.size(); ++i) {
        const auto c=bounded[i];
        if (!c) return {reinterpret_cast<const char *>(bytes.data()),i};
        if (!((c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') ||
              c=='.' || c=='_' || c=='-' || c=='@' || c=='?' || c=='$')) break;
    }
    return {};
}

// Require a terminated descriptor table and terminated, file-backed thunk
// arrays. Ambiguous overlapping slots retain their original memory operand.
std::vector<Image::ImportRange> import_ranges(const Image &image) {
    const auto dir=image.import_directory;
    auto descriptors=image.at(dir.rva);
    descriptors=descriptors.first(std::min<std::size_t>(dir.size,descriptors.size()));
    std::vector<Image::ImportRange> ranges;
    std::size_t budget=262144;
    while (descriptors.size()>=20 && ranges.size()<4096) {
        const auto *row=descriptors.data();
        if (std::all_of(row,row+20,[](auto v){return v==0;})) {
            std::sort(ranges.begin(),ranges.end(),[](auto a,auto b){return a.first<b.first;});
            for (std::size_t i=1;i<ranges.size();++i)
                if (std::uint64_t(ranges[i-1].first)+8ull*ranges[i-1].count>ranges[i].first) return {};
            return ranges;
        }
        const auto name=integer<std::uint32_t>(row+12), iat=integer<std::uint32_t>(row+16);
        auto lookup=integer<std::uint32_t>(row);
        if (!lookup) lookup=iat;
        if (!iat || !name || identifier(image.at(name)).empty()) return {};
        const auto thunks=image.at(lookup), slots=image.at(iat);
        const auto limit=std::min({budget, thunks.size()/8, slots.size()/8});
        std::uint32_t n=0;
        while (n<limit && integer<std::uint64_t>(thunks.data()+8*n)) ++n;
        if (n==limit) return {};
        ranges.push_back({iat,lookup,name,n});
        budget-=n+1;
        descriptors=descriptors.subspan(20);
    }
    return {};
}
} // namespace

std::optional<std::uint32_t> Image::export_rva(std::string_view name) const {
    const auto dir = xref_dirs.exports;
    if (!dir.present || dir.size < 40 || name.empty()) return {};
    const auto header = at(dir.rva);
    if (header.size() < 40) return {};
    const auto word = [&](unsigned field){ return integer<std::uint32_t>(header.data() + field); };
    const auto count = word(24), functions = word(20);
    const auto names = at(word(32)), ordinals = at(word(36)), addresses = at(word(28));
    if (count > names.size()/4 || count > ordinals.size()/2 || functions > addresses.size()/4) return {};
    // The PE name table is lexically sorted. Touch only the search path,
    // even when opening a single export of a very large DLL.
    const auto name_at = [&](std::uint32_t i) {
        const auto bytes = at(integer<std::uint32_t>(names.data() + 4ull*i));
        if (bytes.empty()) return std::string_view{};
        const auto bound = std::min<std::size_t>(bytes.size(), 4096);
        const auto end = static_cast<const std::uint8_t *>(std::memchr(bytes.data(), 0, bound));
        return end ? std::string_view(reinterpret_cast<const char *>(bytes.data()), end - bytes.data()) : std::string_view{};
    };
    std::uint32_t lo = 0, hi = count;
    while (lo < hi) {
        const auto mid = lo + (hi-lo)/2;
        if (name_at(mid) < name) lo = mid+1;
        else hi = mid;
    }
    if (lo == count || name_at(lo) != name || (lo+1 < count && name_at(lo+1) == name)) return {};
    const auto index = integer<std::uint16_t>(ordinals.data()+2ull*lo);
    if (index >= functions) return {};
    const auto rva = integer<std::uint32_t>(addresses.data()+4ull*index);
    if (!rva || (rva >= dir.rva && rva-dir.rva < dir.size) || at(rva).empty()) return {};
    return rva;
}

std::string Image::import_slot_name(std::uint32_t slot) const {
    if (!import_directory.present) return {};
    std::call_once(import_once, [&] { imports.emplace(import_ranges(*this)); });
    const auto end=std::upper_bound(imports->begin(),imports->end(),slot,
                                    [](auto value,const auto &r){return value<r.first;});
    if (end==imports->begin()) return {};
    const auto &range=*std::prev(end);
    const auto delta=slot-range.first;
    if (delta%8 || delta/8>=range.count) return {};
    const auto item=integer<std::uint64_t>(at(range.lookup+delta).data());
    const auto module=identifier(at(range.name));
    if (item & (UINT64_C(1)<<63)) {
        if (item & UINT64_C(0x7fffffffffff0000)) return {};
        return std::string(module)+"!#"+std::to_string(item & 0xffff);
    }
    if (!item || item>UINT32_MAX) return {};
    const auto record=at(static_cast<std::uint32_t>(item));
    if (record.size()<3) return {};
    const auto name=identifier(record.subspan(2));
    if (name.empty()) return {};
    return std::string(module)+"!"+std::string(name);
}

std::string import_target(const Image &image, std::uint32_t ip, const ZydisDecodedInstruction &ins,
                          const ZydisDecodedOperand &operand) {
    if ((ins.mnemonic!=ZYDIS_MNEMONIC_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_JMP) ||
        operand.type!=ZYDIS_OPERAND_TYPE_MEMORY || operand.size!=64 || operand.mem.base!=ZYDIS_REGISTER_RIP ||
        operand.mem.segment==ZYDIS_REGISTER_FS || operand.mem.segment==ZYDIS_REGISTER_GS ||
        operand.mem.index!=ZYDIS_REGISTER_NONE) return {};
    ZyanU64 va;
    if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins,&operand,image.pe.image_base+ip,&va))) return {};
    const auto slot=image.from_va(va);
    return slot ? image.import_slot_name(*slot) : std::string{};
}
} // namespace dfa::native
