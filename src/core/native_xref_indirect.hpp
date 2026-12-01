#pragma once

#include "native_image.hpp"
#include "native_xref_step.hpp"
#include <cstring>

namespace dfa::native::xref {
template<class T> inline T load_word(const std::uint8_t *p) {
    T value;
    std::memcpy(&value, p, sizeof(value));
    return value;
}

// Read an initial pointer only from an unambiguous, read-only data section.
// Loader-written slots can initially contain addresses inside this same image.
class FilePointers {
    const Image &image;
    bool executable_target;
    struct Range { std::uint32_t begin; std::uint64_t end; };
    std::vector<Range> loader_slots;
    bool checked_imports = false, valid_imports = false;
    std::uint32_t last_slot = UINT32_MAX;
    std::optional<std::uint32_t> last_target;

    bool import_slots(const PeDirectoryInfo &dir, bool delay, std::size_t &budget) {
        if (!dir.rva && !dir.size) return true;
        auto bytes = image.at(dir.rva);
        bytes = bytes.first(std::min<std::size_t>(dir.size, bytes.size()));
        const unsigned width = delay ? 32 : 20;
        for (; bytes.size() >= width && loader_slots.size() < 8192; bytes = bytes.subspan(width)) {
            const auto *p = bytes.data();
            if (std::all_of(p, p + width, [](auto b) { return b == 0; })) return true;
            if (delay && load_word<std::uint32_t>(p) != 1) return false;
            const auto iat = load_word<std::uint32_t>(p + (delay ? 12 : 16));
            const auto names = load_word<std::uint32_t>(p + (delay ? 16 : 0));
            if (!iat) return false;
            const auto thunks = image.at(names ? names : iat);
            const auto bound = std::min(budget, thunks.size() / 8);
            std::size_t n = 0;
            while (n < bound && load_word<std::uint64_t>(thunks.data() + n * 8)) ++n;
            if (n == bound) return false;
            budget -= n + 1;
            loader_slots.push_back({iat, iat + (n + 1) * UINT64_C(8)});
        }
        return false;
    }

    bool collect_loader_slots() {
        std::size_t budget = 262144;
        if (!import_slots(image.import_directory, false, budget) ||
            !import_slots(image.xref_dirs.delay_imports, true, budget)) return false;
        std::sort(loader_slots.begin(), loader_slots.end(), [](auto a, auto b) { return a.begin < b.begin; });
        for (std::size_t i = 1; i < loader_slots.size(); ++i)
            if (loader_slots[i - 1].end > loader_slots[i].begin) return false;
        return true;
    }

    std::optional<std::uint32_t> read(std::uint32_t slot) {
        const auto &iat = image.xref_dirs.iat;
        if (iat.present && std::uint64_t(slot) < std::uint64_t(iat.rva) + iat.size &&
             std::uint64_t(slot) + 8 > iat.rva) return {};
        const PeSection *found = nullptr;
        for (const auto &s : image.pe.sections) {
            const auto end = std::uint64_t(s.rva) + (s.vsize ? s.vsize : s.raw_size);
            if (slot >= end || std::uint64_t(slot) + 8 <= s.rva) continue;
            if (found || slot < s.rva || std::uint64_t(slot) + 8 > end ||
                (s.characteristics & 0xe0000000u) != 0x40000000u) return {};
            found = &s;
        }
        if (!found) return {};
        const auto bytes = image.at(slot);
        if (bytes.size() < 8) return {};
        const auto target = image.from_va(load_word<std::uint64_t>(bytes.data()));
        if (!target || !*target || image.at(*target, executable_target).empty()) return {};
        if (image.guard_slots().overlaps(slot)) return {};
        if (!checked_imports) {
            valid_imports = collect_loader_slots();
            checked_imports = true;
        }
        if (!valid_imports) return {};
        const auto it = std::lower_bound(loader_slots.begin(), loader_slots.end(), slot,
                                         [](const Range &r, auto begin) { return r.end <= begin; });
        if (it != loader_slots.end() && std::uint64_t(slot) + 8 > it->begin) return {};
        return target;
    }

public:
    explicit FilePointers(const Image &input, bool code_only = true) : image(input), executable_target(code_only) {}
    std::optional<std::uint32_t> get(std::uint32_t slot) {
        if (slot != last_slot) {
            last_slot = slot;
            last_target = read(slot);
        }
        return last_target;
    }
};

// Reuse the instruction-start bitmap. Every accepted sequence starts at an
// already decoded producer and consists entirely of exact fall-through forms.
// An overlapping decoding can hide a producer, but cannot invent a path.
template<class Previous>
std::optional<std::uint32_t> register_target(unsigned reg, std::uint32_t ip, const std::uint8_t *end,
                                            const Image &image, FilePointers &slots, Previous previous,std::uint32_t &producer) {
    for (unsigned n = 0; n < register_window; ++n) {
        const unsigned len = previous(ip);
        if (!len) break;
        const auto *p = end - len;
        const auto after = std::int64_t(ip);
        end = p;
        ip -= len;
        if (const auto step = register_step({p, len}); step.length == len) {
            if (step.destination == static_cast<int>(reg)) {
                if (step.copy_from < 0) break;
                reg = static_cast<unsigned>(step.copy_from);
            }
            continue;
        }
        if (len < 3 || (p[0] & 0xf8) != 0x48) break;
        const auto op = p[1], modrm = p[2];
        const unsigned r = ((modrm >> 3) & 7) | ((p[0] & 4) << 1);
        producer=ip;
        if (len == 10 && (op & 0xf8) == 0xb8 && reg == ((op & 7u) | ((p[0] & 1u) << 3)))
            return image.from_va(load_word<std::uint64_t>(p + 2));
        if (len == 7 && (modrm & 0xc7) == 5 && reg == r && (op == 0x8d || op == 0x8b)) {
            const auto rva = after + load_word<std::int32_t>(p + 3);
            if (rva < 0 || rva >= image.pe.image_size) break;
            const auto dest = static_cast<std::uint32_t>(rva);
            return op == 0x8d ? std::optional{dest} : slots.get(dest);
        }
        break;
    }
    return {};
}
} // namespace dfa::native::xref
