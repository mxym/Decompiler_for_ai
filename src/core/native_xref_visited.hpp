#pragma once

#include <array>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <optional>
#include <unordered_map>
#include <vector>

namespace dfa::native::xref {
struct BitmapStorageError {};

// One 8 KiB page records every instruction start in 64 KiB of RVA space.
// The page returned by writable() stays valid through word() lookups and
// until the next writable() call. All state belongs to one index build.
class InstructionStarts {
public:
    using Page = std::array<std::uint64_t, 1024>;
    explicit InstructionStarts(std::size_t ranges, std::size_t page_budget = 16384);
    Page &writable(std::uint32_t id);
    void mark(std::uint32_t ip) {
        const auto id=ip>>16;
        auto *page=slots_[id].writable ? slots_[id].page : &writable(id);
        (*page)[(ip&65535)/64] |= UINT64_C(1)<<(ip%64);
    }
    std::size_t resident_bytes() const {
        return (frames_.size() + patterns_.size() + bool(read_buffer_)) * sizeof(Page) + sparse_bytes_;
    }
    std::uint32_t spilled_pages() const { return disk_pages_; }

    // Speculative lookups can skip a disk-only page. A definite query uses word().
    std::optional<std::uint64_t> resident_word(std::uint32_t ip) const {
        const auto &slot = slots_[ip >> 16];
        const auto at = (ip & 65535) / 64;
        if (slot.page) return (*slot.page)[at];
        if (slot.count != no_offsets) return sparse_word(slot, ip & 65535);
        if (slot.disk == none) return 0;
        if (slot.disk == read_id_) return (*read_buffer_)[at];
        return {};
    }

    std::uint64_t word(std::uint32_t ip) {
        if (const auto bits = resident_word(ip)) return *bits;
        return from_disk(slots_[ip >> 16].disk)[(ip & 65535) / 64];
    }

private:
    static constexpr std::uint32_t none = UINT32_MAX;
    static constexpr std::uint16_t no_offsets = UINT16_MAX;
    static constexpr std::size_t short_list = 4, max_offsets = 256;
    struct Slot {
        Page *page = nullptr;
        std::unique_ptr<std::uint16_t[]> offsets;
        std::array<std::uint16_t, short_list> inline_offsets{};
        std::uint32_t disk = none;
        std::uint16_t count = no_offsets;
        const std::uint16_t *starts() const { return count <= short_list ? inline_offsets.data() : offsets.get(); }
        bool writable = false;
    };
    struct Frame {
        std::unique_ptr<Page> page;
        std::uint32_t owner;
    };
    std::vector<Slot> slots_;
    std::vector<Frame> frames_;
    std::size_t budget_, warm_, hand_ = 0;
    std::unordered_map<std::uint32_t, std::unique_ptr<Page>> patterns_;

    std::unique_ptr<std::FILE, decltype(&std::fclose)> file_{nullptr, &std::fclose};
    std::uint32_t disk_pages_ = 0, read_id_ = none;
    std::unique_ptr<Page> read_buffer_;

    std::size_t sparse_bytes_ = 0;
    bool room(std::size_t bytes) const;
    bool pack_sparse(Slot &slot);
    static std::uint64_t sparse_word(const Slot &slot, unsigned ip);
    Page *snapshot(const Page &page);
    void spill(Slot &victim);
    const Page &from_disk(std::uint32_t id);
};
} // namespace dfa::native::xref
