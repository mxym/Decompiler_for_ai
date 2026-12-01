#include "native_xref_visited.hpp"
#include "native_xref_scratch.hpp"
#include "miniz.h"
#include <algorithm>
#include <bit>
#include <cstring>

namespace dfa::native::xref {
InstructionStarts::InstructionStarts(std::size_t ranges, std::size_t page_budget)
    : slots_(ranges), budget_(std::max<std::size_t>(3, page_budget)),
      // With room for every RVA range, touched pages can remain directly writable.
      warm_(ranges <= budget_ ? ranges : std::min<std::size_t>(1024, budget_ / 2)) {}

bool InstructionStarts::room(std::size_t bytes) const {
    // Leave a read buffer available even when all resident frames are in use.
    return (frames_.size() + patterns_.size() + 1) * sizeof(Page) + sparse_bytes_ + bytes <= budget_ * sizeof(Page);
}

bool InstructionStarts::pack_sparse(Slot &slot) {
    std::array<std::uint16_t, max_offsets> offsets;
    unsigned n = 0;
    for (unsigned w = 0; w < slot.page->size(); ++w) {
        auto bits = (*slot.page)[w];
        while (bits) {
            if (n == max_offsets) return false;
            offsets[n++] = static_cast<std::uint16_t>(w * 64 + std::countr_zero(bits));
            bits &= bits - 1;
        }
    }
    if (n <= short_list) std::copy_n(offsets.data(), n, slot.inline_offsets.data());
    else {
        const auto bytes = n * sizeof(std::uint16_t);
        if (!room(bytes)) return false;
        slot.offsets = std::make_unique_for_overwrite<std::uint16_t[]>(n);
        std::copy_n(offsets.data(), n, slot.offsets.get());
        sparse_bytes_ += bytes;
    }
    slot.count = static_cast<std::uint16_t>(n);
    return true;
}

std::uint64_t InstructionStarts::sparse_word(const Slot &slot, unsigned ip) {
    const auto first = ip & ~63u;
    const auto *begin = slot.starts(), *end = begin + slot.count;
    if (slot.count > short_list) begin = std::lower_bound(begin, end, first);
    std::uint64_t word = 0;
    for (; begin != end && *begin < first + 64; ++begin)
        if (*begin >= first) word |= UINT64_C(1) << (*begin % 64);
    return word;
}

InstructionStarts::Page *InstructionStarts::snapshot(const Page &page) {
    const auto key = static_cast<std::uint32_t>(mz_crc32(0, reinterpret_cast<const unsigned char *>(page.data()), sizeof(Page)));
    const auto it = patterns_.find(key);
    if (it != patterns_.end()) {
        // CRC is a lookup hint. Only an exact match may share visited bits.
        return std::memcmp(it->second->data(), page.data(), sizeof(Page)) == 0 ? it->second.get() : nullptr;
    }
    // Reserve one page for readback, independent of the active write frame.
    if (patterns_.size() >= warm_ || !room(sizeof(Page))) return nullptr;
    return patterns_.emplace(key, std::make_unique<Page>(page)).first->second.get();
}

void InstructionStarts::spill(Slot &victim) {
    if (!file_) file_.reset(open_scratch_file());
    if (!file_) throw BitmapStorageError{};
    if (victim.disk == none) victim.disk = disk_pages_++;
    // PE32+ RVAs can occupy at most 65536 bitmap pages (512 MiB on disk).
    const auto offset = static_cast<long>(victim.disk * sizeof(Page));
    if (std::fseek(file_.get(), offset, SEEK_SET) ||
        std::fwrite(victim.page->data(), sizeof(Page), 1, file_.get()) != 1) throw BitmapStorageError{};
    if (read_id_ == victim.disk) read_id_ = none;
}

const InstructionStarts::Page &InstructionStarts::from_disk(std::uint32_t id) {
    if (read_id_ != id) {
        if (!read_buffer_) read_buffer_ = std::make_unique_for_overwrite<Page>();
        if (std::fseek(file_.get(), static_cast<long>(id * sizeof(Page)), SEEK_SET) ||
            std::fread(read_buffer_->data(), sizeof(Page), 1, file_.get()) != 1) throw BitmapStorageError{};
        read_id_ = id;
    }
    return *read_buffer_;
}

InstructionStarts::Page &InstructionStarts::writable(std::uint32_t id) {
    auto &slot = slots_[id];
    if (slot.writable) return *slot.page;

    Page *buffer = nullptr;
    if (frames_.size() >= warm_) {
        auto &frame = frames_[hand_];
        hand_ = (hand_ + 1 == frames_.size()) ? 0 : hand_ + 1;
        auto &victim = slots_[frame.owner];
        const bool sparse = pack_sparse(victim);
        auto *saved = sparse ? nullptr : snapshot(*frame.page);
        if (sparse || saved || !room(sizeof(Page))) {
            if (!sparse && !saved) spill(victim);
            victim.page = saved;
            victim.writable = false;
            buffer = frame.page.get();
            frame.owner = id;
        }
    }
    if (!buffer) {
        frames_.push_back({std::make_unique_for_overwrite<Page>(), id});
        buffer = frames_.back().page.get();
    }
    if (slot.page) *buffer = *slot.page;
    else if (slot.count != no_offsets) {
        buffer->fill(0);
        const auto *starts = slot.starts();
        for (unsigned i = 0; i < slot.count; ++i) {
            const auto pos = starts[i];
            (*buffer)[pos / 64] |= UINT64_C(1) << (pos % 64);
        }
        if (slot.offsets) {
            sparse_bytes_ -= slot.count * sizeof(std::uint16_t);
            slot.offsets.reset();
        }
        slot.count = no_offsets;
    } else if (slot.disk != none) *buffer = from_disk(slot.disk);
    else buffer->fill(0);
    slot.page = buffer;
    slot.writable = true;
    return *buffer;
}
} // namespace dfa::native::xref
