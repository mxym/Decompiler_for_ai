#pragma once
#include "native_image.hpp"
#include <array>
#include <bitset>
#include <memory>

namespace dfa::native {
// An empty result means the import has no known throw-only contract.
std::string_view libstdcpp_throw_abi(std::string_view name);

// Batch workers share only the immutable PE import slots. Whole-image walks
// keep two result bits per aligned call target in touched 64 KiB pages.
class NoReturnCalls {
    const Image &image;
    const NoReturnImports *slots=nullptr;
    std::pair<std::uint32_t,std::uint32_t> elf_caller{};
    struct Entry { std::uint32_t target=UINT32_MAX; bool stops=false; };
    std::array<Entry,256> recent;
    struct Page {
        std::array<std::uint8_t,1024> results{};
        std::bitset<4096> possible_branching;
    };
    std::vector<std::unique_ptr<Page>> pages;
    // Some optimized PE images call hundreds of thousands of unaligned entries.
    // Allocate two result bits per byte only in touched 4 KiB RVA pages.
    using TargetPage = std::array<std::uint8_t, 1024>;
    std::vector<std::unique_ptr<TargetPage>> unaligned_pages;
    unsigned unaligned_count = 0;
    std::uint32_t text_rva = 0;
    std::span<const std::uint8_t> text;
    std::span<const std::uint8_t> code_at(std::uint32_t rva) const {
        const auto offset = rva - text_rva;
        return rva >= text_rva && offset < text.size() ? text.subspan(offset) : image.at(rva, true);
    }
    bool cached(std::uint8_t &states, unsigned shift, std::uint32_t target) const;
    bool prove(std::uint32_t target) const;
    // A throw has no normal fall-through, but a surrounding catch can return.
    enum class Stop { None, Exit, Unwind };
    Stop classify(std::int64_t slot) const;
    std::int64_t transfer_slot(std::uint32_t ip, bool jump) const;
    Stop through_slot(std::uint32_t ip, bool jump) const;
    std::int64_t elf_slot(std::uint32_t ip, std::optional<std::uint32_t> direct) const;
    bool elf_wrapper(std::uint32_t entry) const;
    enum class ElfEnd : std::uint8_t { Unknown=1, Imported, Closed };
    bool elf_cold_exit(std::uint32_t entry) const;
    ElfEnd elf_chain(std::uint32_t entry) const;
    ElfEnd elf_end(std::uint32_t entry) const;
    Stop thunk(std::uint32_t target) const;
    bool candidate_tail(std::uint32_t entry,std::span<const std::uint8_t> code) const;
    bool closed_wrapper(std::uint32_t entry) const;
    bool closed_member(std::uint32_t entry,bool nested,std::optional<std::uint32_t> &next,bool &exits) const;
    bool wrapper(std::uint32_t entry, unsigned depth) const;
public:
    explicit NoReturnCalls(const Image &input, bool whole_image=false);
    bool stops(std::uint32_t ip, std::optional<std::uint32_t> direct);
    bool ends_cold_arm(std::uint32_t ip, std::uint32_t direct);
};

// An in-body call may end an arm immediately before a separate branch
// target. Keep the target and every other decoded instruction reachable.
struct FunctionCode;
struct FlowListing;
void mark_closed_joins(const Image &image,std::uint32_t entry,FunctionCode &code);
void mark_closed_joins(const Image &image,std::uint32_t entry,FlowListing &code);
}
