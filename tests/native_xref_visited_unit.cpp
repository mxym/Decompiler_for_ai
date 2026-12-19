#include "native_xref_visited.hpp"
#include <future>
#include <random>

bool check_visited_pages() {
    using dfa::native::xref::InstructionStarts;
    constexpr unsigned pages = 64, budget = 8;
    InstructionStarts fitting(budget,budget);
    if (fitting.resident_bytes()!=0) return false;
    for (unsigned id=0;id<budget;++id) fitting.mark((id<<16)+63);
    if (fitting.resident_bytes()!=budget*sizeof(InstructionStarts::Page) || fitting.spilled_pages()) return false;
    for (unsigned id=0;id<budget;++id) if (fitting.word(id<<16)!=(UINT64_C(1)<<63)) return false;
    InstructionStarts visited(pages, budget);
    std::vector<InstructionStarts::Page> expected(pages);
    auto equal = [&] {
        for (unsigned id = 0; id < pages; ++id)
            for (unsigned w = 0; w < 1024; ++w)
                if (visited.word((id << 16) | (w << 6)) != expected[id][w]) return false;
        return visited.resident_bytes() <= budget * sizeof(InstructionStarts::Page);
    };
    for (unsigned id = 0; id < pages; ++id) {
        auto &page = visited.writable(id);
        page[3] = expected[id][3] = id % 2 + 1;
    }
    if (visited.spilled_pages() || !equal()) return false;

    // Change previously shared pages, spill unique pages, then revisit them
    // in a different order. Cold reads must not evict the active write frame.
    std::mt19937 random(9);
    for (unsigned id = 0; id < pages; ++id) {
        auto &page = visited.writable(id);
        // Keep some identical dense snapshots, and force spill for the rest.
        page.fill(id % 3 ? UINT64_C(0xaaaaaaaaaaaaaaaa) : UINT64_C(0x1111111111111111));
        if (id % 3) page[2] ^= id;
        expected[id] = page;
    }
    bool disk_only=false;
    for (unsigned id=0;id<pages;++id) {
        const auto cached=visited.resident_word((id<<16)+128);
        if (!cached) disk_only=true;
        else if (*cached!=expected[id][2]) return false;
    }
    if (!disk_only || !equal()) return false;
    // Workers share the frozen start map, including a bounded spill
    // buffer. Exercise interleaved reads before resuming graph updates.
    std::array<std::future<bool>,4> readers;
    for (unsigned i=0;i<readers.size();++i) {
        readers[i]=std::async(std::launch::async,[&,i] {
            for (unsigned n=0;n<512;++n) {
                const auto id=(n*17+i*5)%pages;
                const auto ip=(id<<16)+128;
                const auto cached=visited.resident_word(ip);
                if (cached && *cached!=expected[id][2]) return false;
                if (visited.word(ip)!=expected[id][2]) return false;
            }
            return true;
        });
    }
    for (auto &r:readers) if (!r.get()) return false;
    for (unsigned i = 0; i < 2500; ++i) {
        const unsigned id = random() % pages, w = random() % 1024;
        const auto mask = UINT64_C(1) << (random() % 64);
        auto &page = visited.writable(id);
        const auto other = random() % pages;
        if (visited.word((other << 16) | (w << 6)) != expected[other][w]) return false;
        page[w] |= mask;
        expected[id][w] |= mask;
        if (visited.resident_bytes() > budget * sizeof(InstructionStarts::Page)) return false;
        if (i % 193 == 0 && !equal()) return false;
    }
    return visited.spilled_pages() > 0 && visited.spilled_pages() <= pages && equal();
}
