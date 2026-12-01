#pragma once
#include "native_decode.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_scratch.hpp"
#include "native_xref_visited.hpp"
#include <functional>

namespace dfa::native::xref {
struct PointerSource {
    int reg=-1;
    bool stack=false, low=false;
    std::int64_t offset=0;
    bool table=false;
    bool operator==(const PointerSource &) const = default;
};
struct TransferTargets {
    std::vector<std::uint32_t> values;
    bool complete=true;
    std::uint32_t first_page=UINT32_MAX,last_page=0;
    void depends_on(std::uint32_t ip) {
        first_page=std::min(first_page,ip>>16);
        last_page=std::max(last_page,ip>>16);
    }
};

// Only explicit branches need reverse records. Fall-through is read from the
// instruction-start bitmap; function/call entries also admit an unknown input.
class TransferFlow {
public:
    explicit TransferFlow(std::size_t ranges) : roots(ranges), pages(ranges) {}
    void root(std::uint32_t ip) {
        if (version==1) roots.mark(ip);
        else if (!(roots.word(ip)&(UINT64_C(1)<<(ip%64)))) { roots.mark(ip); touch(ip); }
    }
    void touch(std::uint32_t ip) { pages[ip>>16].version=version; }
    bool changed(std::uint32_t first,std::uint32_t last,std::uint32_t since) const {
        if (!since) return true;
        for (auto i=first;i<=last;++i) if (pages[i].version>since) return true;
        return false;
    }
    std::uint32_t version=1;
    bool available() const { return !storage_failed; }
    void branch(std::uint32_t source,std::uint32_t target);
    TransferTargets resolve(const Image &image,FilePointers &slots,std::uint32_t ip,PointerSource input,
                            const std::function<unsigned(std::uint32_t)> &previous);
private:
    InstructionStarts roots;
    struct Page { std::vector<std::uint64_t> edges; std::uint32_t version=1; bool sorted=true; };
    std::vector<Page> pages;
    struct Run { ScratchMapping mapping; std::vector<std::uint32_t> offsets; };
    std::vector<Run> runs;
    std::size_t count=0;
    bool storage_failed=false;
    bool spill();
    bool predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit);
    using Previous = std::function<unsigned(std::uint32_t)>;
    bool incoming(const Image &image,std::uint32_t &ip,bool &taken,ZydisDecodedInstruction &ins,
                  ZydisDecodedOperand *ops,const Previous &previous,TransferTargets &out,bool one_path=false);
    bool pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedOperand &memory,
                       const Previous &previous,TransferTargets &out);
    std::optional<bool> condition(const Image &image,std::uint32_t ip,std::uint8_t cc,
        const std::function<unsigned(std::uint32_t)> &previous,TransferTargets &out);
};
} // namespace dfa::native::xref
