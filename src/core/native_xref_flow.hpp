#pragma once
#include "native_decode.hpp"
#include "native_xref_indirect.hpp"
#include "native_xref_scratch.hpp"
#include "native_xref_visited.hpp"
#include <functional>
#include <future>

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

// The whole-image index and a local function graph supply the same three
// facts to the transfer proof without allocating each other's indexes.
struct TransferPaths {
    using Previous=std::function<unsigned(std::uint32_t)>;
    using Visit=std::function<void(std::uint32_t)>;
    Previous previous;
    std::function<bool(std::uint32_t)> root;
    std::function<bool(std::uint32_t,const Visit &)> predecessors;
    TransferTargets resolve(const Image &image,FilePointers &slots,std::uint32_t site,PointerSource input) const;
private:
    bool incoming(const Image &image,std::uint32_t &ip,bool &taken,ZydisDecodedInstruction &ins,
                  ZydisDecodedOperand *ops,TransferTargets &out,bool one_path=false) const;
    bool pointer_table(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedOperand &memory,
                       TransferTargets &out) const;
    std::uint32_t flag_states(const Image &image,std::uint32_t ip,std::uint32_t predicate,TransferTargets &out) const;
    std::uint32_t written_flags(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                                const ZydisDecodedOperand *operands,ZyanU32 live,TransferTargets &out) const;
    std::optional<std::uint64_t> constant(const Image &image,std::uint32_t ip,const ZydisDecodedOperand &operand,
                                          TransferTargets &out) const;
};

// Only explicit branches need reverse records. Fall-through is read from the
// instruction-start bitmap; function/call entries also admit an unknown input.
class TransferFlow {
public:
    TransferFlow(std::size_t ranges,InstructionStarts &entries) : roots(ranges), entries(entries), pages(ranges) {}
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
    bool available();
    void branch(std::uint32_t source,std::uint32_t target);
    TransferTargets resolve(const Image &image,FilePointers &slots,std::uint32_t ip,PointerSource input,
                            const std::function<unsigned(std::uint32_t)> &previous);
private:
    InstructionStarts roots;
    InstructionStarts &entries;
    struct Page { std::vector<std::uint64_t> edges; std::uint32_t version=1; bool sorted=true; };
    std::vector<Page> pages;
    struct Run { ScratchMapping mapping; std::vector<std::uint32_t> offsets; };
    std::vector<Run> runs;
    std::size_t count=0;
    bool storage_failed=false;
    std::future<std::optional<Run>> packing;
    static std::optional<Run> pack(std::vector<Page> pages);
    bool spill();
    bool predecessors(std::uint32_t ip,const std::function<void(std::uint32_t)> &visit);
};
} // namespace dfa::native::xref
