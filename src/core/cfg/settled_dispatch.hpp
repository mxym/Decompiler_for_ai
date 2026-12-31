#pragma once
#include "../native_xref_flow.hpp"
#include "../native_switch.hpp"

namespace dfa::native::xref {
// These are already published edges. The final pass may only certify
// completeness of that exact set. It must never enqueue a new target.
struct SettledDispatch {
    using U32=std::uint32_t;
    // 1 MiB of length-prefixed, distinct destination RVAs per index.
    // Twice a large compiler image's ~100K edges and 15K descriptors.
    // At most two normal 4K batches. The same 16 siblings and 1024 slots
    // per table as nested_loop. Revisit no more than four pages/body
    // and 8 MiB/index, with four state/edge visits per byte in aggregate.
    // On exhaustion keep the pending status and the old destinations.
    static constexpr unsigned words=(1u<<20)/sizeof(U32);
    static constexpr unsigned proofs=8192;
    static constexpr unsigned siblings=16,slots_per_table=1024;
    static constexpr unsigned body_bytes=16u<<10,index_bytes=8u<<20;
    static constexpr unsigned visits=4*index_bytes;
    static constexpr U32 absent=UINT32_MAX;
    struct Record {
        U32 begin,jump;
        bool partial;
        U32 offset,alternate=0;
        bool closed=false;
        bool pending() const {return partial || alternate;}
    };
    std::vector<Record> sites;

    void remember(U32 ip,const SwitchTable &table);
    void review(const Image &,TransferFlow &,InstructionStarts &,FilePointers &,const TransferPaths::Previous &);
private:
    std::vector<U32> values;
    bool covers(const Image &,TransferFlow &,InstructionStarts &,FilePointers &,const TransferPaths::Previous &,
                std::span<const Record>,U32 start,U32 end,unsigned &work) const;
};
} // namespace dfa::native::xref
