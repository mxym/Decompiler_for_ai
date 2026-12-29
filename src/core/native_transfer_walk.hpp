#pragma once
#include "native_abi_inputs.hpp"
#include "native_xref_flow.hpp"

namespace dfa::native::xref {
// Before a complete FunctionCFG exists, index one joined arrival per IP.
// The domain owns sparse or dense slots, overlap proofs and work limits.
// Visit and slot are separate charging points, including decoder hits.
// No transfer may retain the operands or reset a borrowed TransferDecode.
template<class State,class Domain>
bool transfer_walk(const Image &image,std::uint32_t entry,std::uint32_t end,const State &initial,
                   Domain &domain,unsigned capacity=UINT32_MAX,TransferDecode *decoded=nullptr) {
    using Arrivals=AbiArrivals<State>;
    using U32=std::uint32_t;
    Arrivals arrivals;
    std::vector<unsigned> pending;
    const auto offer=[&](U32 ip,const State &s,bool branch=false) {
        if (ip<entry || ip>=end) return false;
        auto *index=domain.slot(ip,branch);
        if (!index) return false;
        typename Arrivals::Slot slot{*index,*index};
        const bool queued=slot.first!=Arrivals::none && arrivals.rows[slot.first].pending;
        const auto changed=arrivals.offer(slot,ip,s,domain,capacity);
        if (!changed) return false;
        *index=slot.first;
        if (*changed && !queued) pending.push_back(slot.first);
        return true;
    };

    TransferDecode local;
    if (!decoded) decoded=&local;
    const auto project=[&](U32 ip,State state,bool) {
        if constexpr (requires { domain.visit(ip); }) if (!domain.visit(ip)) return false;
        TransferDecode::Data scratch;
        const auto *at=decoded->read(ip,image.at(ip,true),scratch);
        if (!at || !at->ins.length || at->ins.length>end-ip) return false;
        const auto &ins=at->ins;
        if (!domain.step(ip,ins,at->ops,state)) return false;
        if (terminal_instruction(ins,image.pe.subsystem)) return true;
        const auto next=ip+ins.length;
        const auto kind=ins.meta.category;
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!ins.raw.imm[0].is_relative) {
                if constexpr (requires { domain.dispatch(ip,ins,at->ops,state,offer); })
                    return kind==ZYDIS_CATEGORY_UNCOND_BR && domain.dispatch(ip,ins,at->ops,state,offer);
                return false;
            }
            // Offer the taken edge first. The stack visits a newly
            // admitted fall-through first. An external jump exits.
            const auto to=std::int64_t(next)+ins.raw.imm[0].value.s;
            if (to>=entry && to<end && !offer(U32(to),state,true)) return false;
            if (kind==ZYDIS_CATEGORY_UNCOND_BR) return true;
        }
        return offer(next,state);
    };
    if (!offer(entry,initial)) return false;
    while (!pending.empty()) {
        const auto id=pending.back();
        pending.pop_back();
        if (!arrivals.apply(arrivals.rows[id],project).value_or(false)) return false;
    }
    return true;
}
} // namespace dfa::native::xref
