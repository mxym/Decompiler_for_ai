#pragma once
#include "native_abi_inputs.hpp"
#include "native_xref_flow.hpp"

namespace dfa::native::xref {
// Until the graph is closed a join needs one arrival per IP. A witness
// restricted to fallthrough needs one live state and no arrival table.
enum class TransferView { Branches,Fallthrough };

// Resolve the optional domain hook with the offer type known.
template<class Domain,class State,class Offer>
bool transfer_dispatch(Domain &domain,std::uint32_t ip,const TransferDecode::Data &at,
                       State &state,const Offer &offer) {
    if constexpr (requires { domain.dispatch(ip,at.ins,at.ops,state,offer); })
        return domain.dispatch(ip,at.ins,at.ops,state,offer);
    return false;
}

// The domain owns overlap checks, work limits and sparse or dense slots.
// Visit and slot are separate charging points, including decoder hits.
// No transfer may retain the operands or reset a borrowed TransferDecode.
template<TransferView view=TransferView::Branches,class State,class Domain>
bool transfer_walk(const Image &image,std::uint32_t entry,std::uint32_t end,const State &initial,
                   Domain &domain,unsigned capacity=UINT32_MAX,TransferDecode *decoded=nullptr) {
    using U32=std::uint32_t;
    TransferDecode local;
    if constexpr (view==TransferView::Branches) if (!decoded) decoded=&local;
    const auto trace=[&](U32 ip,State &state,auto &&offer) {
        while (ip<end) {
            if constexpr (requires { domain.visit(ip); }) if (!domain.visit(ip)) return false;
            TransferDecode::Data scratch;
            const auto *at=decoded ? decoded->read(ip,image.at(ip,true),scratch) :
                                     TransferDecode::once(image.at(ip,true),scratch);
            if (!at || !at->ins.length || at->ins.length>end-ip) return false;
            const auto &ins=at->ins;
            const auto kind=ins.meta.category;
            const auto next=ip+ins.length;
            if constexpr (view==TransferView::Fallthrough) {
                if (terminal_instruction(ins,image.pe.subsystem) || kind==ZYDIS_CATEGORY_CALL ||
                    kind==ZYDIS_CATEGORY_UNCOND_BR || kind==ZYDIS_CATEGORY_INTERRUPT ||
                    kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSRET || kind==ZYDIS_CATEGORY_SYSTEM)
                    return true;
            }
            if (!domain.step(ip,ins,at->ops,state)) return false;
            if constexpr (view==TransferView::Fallthrough) {
                ip=next;
            } else {
                if (terminal_instruction(ins,image.pe.subsystem)) return true;
                if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!ins.raw.imm[0].is_relative)
                        return kind==ZYDIS_CATEGORY_UNCOND_BR && transfer_dispatch(domain,ip,*at,state,offer);
                    // Offer taken first, visit a new fallthrough first.
                    // An external jump exits the local graph.
                    const auto to=std::int64_t(next)+ins.raw.imm[0].value.s;
                    if (to>=entry && to<end && !offer(U32(to),state,true)) return false;
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) return true;
                }
                return offer(next,state);
            }
        }
        return true;
    };
    if constexpr (view==TransferView::Fallthrough) {
        State state=initial;
        return entry<end && trace(entry,state,nullptr);
    } else {
        using Arrivals=AbiArrivals<State>;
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
        const auto project=[&](U32 ip,State state,bool) {return trace(ip,state,offer);};
        if (!offer(entry,initial)) return false;
        while (!pending.empty()) {
            const auto id=pending.back();
            pending.pop_back();
            if (!arrivals.apply(arrivals.rows[id],project).value_or(false)) return false;
        }
        return true;
    }
}
} // namespace dfa::native::xref
