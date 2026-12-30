#pragma once
#include "native_abi_inputs.hpp"
#include "native_transfer_frontier.hpp"

namespace dfa::native::xref {
enum class TransferView { Branches,Fallthrough };

// Resolve the optional domain hook with the offer type known.
template<class Domain,class State,class Offer>
bool transfer_dispatch(Domain &domain,std::uint32_t ip,const TransferDecode::Data &at,
                       State &state,const Offer &offer) {
    if constexpr (requires { domain.dispatch(ip,at.ins,at.ops,state,offer); })
        return domain.dispatch(ip,at.ins,at.ops,state,offer);
    return false;
}

// Visit and slot are separate charging points. No transfer may retain
// operands or reset a borrowed decoder while another proof is active.
template<TransferView view=TransferView::Branches,class State,class Domain>
bool transfer_walk(const Image &image,std::uint32_t entry,std::uint32_t end,const State &initial,
                   Domain &domain,unsigned capacity=UINT32_MAX,TransferDecode *decoded=nullptr) {
    using U32=std::uint32_t;
    using Step=TransferStep;
    TransferFrontier<unsigned> work;
    const auto locate=[&](U32 ip) -> std::optional<TransferSite> {
        if constexpr (requires { domain.visit(ip); }) if (!domain.visit(ip)) return {};
        return TransferSite{ip,entry,end};
    };
    if constexpr (view==TransferView::Fallthrough) {
        State state=initial;
        work.active=entry;
        return work.run(image,decoded,locate,[&](U32 ip,const TransferDecode::Data *at) {
            if (!at) return Step::Reject;
            const auto &ins=at->ins;
            const auto kind=ins.meta.category;
            if (terminal_instruction(ins,image.pe.subsystem) || kind==ZYDIS_CATEGORY_CALL ||
                kind==ZYDIS_CATEGORY_UNCOND_BR || kind==ZYDIS_CATEGORY_INTERRUPT ||
                kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSRET || kind==ZYDIS_CATEGORY_SYSTEM)
                return Step::Done;
            if (!domain.step(ip,ins,at->ops,state)) return Step::Reject;
            work.active=ip+ins.length;
            return work.active==end ? Step::Done : Step::Advance;
        });
    } else {
        using Arrivals=AbiArrivals<State>;
        Arrivals arrivals;
        TransferDecode local;
        if (!decoded) decoded=&local;
        const auto offer=[&](U32 ip,const State &s,bool branch=false) {
            if (ip<entry || ip>=end) return false;
            auto *index=domain.slot(ip,branch);
            if (!index) return false;
            typename Arrivals::Slot slot{*index,*index};
            const bool queued=slot.first!=Arrivals::none && arrivals.rows[slot.first].pending;
            const auto changed=arrivals.offer(slot,ip,s,domain,capacity);
            if (!changed) return false;
            *index=slot.first;
            if (*changed && !queued) work.schedule(slot.first);
            return true;
        };
        if (!offer(entry,initial) || !work.resume()) return false;
        return work.run(image,decoded,[&](unsigned id){return locate(arrivals.rows[id].at);},
                        [&](U32 ip,const TransferDecode::Data *at) {
            if (!at) return Step::Reject;
            const auto project=[&](U32,State state,bool) {
                const auto &ins=at->ins;
                if (!domain.step(ip,ins,at->ops,state)) return false;
                if (terminal_instruction(ins,image.pe.subsystem)) return true;
                const auto next=ip+ins.length;
                const auto kind=ins.meta.category;
                if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!ins.raw.imm[0].is_relative)
                        return kind==ZYDIS_CATEGORY_UNCOND_BR && transfer_dispatch(domain,ip,*at,state,offer);
                    // The fallthrough is the last job pushed and runs first.
                    const auto to=std::int64_t(next)+ins.raw.imm[0].value.s;
                    if (to>=entry && to<end && !offer(U32(to),state,true)) return false;
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) return true;
                }
                return offer(next,state);
            };
            return arrivals.apply(arrivals.rows[work.active],project).value_or(false) ? Step::Done : Step::Reject;
        });
    }
}
} // namespace dfa::native::xref
