#include "native_abi.hpp"
#include "native_register_calls.hpp"
#include "native_decode.hpp"
#include "native_exception.hpp"
#include "native_image.hpp"
#include <algorithm>
#include <bit>

namespace dfa::native {
namespace {
using Byte=std::uint8_t;

unsigned read_width(unsigned mask) {
    // A high-byte read alone cannot establish a low scalar position.
    if (!mask || !(mask&1)) return 0;
    return 8u*std::bit_ceil(static_cast<unsigned>(std::bit_width(mask)));
}

bool agrees(const EncodedInputs &decl,const WinEntryReads &reads,
            const WinRegisterUse &use,Byte &setters) {
    const unsigned bias=use.count>decl.count;
    if (decl.count+bias!=use.count ||
        (bias && (!decl.optional_object || (use.vectors&1) || use.bits[0]!=64))) return false;
    for (unsigned i=0;i<decl.count;++i) {
        const bool fp=decl.floating&(1u<<i);
        const unsigned bits=use.bits[i+bias];
        if (!decl.bits[i] && bits!=32) {
            // Win64 gives a named type one physical ordinal. Its
            // spelling cannot distinguish an enum from an aggregate,
            // its width, or whether a pointer was passed instead.
            // A full GPR dword is checked by the ordinary physical
            // matching rules below (including fresh relays). For a
            // shorter use require the exact low bytes plus a setter
            // or a verified same-type transport from this caller.
            const unsigned bit=1u<<(i+bias);
            const auto read=reads.demanded[i+bias];
            if (fp || (use.vectors&bit) || !reads.complete || !reads.normal ||
                reads.indexed || reads.escaped || reads.returned_storage ||
                !(use.demanded&bit) || (read!=1 && read!=3) ||
                (bits!=8 && bits!=16)) return false;
            setters|=static_cast<Byte>(bit);
            continue;
        }
        if (fp!=bool(use.vectors&(1u<<(i+bias))) ||
            (fp ? bits!=decl.bits[i] : (bits!=decl.bits[i] && !(bits==32 && decl.bits[i]<32))))
            return false;
    }
    return true;
}

// A physical register can be a direct consumer, a transport, or an
// unrelated live alternative at the same ordinal. Use one projection
// of the entry audit for register-only and stack-bearing calls. Keep
// the contiguous low-byte tests separate from the nominal type width.
struct RegisterProjection {
    WinRegisterUse use;
    Byte routed=0,extension=0,untyped=0;
    Byte seen=0,witnessed=0,exact=0;

    struct Prefix {
        const CallInputs &in;
        bool known,observed,outlined,declared,available;
    };

    bool resolve(const WinEntryReads &r,const Prefix *prefix=nullptr,unsigned checked_scalar=0) {
        const bool stack=!prefix;
        const auto source=use.vectors;
        if (!stack) use.vectors=0;
        const bool numeric=prefix && prefix->observed && r.normal && !r.indexed && !r.returned_storage;
        const bool classify=numeric && !prefix->declared && !prefix->in.entry_reads &&
                            !prefix->in.stack_use.check_return;
        const bool echo=classify && r.typed && !r.modified && !r.self_call && !r.untraced &&
                        !prefix->outlined && !prefix->in.count;
        const bool route=prefix && prefix->observed && !prefix->declared && !prefix->known &&
                         !prefix->in.trial;
        for (unsigned i=0;i<4;++i) {
            const auto bit=static_cast<Byte>(1u<<i);
            unsigned width=use.bits[i];
            bool fp=source&bit;
            auto integer=unsigned(r.gpr[i]|(stack ? 0 : r.demanded[i]));
            // Only a full home reload at the next hop can explain an
            // interior permutation. It cannot establish a final ordinal.
            if (route && !integer && !width && i && i+1<prefix->in.count &&
                (prefix->in.unresolved&bit) && r.routed[i]==255 && (r.through&bit)) {
                integer=255;
                routed|=bit;
            }
            // A return copy needs a distinct numeric exit. An exponent
            // test on a bit copy still needs a typed caller definition.
            const auto echoed=echo ? r.returned_scalar(i) : 0u;
            const auto lanes=echoed ? (echoed==32 ? 1u : 3u) : r.xmm[i];
            if ((integer && lanes) || (width && (fp ? integer : lanes))) return false;
            const bool classified=classify && !r.numeric[i] && lanes==r.consumed[i] &&
                ((lanes==1 && r.exponent[i]==1) || (lanes==3 && r.exponent[i]==2));
            if (!width && (integer || lanes)) {
                fp=lanes!=0;
                if (stack) {
                    if (fp) {
                        use.vectors|=bit;
                        if (!(r.typed&bit)) untyped|=bit;
                        // The caller and a separate peer must establish
                        // the precision of an unconsumed whole copy.
                        if (lanes==15 && !r.consumed[i]) {untyped|=bit;continue;}
                    }
                } else {
                    if (i>use.count || (fp && !(r.typed&bit) && !classified && !echoed)) return false;
                    if (prefix->known || prefix->in.trial) {
                        const auto downstream=bit<<(fp ? 4 : 0);
                        if (!prefix->observed || i!=use.count || prefix->declared ||
                            (prefix->known && !prefix->in.corroborate) ||
                            (!(r.downstream&downstream) && !classified)) return false;
                        extension|=bit;
                    } else if (!prefix->available) return false;
                }
                width=fp ? (lanes==1 ? 32u : lanes==3 ? 64u : 0u) :
                      stack ? WinEntryReads::physical_width(integer) : read_width(integer);
                if (!width) return false;
            }
            if (!width) continue;
            if (fp) {
                const auto mask=width==32 ? 1u : 3u;
                if ((width!=32 && width!=64) || (r.consumed[i]&~mask)) return false;
                use.vectors|=bit;
                const bool tested=(checked_scalar&r.closed_classifier&bit) && !r.numeric[i] &&
                                  r.exponent[i]==width/32 && lanes==r.consumed[i];
                if (lanes && ((r.typed&bit) || tested)) {
                    use.demanded|=bit;
                    if (lanes==mask) {seen|=bit;witnessed|=bit;}
                } else if (echoed && echoed==width) {
                    use.return_copy|=bit;
                    use.demanded|=bit;
                } else if (classified && width==32u*r.exponent[i]) {
                    use.classified|=bit;
                    use.demanded|=bit;
                } else if (numeric && prefix->known && !prefix->in.trial &&
                           !(r.through&bit) && (source&bit) && r.consumed[i]==mask)
                    use.scalar_copies|=bit;
            } else if (stack) {
                const auto raw=WinEntryReads::physical_width(r.gpr[i]);
                const auto actual=WinEntryReads::physical_width(r.demanded[i]);
                if (raw==width || actual==width) seen|=bit;
                if (actual<=width && actual>=std::min(width,32u)) witnessed|=bit;
                if (!r.consumed[i] && actual==width && (!r.gpr[i] || raw==width)) exact|=bit;
            } else {
                const auto actual=read_width(r.demanded[i]);
                if (actual>width && !(width<32 && actual==32)) return false;
                if (actual) use.demanded|=bit;
                else if ((routed&bit) || ((r.through&bit) && r.gpr[i] && read_width(r.gpr[i])==width))
                    use.relayed|=bit;
            }
            use.bits[i]=static_cast<Byte>(width);
            use.count=static_cast<Byte>(std::max(i+1,unsigned(use.count)));
        }
        return true;
    }
};
} // namespace

bool WinEntryReads::corroborate(WinStackUse &use) const {
    if (conflict || (use.recheck && !normal) || (use.discover && (!normal || !complete))) return false;
    if (!scalar_result && (returned_storage || (use.check_return && !complete))) use.physical=true;
    RegisterProjection proof;
    proof.use.bits=use.bits;
    proof.use.vectors=use.vectors;
    if (!proof.resolve(*this)) return false;
    use.bits=proof.use.bits;
    use.vectors=proof.use.vectors;
    use.untyped|=proof.untyped;
    for (unsigned i=0;i<bytes.size();++i) {
        const auto observed=physical_width(bytes[i]);
        if (!observed && bytes[i]) return false;
        if (use.declared) {
            if (observed>use.stack[i] || ((floating&~use.floating)&(1u<<i))) return false;
            if (observed) use.gaps&=static_cast<std::uint16_t>(~(1u<<i));
            else if (use.recheck && use.stack[i] && !(use.gaps&(1u<<i))) return false;
            continue;
        }
        if (use.recheck && use.stack[i]>observed) return false;
        if (observed>use.stack[i]) {
            if (use.stack[i] || !use.open) return false;
            use.stack[i]=static_cast<Byte>(observed);
            if (floating&(1u<<i)) use.floating|=1u<<i;
            use.count=std::max(use.count,static_cast<Byte>(i+1));
        }
    }
    if (complete && normal) use.open=false;
    return true;
}

// A byte seen in a transport is not by itself the witness for a
// missing position. Require a live path to a real consumer, including
// through saves and reloads. Copies can be wider than that use.
bool WinEntryReads::observed_positions(const WinStackUse &use,unsigned must_use,bool exact_integer,
                                       unsigned checked_scalar) const {
    if (!normal || conflict || returned_storage || use.physical || !use.count || use.untyped || use.gaps)
        return false;
    RegisterProjection proof;
    proof.use.bits=use.bits;
    proof.use.vectors=use.vectors;
    if (!proof.resolve(*this,nullptr,checked_scalar) || proof.use.bits!=use.bits || proof.use.vectors!=use.vectors ||
        ((proof.witnessed&must_use)|(proof.seen&~must_use))!=15) return false;
    if (exact_integer && (proof.exact!=15 || bytes!=needed)) return false;
    for (unsigned i=0;i<bytes.size();++i) {
        const auto bits=physical_width(bytes[i]);
        if (i>=use.count) {
            if (bytes[i] || (exact_integer && use.stack[i])) return false;
        } else if (!use.stack[i] || !bits || (bits!=use.stack[i] &&
            (exact_integer || bits>=32 || use.stack[i]!=32 || (use.floating&(1u<<i))))) return false;
    }
    return true;
}

WinRegisterUse WinEntryReads::register_inputs(const Image &image,std::uint32_t target,
                                             const CallInputs &in) const {
    const auto &r=*this;
    if (in.count>4 || in.unsupported_vectors || in.alternatives || in.stack[0] || in.trial.stack[0] || in.trial.recursive ||
        in.stack_use.count || in.stack_use.physical || in.bounded_body || r.conflict ||
        (r.self_call && !r.self_inputs[0]) ||
        std::ranges::any_of(r.bytes,[](Byte mask){return mask!=0;})) return {};
    const auto owner=image.runtime_piece(target);
    const bool leaf=!owner && r.unframed_return && in.empty_trial && in.closed_stack &&
        in.fresh_result && !in.count && in.resolved && !in.unresolved && !in.trial &&
        !in.encoded && !in.entry_reads && !in.stack_use.check_return;
    if ((!leaf && (!owner || !owner->win64_unwind || owner->entry!=target || owner->begin!=target ||
        owner->end!=owner->entry_end)) || (image.has_entry() && image.pe.entry_rva==target) ||
        abi_at(image,target).id!=AbiId::Win64) return {};
    const auto symbol=win64_site_encoding(image,target);
    if (symbol.incompatible || (symbol.layout && symbol.layout->count>4)) return {};
    const bool known=in.resolved && !in.unresolved;
    const auto &trial=in.trial;
    const bool observed=r.complete && (r.normal || r.terminated) && !r.escaped;
    const bool outlined=known || trial || in.caller_trial;
    // An open edge does not erase a use on an already inspected
    // path. Keep positive reads independent of the much stronger
    // claim that all other inputs are absent.
    // A tail may copy the address of its own home area (for example
    // to construct a va_list). Preserve direct positive observations
    // made before that transfer. It cannot prove an absent argument.
    const bool tail_home=r.complete && r.escaped && !r.local_escape && !r.nonhome_escape &&
                         !r.returned_storage && !in.entry_reads && !in.stack_use.check_return;
    const bool register_table=in.open_dispatch && r.registers_only && !r.saved_home && !r.escaped;
    const bool prefix=r.normal && (!r.escaped || tail_home) && (!r.indexed || register_table) &&
                      (symbol.layout || in.count || trial ||
                       std::ranges::any_of(r.demanded,[](Byte v){return v!=0;}));
    if (!observed && !outlined && !in.empty_peers && !prefix) return {};
    if (r.returned_storage && !r.scalar_result) return {};
    // A result buffer may travel through a nonvolatile register
    // or a spill. Accept a mutated receiver only if a real read of
    // the previous contents or a separate result disambiguates it.
    if ((in.entry_reads || in.stack_use.check_return) &&
        !((observed || (prefix && symbol.layout && (r.prior_contents&1))) &&
          (r.scalar_result || (r.prior_contents&1)))) return {};
    RegisterProjection proof;
    const RegisterProjection::Prefix request{in,known,observed,outlined,
        in.encoded || symbol.layout.has_value(),observed || prefix};
    auto &use=proof.use;
    use.count=static_cast<Byte>(in.count);
    use.vectors=trial ? trial.vectors : in.vectors;
    if (trial) use.bits=trial.bits;
    else std::copy_n(in.bits.begin(),4,use.bits.begin());
    if (!proof.resolve(r,&request)) return {};
    if (!symbol.layout && (use.relayed&in.deferred_moves)) return {};
    const auto extension=proof.extension,routed=proof.routed;
    const auto all=(1u<<use.count)-1;
    for (unsigned i=0;i<use.count;++i) if (!use.bits[i]) return {};
    Byte setters=0;
    if (symbol.layout && !agrees(*symbol.layout,r,use,setters)) return {};
    use.declared=in.encoded || symbol.layout.has_value();
    use.precise=known && !extension && (!in.corroborate || in.closed_stack);
    use.required=static_cast<Byte>(in.required|trial.required|extension|use.classified|use.return_copy);
    use.records=static_cast<Byte>(setters&~use.required);
    use.required|=setters;
    use.explicit_setters=use.required;
    const auto positions=(all&~use.vectors)|(use.vectors<<4);
    const bool forwarded=r.through&~positions;
    use.closed=observed && !forwarded;
    if (use.return_copy && (!use.closed || use.demanded!=all)) return {};
    use.receiver=symbol.layout && symbol.layout->optional_object &&
                 symbol.layout->count==use.count;
    use.partial=!observed && !known;
    use.terminal=!r.normal && r.terminated;
    // A home address at a tail is an open observation. Completing
    // that walk must not discard a separate caller trial when each
    // member is already consumed at its exact width. Keep the trial
    // open: the site and independent peers must still support it.
    bool peer_prefix=tail_home && in.caller_trial && trial.peers && !use.declared &&
        use.partial && r.normal && r.independent_return && !r.indexed && !use.vectors &&
        use.count==in.count && use.demanded==all && !((r.untraced|r.saved_home)&15u&~all);
    for (unsigned i=0;peer_prefix && i<use.count;++i)
        peer_prefix=WinEntryReads::physical_width(r.demanded[i])==use.bits[i];
    if (r.self_scalar) {
        // Only calls back into this exact body are reachable. Every
        // resubmission has independent physical consumers in the body.
        // The outer site must also use the same numeric result.
        if (!r.self_call || !observed || !r.normal || !r.independent_return || r.indexed ||
            use.vectors || use.declared || !use.count || use.demanded!=all || routed ||
            (!known && !trial) || r.self_inputs!=use.bits) return {};
        use.self_scalar=r.self_scalar;
        use.closed=true;
    } else if ((tail_home && !peer_prefix) || routed || r.self_call) {
        if (r.indexed || !r.normal || use.vectors || use.count<2 || use.count>4 ||
            (use.demanded|routed)!=all || (r.through&15u&~all) ||
            (routed && !std::has_single_bit(routed))) return {};
        use.precise=false;
        use.closed=false;
        use.require_group=true;
        use.required=static_cast<Byte>(all);
        if (r.self_call) {
            if (routed || !r.independent_return || !r.complete) return {};
            for (unsigned i=0;i<4;++i)
                if (r.self_inputs[i]<use.bits[i] || ((i<use.count)!=bool(r.self_inputs[i]))) return {};
            use.allow_original=true;
            use.required=use.explicit_setters;
        }
    }
    if (use.terminal) {
        // An exit is not evidence of an argument count. A short bank
        // needs an independent, exact register layout, consumers at
        // those widths and no live suffix at a downstream call.
        if (!observed || !use.count || use.vectors || use.demanded!=all ||
            in.entry_reads || in.stack_use.check_return || r.indexed) return {};
        if (use.count<4) {
            if (!known || in.trial || in.count!=use.count || forwarded || r.untraced ||
                r.modified || r.returned_storage || r.self_call || use.receiver) return {};
            for (unsigned i=0;i<use.count;++i)
                if (use.bits[i]<32 || use.bits[i]!=WinEntryReads::physical_width(r.demanded[i]) ||
                    use.bits[i]!=in.bits[i]) return {};
        }
        use.required=static_cast<Byte>(all);
    }
    // Independently complete physical coverage of all four GPRs.
    // For the forwarded position the two-helper proof above must
    // hold. A mere copy in the first body never qualifies.
    use.verified_bank=observed && (use.terminal || routed) && use.count==4 &&
        (use.demanded|routed)==15 && !use.vectors && !r.self_call && !r.returned_storage &&
        !r.indexed && !r.untraced && !in.entry_reads && !in.stack_use.check_return;
    if (use.receiver && use.count<4 && symbol.layout->count) {
        const bool last_fp=symbol.layout->floating&(1u<<(symbol.layout->count-1));
        use.optional_last=static_cast<Byte>(1u<<(use.count+(last_fp ? 4 : 0)));
    }
    // A signature alone cannot turn an unknown byte into an
    // argument. Require the corresponding consumption and an
    // ordinary return, even with a declaration.
    const bool direct=known && use.count && use.declared && !r.escaped && !r.indexed &&
                      !r.returned_storage && !in.entry_reads && !in.stack_use.check_return;
    use.corroborated=use.demanded==all && (observed || (prefix && use.declared) || direct);
    if (!use.count) {
        if (in.ambiguous_empty && (!use.declared || use.receiver)) return {};
        if (in.audit_empty_vectors && (!observed || r.through)) return {};
        if (in.empty_trial && !in.closed_stack) return {};
        if (!r.normal && !in.empty_peers && !use.precise) return {};
        if (r.modified || r.escaped) return {};
        if (owner && owner->handler_flags && !use.declared) {
            // The existence of a personality record does not imply a
            // landing pad. Only a verified, empty call-site table can
            // discharge this veto for a fresh result.
            if (!in.empty_trial || !in.closed_stack || !in.fresh_result || !r.complete ||
                !r.normal || r.through || !r.scalar_result) return {};
            const auto eh=ExceptionRootScan(image).gnu_cleanup(*owner);
            if (!eh.gnu_roots || !eh.cleanup_only || !eh.paths.empty()) return {};
        }
        use.precise|=in.closed_stack && in.empty_trial;
        // A bare return can still be an empty destructor. Keep an
        // inherited receiver distinct from a computed scalar result.
        use.produced=in.fresh_result || (observed && r.normal && r.allocator_result && !r.through);
        use.independent_value=(r.scalar_result || (use.produced && known && in.closed_stack && !r.through)) &&
                              !r.returned_storage && !r.modified;
        if (use.partial && !in.empty_peers && !use.declared) return {};
        // A nested Itanium name may denote an instance method.
        // Do not discard a possible forwarded receiver.
        const bool confirmed_empty=use.declared && use.corroborated &&
                                   (!use.receiver || !(r.through&1));
        use.empty_function=confirmed_empty && !r.through && in.encoded && known &&
            symbol.layout && !symbol.layout->count && !symbol.layout->optional_object &&
            !symbol.layout->qualified_member;
        use.peers=in.empty_peers || in.receiver_trial || (!use.closed && !use.precise && !confirmed_empty);
    } else {
        const bool supported=(use.demanded|use.relayed)==all;
        if (!outlined && (!supported || (!observed && !prefix))) return {};
        if (!known && !(use.demanded || (trial && use.vectors))) return {};
        if (use.partial && (!trial || !trial.peers) &&
            (!prefix || !supported)) return {};
        if (use.partial && !use.declared && (in.entry_reads || in.stack_use.check_return)) return {};
        use.peers=!use.precise && !use.closed && !use.declared;
        if (!use.declared && use.demanded!=all && (trial || !known)) use.peers=true;
        // A raw move by itself needs independent scalar setups. A
        // complete walk can instead witness an exact same-width real
        // operation after the transport, including through a spill.
        bool numeric=use.closed && !r.indexed && use.demanded==all;
        for (unsigned i=0;i<use.count && numeric;++i) if (trial.typed_setup&(1u<<i))
            numeric=(r.typed&(1u<<i)) && r.consumed[i]==(use.bits[i]==32 ? 1 : 3);
        // A complete walk through a direct classifier can have a
        // narrower ordinary summary because the scalar never enters
        // the integer bank. The site must supply an exact typed value
        // as well as every position in the same local group.
        const bool local_class=extension && extension==use.classified && numeric &&
            !trial && known && in.corroborate && !r.self_call && !r.untraced &&
            !(extension&~r.closed_classifier);
        if ((trial.typed_setup && !numeric) || (extension && !local_class) || use.terminal || use.require_group)
            use.peers=true;
        // The first floating ordinal distinguishes an optional
        // receiver from an ordinary first parameter. Check the
        // numeric consumers independently of the symbol spelling.
        if (symbol.layout && use.vectors && use.precise && numeric && !trial &&
            !use.peers && !use.records && !use.classified && !use.return_copy &&
            !use.scalar_copies && !in.entry_reads && !in.stack_use.check_return &&
            !r.through && !r.self_call && !r.returned_storage && r.normal &&
            (r.typed&use.vectors)==use.vectors) {
            bool exact=std::all_of(symbol.layout->bits.begin(),
                symbol.layout->bits.begin()+symbol.layout->count,[](unsigned bits){return bits!=0;});
            for (unsigned i=0;i<4;++i) {
                if (use.vectors&(1u<<i))
                    exact&=r.numeric[i]==use.bits[i]/32 && r.consumed[i]==(use.bits[i]==32 ? 1 : 3);
                else if (r.return_lanes&(15u<<(4*i))) exact=false;
            }
            use.typed_declaration=exact;
        }
    }
    use.valid=true;
    return use;
}

// A loop can keep a scalar accumulator in a volatile argument
// register across a private helper. Require the physical register to
// be absent from the entire helper and consumed alongside its result.
// Do not use this to supply a missing setter or an open prototype.
bool WinRegisterUse::scalar_continuation(const WinRegisterSetup &s,const WinEntryReads &r) const {
    if (!valid || !closed || !corroborated || count<2 || count>4 || vectors || relayed ||
        require_group || partial || terminal || receiver || peers || physical ||
        (!precise && !self_scalar) || !s.combined || !s.next_scalar || !r.untouched ||
        (self_scalar && self_scalar!=s.next_scalar) || s.unknown || s.frame_unknown ||
        s.duplicates || s.stack || s.non_home_save || s.prior.competing) return false;
    const auto bank=(1u<<count)-1;
    if (demanded!=bank || (s.common&bank)!=bank || (s.continuous&bank)!=bank ||
        (s.gpr&bank)!=bank || (s.combined&~s.xmm) ||
        ((s.combined<<4)&~r.untouched)) return false;
    // No other active setter survives the join. Additional live
    // alternatives in an occupied position must have been displaced
    // by a definite, fully consumed GPR setup on every predecessor.
    const auto carried=unsigned(s.combined)<<4;
    if ((s.continuous|s.common)&~(bank|carried)) return false;
    const auto extras=(s.gpr|(unsigned(s.xmm)<<4))&~(bank|(bank<<4)|carried);
    if ((extras&s.recent) || (extras&~r.untouched)) return false;
    for (unsigned i=0;i<4;++i) {
        const auto bit=1u<<i;
        if (i<count && (s.bits[i]<bits[i] || s.written[i]<bits[i] ||
                        s.fresh[i]<bits[i])) return false;
        if ((extras&bit) && s.fresh[i]) return false;
        if ((extras&(bit<<4)) && s.lanes[i]) return false;
        if ((s.xmm&bit) && s.lanes[i] && !(r.untouched&(bit<<4))) return false;
        if ((s.combined&bit) && !(s.pending_lanes[i]&(s.next_scalar/32))) return false;
    }
    return true;
}

bool WinRegisterUse::match(const WinRegisterSetup &s,bool &check_peers,unsigned redirected) const {
    if (!valid) return false;
    if (!count) {
        if (s.stack || s.xmm || s.duplicates) return false;
        if ((s.unknown || s.gpr) && (!closed || !precise || !independent_value ||
            !produced || !s.consumes_result || peers)) return false;
        // A scalar update through an opaque pointer invalidates stack
        // values. With room beyond home, only accept it at this closed
        // site after every incoming path has reset its preparations.
        if (s.unknown) {
            if (s.gpr || !corroborated) return false;
            if (!s.home_only && (!s.indirect_only || !s.clear_call ||
                s.partial_stack || s.non_home_save || !s.reset_group())) return false;
        }
        if (s.gpr) {
            // With a verified free-function void parameter list and
            // no stack space beyond home, a stale live register on
            // one predecessor need not be an implicit receiver.
            const auto stale=s.gpr&~(s.tested|redirected);
            if (stale) {
                if (!empty_function || !s.home_only || s.unknown ||
                    ((s.common|s.recent|s.continuous)&stale)) return false;
                for (unsigned i=0;i<4;++i) if ((stale&(1u<<i)) && s.fresh[i]) return false;
            }
        }
        // With a closed body an intermediate value already consumed
        // on every path is not a pending argument. An open forwarded
        // call still needs genuine absence of setters.
        if (s.assigned && ((!closed && !precise && !declared) || peers || !corroborated)) return false;
        // Saving the caller's own arguments need not prepare this
        // call. Require a second closed proof when no reset precedes
        // it. An indirect forwarding edge remains a reason to stop.
        const bool checked_result=produced && s.consumes_result && !s.non_home_save;
        if (!s.reset && (peers || (!declared && s.saved_input &&
            (!closed || !precise || !corroborated || !independent_value ||
             ((s.assigned || s.saved_memory) && !checked_result))))) return false;
        check_peers=peers;
        return true;
    }
    const auto mask=(1u<<count)-1;
    const auto integer=mask&~vectors;
    if (s.stack || (s.duplicates&mask)) return false;
    const unsigned possible=integer|(unsigned(vectors)<<4);
    const auto other=(s.gpr|(unsigned(s.xmm)<<4))&~possible;
    if (typed_declaration && (other || s.prior.competing) && !s.duplicates && !s.unknown &&
        !s.frame_unknown && !s.non_home_save && !(s.recent&other) && (s.common&possible)) {
        // Each position has both an exact declarator and a machine
        // consumer. Older temporaries can survive an intervening
        // comparison, but every float still needs the right typed
        // producer on all paths. Only an all-vector declaration can
        // disambiguate a preserved lane with a competing integer.
        bool exact=true;
        for (unsigned i=0;i<count && exact;++i) {
            const auto bit=1u<<i;
            if (vectors&bit) {
                if (s.typed[i]==bits[i]/32 && (s.lanes[i]&(bits[i]/32))) continue;
                exact=vectors==15 && !((s.gpr|s.xmm)&bit) &&
                    s.prior.covers(bit,bits[i],true,s.assigned,s.duplicates,true);
            } else exact=(s.continuous&bit) && s.fresh[i]>=bits[i] && s.written[i]>=bits[i];
        }
        if (exact) { check_peers=false; return true; }
    }
    if (self_scalar) {
        if (self_scalar!=s.next_scalar || s.unknown || s.frame_unknown || other ||
            s.duplicates || s.non_home_save || (s.continuous&~possible)) return false;
        const unsigned originals=s.reset ? 0u : s.original&~s.assigned;
        for (unsigned i=0;i<count;++i) {
            const auto bit=1u<<i;
            if (s.bits[i]<bits[i]) return false;
            if ((s.continuous&bit) && s.fresh[i]>=bits[i] && s.written[i]>=bits[i]) continue;
            if (!(originals&bit) || (required&bit)) return false;
        }
        check_peers=false;
        return true;
    }
    if (classified) {
        if (s.unknown || s.frame_unknown || !s.whole_group(possible)) return false;
        for (unsigned i=0;i<count;++i)
            if ((classified&(1u<<i)) && s.typed[i]!=bits[i]/32) return false;
    }
    if (return_copy) {
        // A branch after the setter is allowed only if that exact
        // typed submission survived every predecessor without use.
        if (s.unknown || s.frame_unknown || other || s.duplicates ||
            (return_copy&~s.xmm) || (return_copy&~(s.continuous>>4))) return false;
        for (unsigned i=0;i<count;++i)
            if ((return_copy&(1u<<i)) && s.typed[i]!=bits[i]/32) return false;
    }
    // Positions prepared inside a predecessor can be ordinary
    // temporaries. A newer complete group must be established on
    // *every* path since the split. A single extra setter in the
    // final group or any conflicting duplicate remains a veto.
    const bool complete_group=(s.common&possible)==possible || s.whole_group(possible);
    // An independent self edge or repeated complete preparations
    // already fix all positions. Only still-original entry values may
    // survive a guard without a setter of their own.
    const bool retained=allow_original && !s.reset && !s.duplicates && s.assigned &&
        (s.assigned&~possible)==0 && s.assigned==s.continuous &&
        ((s.assigned|s.original)&possible)==possible && !other;
    if (terminal || require_group) {
        if (!s.whole_group(possible) && !retained) return false;
        // A possible alias alone cannot refute four independently
        // established registers. A scalar pointer update also needs
        // a complete audit when no reset dominates, or when its
        // width or operation cannot exclude a frame clobber. Use no
        // stack fact. Require independent matching owners below.
        if (terminal && count<4) {
            if (!s.reset || s.unset_arm || s.partial_stack || s.common!=mask ||
                s.recent!=mask || s.continuous!=mask) return false;
            if ((s.unknown || s.frame_unknown) && (s.literals&mask)!=mask) return false;
        } else if (s.unknown) {
            if ((!terminal && !relayed) || possible!=15 || s.common!=possible ||
                s.recent!=possible || s.continuous!=possible) return false;
            if (s.frame_unknown || !s.reset) {
                if (!verified_bank || !s.indirect_only || s.non_home_save) return false;
                for (unsigned i=0;i<4;++i)
                    if (s.fresh[i]<bits[i] || s.written[i]<std::min(32u,unsigned(bits[i]))) return false;
            }
        }
    }
    const bool final_group=complete_group && !(s.recent&~possible);
    // A complete independently known scalar layout can also explain
    // an older integer temporary. Every transported lane needs an
    // exact floating setter in the final group on all paths. This
    // never grows the layout or supplies a missing argument.
    bool typed_group=precise && scalar_copies && (demanded|scalar_copies)==mask &&
                     s.common==possible && s.recent==possible && !s.duplicates;
    for (unsigned i=0;i<count && typed_group;++i)
        if (scalar_copies&(1u<<i)) typed_group=s.typed[i]==bits[i]/32;
    const bool preceding=other && !s.duplicates && final_group && (demanded==mask || typed_group);
    if ((other || s.duplicates) && (!final_group ||
        ((!corroborated || (!declared && !closed && !precise)) && !preceding))) return false;
    const auto next=count<4 ? 1u<<count : 0u;
    // An extra in the correct bank can be the displaced last
    // argument of an instance method. A value in the other
    // bank alone cannot satisfy that alternative.
    const bool scalar_first=!(vectors&1) && bits[0]<=32 && s.written[0]==32 && (demanded&1);
    if (receiver && (other&optional_last) && !closed && !precise && !s.reset && !scalar_first)
        return false;
    const bool needs_extent=!closed && !precise && !declared && s.unknown;
    if (needs_extent && (!final_group || (demanded|relayed)!=mask)) return false;
    // A single pointer bias on an untouched entry register has the
    // same physical input as LEA reg,[reg+offset]. It can only supply
    // a separately witnessed, declared 64-bit position. It is never
    // a fresh setter and cannot corroborate an unobserved position.
    unsigned inherited=s.original;
    if (declared && corroborated && !partial && !s.reset && !s.unknown)
        for (unsigned i=0;i<count;++i)
            if (bits[i]==64) inherited|=s.adjusted&(1u<<i);
    unsigned fresh=0;
    for (unsigned i=0;i<count;++i) {
        const auto bit=1u<<i;
        if ((demanded&bit) && !((s.gpr|s.xmm)&bit) &&
            s.prior.covers(bit,bits[i],vectors&bit,s.assigned,s.duplicates)) {
            fresh|=bit;
            continue;
        }
        if (vectors&bit) {
            if (s.lanes[i]&(bits[i]/32)) fresh|=bit;
            else if (!(s.inherited&bit) || !(demanded&bit)) return false;
        } else {
            if (s.bits[i]<bits[i]) return false;
            if (s.fresh[i]>=bits[i]) fresh|=bit;
            else if (!(inherited&bit) || !(demanded&bit)) return false;
        }
    }
    if (required&~fresh) return false;
    // A complete entry walk does not prove that a supplied but
    // unused argument is absent. Confirm the end independently
    // whenever a possible next position survives the predecessor.
    check_peers=peers || needs_extent || (preceding && !corroborated && !typed_group) ||
                (!declared && ((s.gpr|s.xmm)&next));
    if (fresh!=mask) {
        // Only the original, unmodified position can pass through
        // without a setter. A value relayed by the target without a
        // consumer there always needs a genuine definition here.
        const auto forwarded=mask&~fresh;
        const auto available=(inherited&~vectors)|(s.inherited&vectors);
        if ((forwarded&~(demanded&available)) || (fresh&relayed)!=relayed ||
            other || s.stack || s.unknown) return false;
        if (!fresh && (s.assigned || s.reset || demanded!=mask)) return false;
        if ((!fresh && !precise && !declared) ||
            (!closed && !(declared && corroborated && !partial))) check_peers=true;
    }
    if (!precise && !closed) {
        // An opaque continuation may receive further positions.
        // A scratch use cannot excuse an earlier live setter here.
        if ((s.assigned&~possible) && !declared) {
            if (!complete_group || (other && !preceding) || s.duplicates) return false;
            if (!final_group || other) check_peers=true;
        }
        if (!declared && !(s.reset && fresh==mask && demanded==mask)) check_peers=true;
    }
    return true;
}
} // namespace dfa::native
