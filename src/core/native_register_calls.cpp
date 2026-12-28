#include "native_register_calls.hpp"
#include "native_decode.hpp"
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

bool agrees(const EncodedInputs &decl,const WinRegisterUse &use) {
    const unsigned bias=use.count>decl.count;
    if (decl.count+bias!=use.count ||
        (bias && (!decl.optional_object || (use.vectors&1) || use.bits[0]!=64))) return false;
    for (unsigned i=0;i<decl.count;++i) {
        const bool fp=decl.floating&(1u<<i);
        const unsigned bits=use.bits[i+bias];
        if (fp!=bool(use.vectors&(1u<<(i+bias))) ||
            (fp ? bits!=decl.bits[i] : (bits!=decl.bits[i] && !(bits==32 && decl.bits[i]<32))))
            return false;
    }
    return true;
}
} // namespace

WinRegisterUse win64_register_use(const Image &image,std::uint32_t target,const CallInputs &in,
                                  const WinEntryReads &r) {
    if (in.count>4 || in.alternatives || in.stack[0] || in.trial.stack[0] || in.trial.recursive ||
        in.stack_use.count || in.stack_use.physical || in.bounded_body || r.conflict || r.self_call ||
        std::ranges::any_of(r.bytes,[](Byte mask){return mask!=0;})) return {};
    const auto owner=image.runtime_piece(target);
    if (!owner || !owner->win64_unwind || owner->entry!=target || owner->begin!=target ||
        owner->end!=owner->entry_end || (image.has_entry() && image.pe.entry_rva==target) ||
        image.go_code(target) || !image.pe.pe64 || image.pe.machine!=0x8664 ||
        !windows_user_subsystem(image.pe.subsystem)) return {};
    const auto symbol=win64_site_encoding(image,target);
    if (symbol.incompatible || (symbol.layout && symbol.layout->count>4)) return {};
    const bool known=in.resolved && !in.unresolved;
    const auto &trial=in.trial;
    const bool observed=r.complete && r.normal && !r.escaped;
    const bool outlined=known || trial || in.caller_trial;
    // An open edge does not erase a use on an already inspected
    // path. Keep positive reads independent of the much stronger
    // claim that all other inputs are absent.
    const bool prefix=r.normal && !r.escaped && !r.indexed &&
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
    WinRegisterUse use;
    use.count=static_cast<Byte>(in.count);
    const auto vector_mask=trial ? trial.vectors : in.vectors;
    Byte extension=0;
    for (unsigned i=0;i<4;++i) {
        const auto bit=1u<<i;
        unsigned width=trial ? trial.bits[i] : in.bits[i];
        bool fp=(vector_mask&bit)!=0;
        const auto integer=unsigned(r.gpr[i]|r.demanded[i]);
        const auto lanes=r.xmm[i];
        if ((integer && lanes) || (width && (fp ? integer : lanes))) return {};
        if (!width && (integer || lanes)) {
            // No invention of a tail in a closed prototype. A
            // scalar XMM position needs a numeric consumer.
            fp=lanes!=0;
            if (known || (trial && !trial.bits[i])) {
                // A closed numeric consumer in a direct helper can
                // extend a corroboration-only prefix. Never replace a
                // declared layout or fill an intervening hole.
                const auto downstream=bit<<(fp ? 4 : 0);
                if (!observed || i!=use.count || in.encoded || symbol.layout ||
                    (known && !in.corroborate) || !(r.downstream&downstream)) return {};
                extension|=static_cast<Byte>(bit);
            } else if (!observed && !prefix) return {};
            if (fp && !(r.typed&bit)) return {};
            width=fp ? (lanes==1 ? 32u : lanes==3 ? 64u : 0u) : read_width(integer);
            if (!width || i>use.count) return {};
        }
        if (!width) continue;
        if (fp) {
            if ((width!=32 && width!=64) || (r.consumed[i]&~(width==32 ? 1u : 3u))) return {};
            use.vectors|=static_cast<Byte>(bit);
            if (lanes && (r.typed&bit)) use.demanded|=static_cast<Byte>(bit);
        } else {
            const auto actual=read_width(r.demanded[i]);
            if (actual>width && !(width<32 && actual==32)) return {};
            if (actual) use.demanded|=static_cast<Byte>(bit);
            else if ((r.through&bit) && r.gpr[i] && read_width(r.gpr[i])==width)
                use.relayed|=static_cast<Byte>(bit);
        }
        use.bits[i]=static_cast<Byte>(width);
        use.count=std::max(use.count,static_cast<Byte>(i+1));
    }
    const auto all=(1u<<use.count)-1;
    for (unsigned i=0;i<use.count;++i) if (!use.bits[i]) return {};
    if (symbol.layout && !agrees(*symbol.layout,use)) return {};
    use.declared=in.encoded || symbol.layout.has_value();
    use.precise=known && !extension && (!in.corroborate || in.closed_stack);
    use.required=static_cast<Byte>(in.required|trial.required|extension);
    const auto positions=(all&~use.vectors)|(use.vectors<<4);
    const bool forwarded=r.through&~positions;
    use.closed=observed && !forwarded;
    use.receiver=symbol.layout && symbol.layout->optional_object &&
                 symbol.layout->count==use.count;
    use.partial=!observed && !known;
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
        if (in.empty_trial && !in.closed_stack) return {};
        if (!r.normal && !in.empty_peers && !use.precise) return {};
        if (r.modified || r.escaped || (owner->handler_flags && !use.declared)) return {};
        use.precise|=in.closed_stack && in.empty_trial;
        // A bare return can still be an empty destructor. Keep an
        // inherited receiver distinct from a computed scalar result.
        use.independent_value=r.scalar_result && !r.returned_storage && !r.modified;
        if (use.partial && !in.empty_peers && !use.declared) return {};
        // A nested Itanium name may denote an instance method.
        // Do not discard a possible forwarded receiver.
        const bool confirmed_empty=use.declared && use.corroborated &&
                                   (!use.receiver || !(r.through&1));
        use.peers=in.empty_peers || (!use.closed && !use.precise && !confirmed_empty);
    } else {
        const bool supported=(use.demanded|use.relayed)==all;
        if (!outlined && (!supported || (!observed && !prefix))) return {};
        if (!known && !(use.demanded || (trial && use.vectors))) return {};
        if (use.partial && (!trial || !trial.peers) &&
            (!prefix || !supported)) return {};
        if (use.partial && !use.declared && (in.entry_reads || in.stack_use.check_return)) return {};
        use.peers=!use.precise && !use.closed && !use.declared;
        if (!use.declared && use.demanded!=all && (trial || !known)) use.peers=true;
        if (trial.typed_setup || extension) use.peers=true;
    }
    use.valid=true;
    return use;
}

bool WinRegisterUse::match(const WinRegisterSetup &s,bool &check_peers) const {
    if (!valid) return false;
    if (!count) {
        if (s.stack || s.unknown || s.gpr || s.xmm || s.duplicates) return false;
        // With a closed body an intermediate value already consumed
        // on every path is not a pending argument. An open forwarded
        // call still needs genuine absence of setters.
        if (s.assigned && ((!closed && !precise && !declared) || peers || !corroborated)) return false;
        // Saving the caller's own arguments need not prepare this
        // call. Require a second closed proof when no reset precedes
        // it. An indirect forwarding edge remains a reason to stop.
        if (!s.reset && (peers || (!declared && s.saved_input &&
            (!closed || !precise || !corroborated || !independent_value ||
             s.assigned || s.saved_memory)))) return false;
        check_peers=peers;
        return true;
    }
    const auto mask=(1u<<count)-1;
    const auto integer=mask&~vectors;
    if (s.stack || (s.duplicates&mask)) return false;
    const unsigned possible=integer|(unsigned(vectors)<<4);
    const auto other=(s.gpr|(unsigned(s.xmm)<<4))&~possible;
    // Positions prepared inside a predecessor can be ordinary
    // temporaries. A newer complete group must be established on
    // *every* path since the split. A single extra setter in the
    // final group or any conflicting duplicate remains a veto.
    const bool complete_group=(s.common&possible)==possible;
    const bool final_group=complete_group && !(s.recent&~possible);
    const bool preceding=other && !s.duplicates && final_group && demanded==mask;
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
    unsigned fresh=0;
    for (unsigned i=0;i<count;++i) {
        const auto bit=1u<<i;
        if (vectors&bit) {
            if (s.lanes[i]&(bits[i]/32)) fresh|=bit;
            else if (!(s.inherited&bit) || !(demanded&bit)) return false;
        } else {
            if (s.bits[i]<bits[i]) return false;
            if (s.fresh[i]>=bits[i]) fresh|=bit;
            else if (!(s.original&bit) || !(demanded&bit)) return false;
        }
    }
    if (required&~fresh) return false;
    // A complete entry walk does not prove that a supplied but
    // unused argument is absent. Confirm the end independently
    // whenever a possible next position survives the predecessor.
    check_peers=peers || needs_extent || (preceding && !corroborated) ||
                (!declared && ((s.gpr|s.xmm)&next));
    if (fresh!=mask) {
        // Only the original, unmodified position can pass through
        // without a setter. A value relayed by the target without a
        // consumer there always needs a genuine definition here.
        const auto forwarded=mask&~fresh;
        const auto available=(s.original&~vectors)|(s.inherited&vectors);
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
