#include "native_noreturn.hpp"
#include "native_decode.hpp"
#include "native_exception.hpp"
#include "native_elf.hpp"
#include "native_unwind.hpp"
#include <bitset>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;

// GCC's EH return restores an *exception* stack and jumps to the
// installed continuation. A bare indirect JMP, a tail call, and POP;
// JMP without the dynamic stack replacement are not such a return.
// The ABI role is checked independently, against a unique ELF symbol.
struct ResumeExit {
    struct Address {
        int base,index,scale;
        std::int64_t disp;
        bool operator==(const Address &) const=default;
    };
    std::array<int,16> copy{};
    std::optional<Address> installed;
    int adjusted=-1;
    unsigned before=0,first=0;
    Reg popped=ZYDIS_REGISTER_NONE;
    bool nonlocal=false;
    void reset() {
        installed.reset();
        adjusted=-1;
        for (unsigned i=0;i<copy.size();++i) copy[i]=i;
        popped=ZYDIS_REGISTER_NONE;
    }
    ResumeExit() { reset(); }
    // Match a store through a computed stack address, installation of
    // that same address as SP, and consumption of the stored jump target.
    // Any unrelated write or an entry past the store breaks the proof.
    bool check(unsigned at,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
        const auto m=ins.mnemonic;
        const auto &d=ops[0];
        const auto reg=[](const auto &v) {
            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==64 ? gpr_number(v.reg.value) : -1;
        };
        const auto address=[&](const auto &v) -> std::optional<Address> {
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || ins.address_width!=64 ||
                (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return {};
            const int base=gpr_number(v.mem.base),index=gpr_number(v.mem.index);
            if ((base!=4 && base!=5) || index<0 || index>=16 || index==4 || index==5) return {};
            return Address{base,copy[index],v.mem.scale,v.mem.disp.value};
        };
        if (ins.operand_count_visible==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA)) {
            const int dst=reg(d),src=reg(ops[1]);
            if (dst>=0 && dst<16 && dst!=4) {
                if (dst==adjusted) adjusted=-1;
                if (m==ZYDIS_MNEMONIC_LEA && installed && address(ops[1])==installed)
                    adjusted=dst;
                if (installed && dst==installed->base && adjusted<0) installed.reset();
                copy[dst]=src>=0 && src<16 ? copy[src] : 16+static_cast<int>(at);
                popped=ZYDIS_REGISTER_NONE;
                return false;
            }
            if (m==ZYDIS_MNEMONIC_MOV && dst==4 && src>=0 && src==adjusted && installed) {
                before=at+ins.length;
                return false;
            }
            if (m==ZYDIS_MNEMONIC_MOV && d.size==64 && src>=0) {
                first=at+ins.length;
                installed=address(d);
                adjusted=-1;
                return false;
            }
        }
        if (before && at==before && m==ZYDIS_MNEMONIC_POP && reg(d)>=0 && d.reg.value!=ZYDIS_REGISTER_RSP) {
            popped=d.reg.value;
            before+=ins.length;
            return false;
        }
        if (before && at==before && m==ZYDIS_MNEMONIC_JMP && reg(d)>=0 &&
            popped!=ZYDIS_REGISTER_NONE && d.reg.value==popped && installed && !nonlocal) {
            nonlocal=true;
            return true;
        }
        reset();
        return false;
    }
};

bool runtime_contract(std::string_view label) {
    // Itanium EH ABI and standard library throw functions. The name
    // only admits a candidate for a full control-transfer check.
    return label=="_Unwind_Resume" || label=="__cxa_throw" || label=="__cxa_rethrow" ||
        label=="__cxa_call_unexpected" || label=="_ZSt9terminatev" || !libstdcpp_throw_abi(label).empty();
}
} // namespace

const NoReturnImports::Definition *NoReturnCalls::elf_definition(std::int64_t slot) const {
    const auto *def=slots->definition(slot);
    if (!def || image.function_range(def->begin)!=std::pair{def->begin,def->end}) return nullptr;
    const auto name=image.symbols->slot_name(image,def->slot);
    return !name.empty() && image.symbols->evidence_name(def->begin)==name ? def : nullptr;
}

// Statically linked runtime code often has no versioned import. Prove
// the absence of a normal return in the entire set of disjoint FDEs,
// including cold error arms and all declared exception entries. Every
// covered byte is decoded, even if a previous branch skipped it. Treat
// nonterminal calls as returning. This is never a join-elision proof.
bool NoReturnCalls::elf_runtime_exit(U32 target) const {
    const auto &symbols=image.symbols->load(image);
    const auto label=symbols.evidence_name(target);
    if (!label || symbols.elf_names_limited()) return false;
    const auto first=image.function_range(target);
    if (!first || first->first!=target) return false;
    if (!runtime_contract(*label) && !elf_eh_frame(image,target,first->second)) return false;

    constexpr U32 extent=4096;
    struct Piece {
        U32 begin,end;
        std::bitset<extent> starts;
        U32 sequence=0,transfer=0;
    };
    std::vector<Piece> pieces;
    std::vector<std::pair<unsigned,U32>> targets;
    const auto require=[&](U32 ip,bool call) {
        const auto range=image.function_range(ip);
        if (!range || (call && range->first!=ip)) return false;
        const auto [start,end]=*range;
        if (ip<start || ip>=end || end-start>extent) return false;
        unsigned index=0;
        while (index<pieces.size() && pieces[index].begin!=start) ++index;
        if (index==pieces.size()) {
            if (index>=16 || !image.readonly_section(start,end-start,true) ||
                !elf_unrelocated(image,start,end-start)) return false;
            pieces.push_back({start,end,{}});
        }
        targets.emplace_back(index,ip-start);
        return true;
    };
    if (!require(target,true)) return false;
    // A PLT reference to the runtime itself participates in this same
    // finite graph. Never recursively ask the cache to prove its caller.
    const auto endpoint=[&](std::int64_t slot) {
        if (classify(slot)!=Stop::None) return true;
        const auto *def=elf_definition(slot);
        return def && require(def->begin,true);
    };
    unsigned work=2048;
    for (unsigned i=0;i<pieces.size();++i) {
        const auto start=pieces[i].begin,end=pieces[i].end,n=end-start;
        const bool resume=symbols.evidence_name(start)=="_Unwind_Resume";
        if (elf_eh_frame(image,start,end)) {
            const auto eh=elf_exception_paths(image,start,end);
            if (!eh.gnu_roots || eh.format.find("unverified")!=std::string::npos) return false;
            for (const auto &path:eh.paths) if (!require(path.entry,false)) return false;
        } else if (const auto frame=plain_elf_frame(image,start,end);!frame || !frame->standard_cfa) {
            return false;
        }
        const auto bytes=code_at(start);
        if (bytes.size()<n || !image.contiguous_code(start,n)) return false;
        ResumeExit tail;
        for (U32 off=0;off<n;) {
            if (!work) return false;
            --work;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            if (!intel_decoder().read(bytes.subspan(off,n-off),ins,ops)) return false;
            pieces[i].starts.set(off);
            const auto ip=start+off;
            const bool restore=resume && tail.check(off,ins,ops);
            if (restore) {pieces[i].sequence=tail.first;pieces[i].transfer=off;}
            off+=ins.length;
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET || cat==ZYDIS_CATEGORY_INTERRUPT ||
                cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_UINTR || cat==ZYDIS_CATEGORY_VTX ||
                (cat==ZYDIS_CATEGORY_SYSTEM && ins.mnemonic!=ZYDIS_MNEMONIC_HLT) ||
                undefined_opcode(ins.mnemonic) || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return false;
            const bool jump=cat==ZYDIS_CATEGORY_UNCOND_BR,conditional=cat==ZYDIS_CATEGORY_COND_BR;
            const bool call=cat==ZYDIS_CATEGORY_CALL;
            if (!jump && off==n && !call) return false;
            if (restore || (!jump && !conditional && !(call && off==n))) continue;
            if (!ins.raw.imm[0].is_relative) {
                if (conditional || !endpoint(transfer_slot(ip,jump))) return false;
                continue;
            }
            const auto dest=std::int64_t(start)+off+ins.raw.imm[0].value.s;
            if (dest<0 || dest>=image.pe.image_size) return false;
            const auto address=static_cast<U32>(dest);
            if (address>=start && address<end) {
                if (call) return false;
                targets.emplace_back(i,address-start);
            } else if (!endpoint(elf_slot(ip,address)) && !require(address,call)) return false;
        }
        if (resume && !tail.nonlocal) return false;
    }
    return std::ranges::all_of(targets,[&](auto p){
        const auto &piece=pieces[p.first];
        if (piece.sequence && piece.sequence<=p.second && p.second<=piece.transfer) return false;
        return piece.starts.test(p.second);
    });
}
} // namespace dfa::native
