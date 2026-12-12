#include "native_use.hpp"
#include "native_function.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
using Reg=ZydisRegister;
Reg full(Reg r) { return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r); }

bool ordinary(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_BITBYTE: case ZYDIS_CATEGORY_CMOV:
    case ZYDIS_CATEGORY_CONVERT: case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_FLAGOP:
    case ZYDIS_CATEGORY_LOGICAL: case ZYDIS_CATEGORY_LOGICAL_FP: case ZYDIS_CATEGORY_POP:
    case ZYDIS_CATEGORY_PUSH: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_SETCC:
    case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX:
    case ZYDIS_CATEGORY_AVX2: case ZYDIS_CATEGORY_STRINGOP:
        return true;
    case ZYDIS_CATEGORY_COND_BR: return ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN;
    case ZYDIS_CATEGORY_UNCOND_BR: return ins.mnemonic==ZYDIS_MNEMONIC_JMP;
    default: return ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64;
    }
}

// Conditional writes and instructions with undefined results cannot prove
// that every bit of the enclosing register has been replaced.
bool replaces(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVBE: case ZYDIS_MNEMONIC_MOVD:
    case ZYDIS_MNEMONIC_MOVQ: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_POP:
    case ZYDIS_MNEMONIC_CDQ: case ZYDIS_MNEMONIC_CQO: case ZYDIS_MNEMONIC_IMUL:
        return true;
    default: return false;
    }
}

enum class Effect { Continue, Dead, Unproved };
Effect access(const Image &image,std::uint32_t ip,const FunctionOp &op,Reg target) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    if (op.no_return) return Effect::Unproved;
    if (m==ZYDIS_MNEMONIC_NOP) return Effect::Continue;
    if (m==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible && ins.operand_width==64 &&
        ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
        // At an ordinary ABI return, keep both potential integer result
        // registers as well as those that must survive the function.
        return target==ZYDIS_REGISTER_RAX || target==ZYDIS_REGISTER_RDX || nonvolatile_gpr(target,image.sysv_abi())
            ? Effect::Unproved : Effect::Dead;
    }
    // Calls can observe private arguments even in otherwise volatile GPRs.
    if (!ordinary(ins)) return Effect::Unproved;
    const auto *args=op.ops;
    ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
    // The function cache has only visible operands. Recover implicit
    // dependencies such as CL in a variable shift or AH in SAHF.
    if (ins.operand_count!=ins.operand_count_visible) {
        const auto bytes=image.at(ip,true);
        ZydisDecodedInstruction decoded;
        if (bytes.size()<ins.length || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,
            bytes.data(),ins.length,&decoded,all)) || decoded.length!=ins.length ||
            decoded.mnemonic!=m || decoded.operand_count!=ins.operand_count) return Effect::Unproved;
        args=all;
    }
    if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && ins.operand_count_visible==2 &&
        args[0].type==ZYDIS_OPERAND_TYPE_REGISTER && args[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        args[0].reg.value==args[1].reg.value && args[0].size>=32 && full(args[0].reg.value)==target)
        return Effect::Dead;
    // Check every read before accepting a write, including the address
    // input of a load that writes its own base register.
    bool killed=false;
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto &v=args[i];
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (full(v.mem.base)==target || full(v.mem.index)==target))
            return Effect::Unproved;
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || full(v.reg.value)!=target) continue;
        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) return Effect::Unproved;
        if (v.actions==ZYDIS_OPERAND_ACTION_WRITE && v.size>=32 && replaces(m)) killed=true;
    }
    return killed ? Effect::Dead : Effect::Continue;
}
} // namespace

bool dead_after_branch(const Image &image,const FunctionCode &code,std::uint32_t branch_rva,Reg reg) {
    const auto target=full(reg);
    if (target<ZYDIS_REGISTER_RAX || target>ZYDIS_REGISTER_R15 || target==ZYDIS_REGISTER_RSP ||
        code.fragment || code.overlap || !code.partial.empty()) return false;
    // A path stops at its first proven overwrite. Every queued address
    // thus has the same live input and needs to be followed only once.
    std::array<std::uint32_t,16> work{branch_rva};
    unsigned size=1,left=64;
    for (unsigned n=0;n<size;++n) {
        auto i=code.ops.find(work[n]);
        if (i==code.ops.end() || (n==0 && i->second.ins.meta.category!=ZYDIS_CATEGORY_COND_BR)) return false;
        for (;;) {
            if (!left) return false;
            --left;
            const auto &[ip,op]=*i;
            const auto effect=access(image,ip,op,target);
            if (effect==Effect::Unproved) return false;
            if (effect==Effect::Dead) break;
            const auto kind=op.ins.meta.category;
            if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!op.direct || !op.destination) return false;
                const auto end=work.begin()+size;
                if (std::find(work.begin(),end,*op.direct)==end) {
                    if (size==work.size()) return false;
                    work[size++]=*op.direct;
                }
                if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
            }
            ++i;
            if (i==code.ops.end() || std::uint64_t(ip)+op.ins.length!=i->first) return false;
        }
    }
    return true;
}

// Use the existing predicate inversion for short, single-entry arms.
// Keep the exit instruction when no common continuation can be proved.
void structure_alternatives(const Image &image,FunctionCode &code,FunctionBody &body) {
    if (!code.has_targets || code.fragment || code.overlap || !code.local_branches_known() ||
        !code.jumps.empty() || !code.switches.empty()) return;
    using Kind=BodyRowKind;
    auto &rows=body.rows;
    const auto end=code.ops.end();
    auto label=[&](std::uint32_t ip) {
        const auto it=std::lower_bound(rows.begin(),rows.end(),ip,
            [](const BodyRow &r,std::uint32_t at){return r.rva<at;});
        if (it==rows.end() || it->rva!=ip || it->kind!=Kind::Text || !it->text.starts_with('L') ||
            (image.project && !image.project->label(ip).empty())) return rows.size();
        return static_cast<std::size_t>(it-rows.begin());
    };
    auto straight=[&](auto first,auto last) {
        if (first==end || last==end || first->first>=last->first) return false;
        unsigned left=32;
        for (auto it=first;it!=last;++it) {
            const auto &[ip,op]=*it;
            const auto kind=op.ins.meta.category;
            if (!left-- || (it!=first && op.incoming) || op.no_return || op.guard_end || op.loop_head ||
                kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR ||
                terminal_instruction(op.ins,image.pe.subsystem) ||
                std::uint64_t(ip)+op.ins.length!=std::next(it)->first) return false;
        }
        return true;
    };
    bool merged=false;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &row=rows[i];
        if ((row.kind!=Kind::Condition && row.kind!=Kind::LoadedCondition) || row.indented) continue;
        const auto &op=*row.op;
        if (!op.comparisons || op.guard || op.loop_latch || !op.destination || !op.direct ||
            op.destination->incoming!=op.comparisons) continue;
        // The row starts at the first CMP/TEST or at its folded load.
        auto branch=code.ops.find(row.rva);
        const auto distance=2u*op.comparisons-(row.kind==Kind::Condition ? 1u : 0u);
        for (unsigned n=0;n<distance && branch!=end;++n) ++branch;
        if (branch==end || &branch->second!=&op || *op.direct<=branch->first) continue;
        const auto other=code.ops.find(*op.direct);
        if (other==end) continue;
        const auto bridge=std::prev(other),first=std::next(branch);
        if (bridge->first<=first->first || first->second.incoming ||
            std::uint64_t(branch->first)+op.ins.length!=first->first || bridge->second.incoming ||
            bridge->second.folded || !straight(first,bridge)) continue;
        const auto alt=label(other->first);
        if (alt+1>=rows.size() || alt<=i+2 || alt-i>=default_native_limit || rows[alt+1].rva!=other->first ||
            rows[alt-1].kind!=Kind::Statement || rows[alt-1].op!=&bridge->second) continue;

        const auto &jump=bridge->second;
        const bool transfer=jump.ins.mnemonic==ZYDIS_MNEMONIC_JMP && jump.direct && jump.destination;
        if (!transfer && (jump.ins.mnemonic!=ZYDIS_MNEMONIC_RET || jump.ins.operand_count_visible ||
                          jump.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR)) continue;
        // A side entry in the second arm or a shared join still permits a
        // guard around the first arm, with its original exit and target.
        std::size_t close=alt;
        if (transfer && *jump.direct>other->first && jump.destination->incoming==1 &&
            !code.transfers.contains(bridge->first)) {
            const auto join=label(*jump.direct);
            if (join<rows.size() && join>alt+1 && join-i<=default_native_limit &&
                straight(other,code.ops.find(*jump.direct))) close=join;
        }
        if (close!=alt) {
            // The JMP keeps its own address as the else marker. Drop only
            // the duplicate label at the first instruction of the other arm.
            auto &marker=rows[alt-1];
            marker.kind=Kind::Text;
            marker.text="} else {";
            marker.op=nullptr;
            rows[alt].count=0;
            merged=true;
        }
        branch->second.guard=true;
        for (auto j=i+1;j<close;++j) rows[j].indented=close==alt || j!=alt-1;
        rows[close].text="}";
        i=close;
    }
    if (merged) std::erase_if(rows,[](const BodyRow &row){return !row.count;});
}
} // namespace dfa::native
