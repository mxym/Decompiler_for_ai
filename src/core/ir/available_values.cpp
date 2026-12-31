#include "value_access.hpp"
#include "../display/native_display.hpp"
#include "../native_abi_frame.hpp"
#include "../native_elf.hpp"
#include "../native_local.hpp"
#include "../native_known_facts.hpp"
#include "../native_memory_ssa.hpp"
#include <set>

namespace dfa::native::ir {
namespace {
using Index=ValueProjection::Index;
using Operand=ZydisDecodedOperand;
using Step=BraunSSA::Step;

bool single(const BraunSSA &ssa,Index &writer) {
    if (ssa.bounded() || !ssa.size()) return false;
    const auto defs=ssa.sources();
    if (defs.unresolved || defs.from_entry || defs.writers.size()!=1) return false;
    writer=defs.writers.front();
    return true;
}

// Read-only is a property of the verified callee. In particular a plain
// direct CALL or a conventional nonvolatile register is not a proof.
// The cache is private to one image and one ordered body.
struct Available {
    ScalarProjection &pass;
    const Image &image;
    const FunctionCFG &cfg;
    unsigned &work;
    AbiSummaryCache<unsigned,CopyBudget::leaf_cache_bits> leaves{};
    explicit Available(ScalarProjection &s) : pass(s),image(s.image),cfg(s.cfg),work(s.work) {}

    unsigned untouched(Index p,const MicroOp &op) {
        const auto &item=cfg.instructions[p];
        const auto &ins=*op.ins;
        if (item.no_return || item.target==FunctionCFG::absent || !item.target ||
            ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !plain(ins) || ins.operand_width!=64 ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !ins.raw.imm[0].is_relative ||
            !ins.raw.imm[0].value.s ||
            std::int64_t(item.ip)+item.length+ins.raw.imm[0].value.s!=item.target ||
            !image.readonly_section(item.ip,item.length,true) ||
            !image.loader_unchanged(item.ip,item.length) || image.go_code(item.ip)) return 0;
        // A secondary entry or exceptional continuation is outside a
        // leaf's ordinary return proof.
        const auto owner=image.runtime_piece(item.target);
        if (owner && (owner->begin!=item.target || owner->entry!=item.target || owner->handler ||
                      (image.is_elf() && elf_eh_frame(image,item.target,owner->end)))) return 0;
        const AbiTarget key{item.target,image.sysv_abi() ? AbiId::SysV64 : AbiId::Win64};
        constexpr auto limit=DirectLeafCache::max_work;
        if (const auto found=leaves.find(key,limit,work)) return *found;
        AbiBudget budget{limit};
        const auto mask=readonly_leaf_untouched(image,item.target,budget);
        const auto cost=limit-budget.remaining;
        if (cost>work) {work=0;return 0;}
        work-=cost;
        leaves.store(key,limit,cost,mask);
        return mask;
    }

    // A producing mask may sit at the end of a folded update. Resolve
    // the physical position to its unique surviving display owner.
    std::vector<Index> anchors;
    Index anchor(Index p) {
        const auto direct=pass.visible[p];
        if (direct!=ValueProjection::missing) return direct;
        if (anchors.empty()) {
            if (work<pass.input.size()) return ValueProjection::missing;
            work-=static_cast<unsigned>(pass.input.size());
            anchors.assign(cfg.instructions.size(),ValueProjection::missing);
            for (Index j=0;j<pass.input.size();++j) {
                const auto &row=pass.input[j];
                if (!row.op || row.source_rows || row.compact_exit() ||
                    row.kind!=BodyRowKind::Update || row.count<2) continue;
                const auto first=cfg.index_at(row.rva);
                if (first==ValueProjection::missing || row.count>cfg.blocks[cfg.owner[first]].last-first+1) continue;
                const auto last=first+row.count-1;
                auto &at=anchors[last];
                at=at==ValueProjection::missing ? j : static_cast<Index>(pass.input.size());
            }
        }
        return anchors[p]<pass.input.size() ? anchors[p] : ValueProjection::missing;
    }

    bool witness(Index p,Index prior) const {
        return prior!=p && pass.editable(prior) &&
               !pass.code.ops.at(cfg.instructions[prior].ip).no_return;
    }

    // Stop when *either* argument changes. Matching only the destination
    // SSA would accept a one-sided change to the input of the first copy.
    void repeated(Index p,const FunctionOp &op,const MicroOp &cur) {
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_MOV) {
            if (!(word(src) || src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) return;
        } else if (m==ZYDIS_MNEMONIC_LEA) {
            if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.type!=ZYDIS_MEMOP_TYPE_AGEN ||
                src.mem.base==ZYDIS_REGISTER_RIP || src.mem.base==ZYDIS_REGISTER_NONE) return;
        } else return;
        const auto reg=static_cast<unsigned>(gpr_number(dst.reg.value));
        const auto used=cur.gprs().read;
        const auto mask=used|(1u<<reg);
        if ((used&(1u<<reg)) || cur.gpr(reg).replaced!=UINT64_MAX) return;
        Index first;
        const BraunSSA ssa(cfg,pass.entry,p,work,[&](Index q) {
            const auto ir=pass.decode(q);
            if (!ir || micro::opaque(*ir.ins)) return Step::Barrier;
            if (cfg.instructions[q].flow==Flow::Call)
                return (untouched(q,ir)&mask)==mask ? Step::Pass : Step::Barrier;
            return ir.gprs().written&mask ? Step::Write : Step::Pass;
        });
        if (!single(ssa,first) || !witness(p,first)) return;
        const auto &old=*pass.input[pass.visible[first]].op;
        if (old.ins.mnemonic!=m || !plain(old.ins) || old.ins.operand_count_visible!=2 ||
            !word(old.ops[0]) || old.ops[0].size!=dst.size) return;
        const auto &a=old.ops[0],&b=old.ops[1];
        if (src.type!=b.type) return;
        const bool same=a.reg.value==dst.reg.value;
        if (word(src)) {
            // The reverse copy of two 32-bit registers can clear a live
            // upper half that the earlier MOV left intact.
            if (!(same && b.reg.value==src.reg.value) &&
                !(dst.size==64 && a.reg.value==src.reg.value && b.reg.value==dst.reg.value)) return;
        } else if (!same) return;
        else if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if (src.size!=b.size || src.imm.value.u!=b.imm.value.u ||
                src.imm.is_signed!=b.imm.is_signed || src.imm.is_relative || b.imm.is_relative) return;
        } else if (b.mem.type!=src.mem.type || b.mem.base!=src.mem.base || b.mem.index!=src.mem.index ||
                   b.mem.scale!=src.mem.scale || b.mem.disp.value!=src.mem.disp.value) return;
        pass.absorb(pass.visible[p],pass.visible[first]);
    }

    // Anchor one physical RSP epoch at an allocation. Exclude the return
    // address, saves and caller home area. Do not cross a computed stack
    // address or an adjustment, even on just one predecessor.
    bool private_slot(Index p,const MemoryUse &use) {
        if (use.address<0 || !pass.code.bound || pass.code.inferred) return false;
        Index at;
        const BraunSSA allocation(cfg,pass.entry,p,work,[&](Index q) {
            const auto ir=pass.decode(q);
            if (!ir || micro::opaque(*ir.ins) || ir.ins->address_width!=64) return Step::Barrier;
            if (cfg.instructions[q].flow==Flow::Call)
                return untouched(q,ir) ? Step::Pass : Step::Barrier;
            if (ir.gpr(4).written) return Step::Write;
            for (const auto &v:ir.operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)==4) return Step::Barrier;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (v.mem.index==ZYDIS_REGISTER_RSP || (v.mem.base==ZYDIS_REGISTER_RSP &&
                    (!frame_slot(v,64) || (ir.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT))))) return Step::Barrier;
            }
            return Step::Pass;
        });
        if (!single(allocation,at)) return false;
        const auto ir=pass.decode(at);
        const auto &ins=*ir.ins;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_SUB || !plain(ins) || ins.operand_count_visible!=2 ||
            ir.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ir.operands[0].reg.value!=ZYDIS_REGISTER_RSP ||
            ir.operands[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
        // Only the visible operands of SUB participate in frame tracking.
        auto sub=ins;
        sub.operand_count=sub.operand_count_visible;
        AbiFrame frame;
        return frame.step(sub,ir.operands.data(),true) && frame.sp<0 && use.end()<=-std::int64_t(frame.sp);
    }

    // MemorySSA tracks availability here. An exact plain read establishes
    // the same memory value as a store, without becoming a physical write.
    // A disjoint stack access can fault, so only remove a *later* reload.
    MemoryDef observation(Index q,const MemoryUse &use) {
        const auto ir=pass.decode(q);
        if (!ir || micro::opaque(*ir.ins)) return MemoryDef::barrier();
        if (cfg.instructions[q].flow==Flow::Call)
            return untouched(q,ir) ? MemoryDef{} : MemoryDef::barrier();
        if (ir.gpr(4).written) return MemoryDef::barrier();
        const auto &ins=*ir.ins;
        const auto effects=ir.memory();
        if (!effects.reads && !effects.writes) return {};
        if (!plain(ins) || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2)
            return MemoryDef::barrier();
        const auto &mem=ir.operands[effects.writes ? 0 : 1];
        if (!frame_slot(mem,64) || mem.mem.base!=ZYDIS_REGISTER_RSP || !mem.size || mem.size%8)
            return MemoryDef::barrier();
        const MemoryDef bytes{mem.mem.disp.value,mem.size/8};
        if (bytes.alias(use)==AliasClass::NoAlias) return {};
        if (use.address!=bytes.address || mem.size!=use.bits) return MemoryDef::barrier();
        return bytes;
    }

    void reload(Index p,const FunctionOp &op) {
        const auto &dst=op.ops[0],&mem=op.ops[1];
        if (!frame_slot(mem,64) || mem.mem.base!=ZYDIS_REGISTER_RSP || dst.size!=mem.size) return;
        const MemoryUse use{mem.mem.disp.value,mem.size};
        const MemorySSA state(cfg,pass.entry,p,work,use,[&](Index q){return observation(q,use);});
        if (state.bounded()) return;
        const auto defs=state.sources();
        if (defs.from_entry || defs.unresolved || defs.writers.size()!=1) return;
        const auto first=defs.writers.front();
        if (!witness(p,first) || !private_slot(p,use)) return;
        const auto &source=*pass.input[pass.visible[first]].op;
        const bool read=word(source.ops[0]);
        const auto &reg=source.ops[read ? 0 : 1];
        if (!word(reg) || reg.size!=dst.size) return;
        const auto id=static_cast<unsigned>(gpr_number(reg.reg.value));
        Index value;
        const BraunSSA held(cfg,pass.entry,p,work,[&](Index q) {
            if (q==first) return Step::Write;
            const auto ir=pass.decode(q);
            if (!ir || micro::opaque(*ir.ins)) return Step::Barrier;
            if (cfg.instructions[q].flow==Flow::Call)
                return (untouched(q,ir)&(1u<<id)) ? Step::Pass : Step::Barrier;
            return ir.gpr(id).written ? Step::Barrier : Step::Pass;
        });
        if (!single(held,value) || value!=first) return;
        const auto i=pass.visible[p],j=pass.visible[first];
        const bool same=reg.reg.value==dst.reg.value;
        if (same && (read || dst.size==64)) {
            pass.absorb(i,j);
            return;
        }
        const auto name=std::string(ZydisRegisterGetString(same ? enclosing64(dst.reg.value) : dst.reg.value));
        const auto src=std::string(ZydisRegisterGetString(reg.reg.value));
        pass.replacements.emplace(i,name+"="+(same ? "u32("+src+")" : src)+";");
        pass.locked[i]=pass.locked[j]=true;
        pass.body.ordered_inputs[pass.input[i].rva].push_back(pass.input[j].rva);
    }


    // A private store is dead only when every normal successor replaces
    // exactly these bytes. Require a preceding successful store as well:
    // the first potentially faulting access is not itself expendable.
    void dead_store(Index p,const Operand &mem) {
        if (!frame_slot(mem,64) || mem.mem.base!=ZYDIS_REGISTER_RSP ||
            (mem.size!=32 && mem.size!=64)) return;
        const MemoryUse use{mem.mem.disp.value,mem.size};
        const auto same=[&](Index q) {
            if (!pass.editable(q)) return false;
            const auto &r=pass.input[pass.visible[q]];
            const auto &op=*r.op;
            const auto &m=op.ops[0];
            return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && plain(op.ins) && frame_slot(m,64) &&
                (word(op.ops[1]) || op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) &&
                m.mem.base==mem.mem.base && m.mem.disp.value==mem.mem.disp.value &&
                m.size==mem.size && m.actions==ZYDIS_OPERAND_ACTION_WRITE;
        };
        if (!same(p)) return;
        using Result=ValueProjection::Result;
        std::set<Index> kills;
        if (!pass.after(p,[&](Index q){
            if (q==p) return Result::Reject;
            const auto ir=pass.decode(q);
            if (!ir) return Result::Reject;
            if (same(q)) {
                kills.insert(q);
                return Result::Done;
            }
            if (ir.gpr(4).read || ir.gpr(4).written || !transparent(cfg.instructions[q],ir)) return Result::Reject;
            return Result::Continue;
        }) || kills.empty()) return;
        const auto source=[&](Index before) {
            const MemorySSA memory(cfg,pass.entry,before,work,use,[&](Index q){return observation(q,use);});
            if (!memory.bounded()) {
                const auto defs=memory.sources();
                if (!defs.unresolved && !defs.from_entry && defs.writers.size()==1) return defs.writers.front();
            }
            return FunctionCFG::absent;
        };
        const auto prior=source(p);
        if (prior==FunctionCFG::absent || prior==p || !same(prior) || !private_slot(p,use)) return;
        for (const auto q:kills) if (source(q)!=p || prior==q) return;
        for (const auto q:kills) pass.absorb(pass.visible[p],pass.visible[q]);
    }


    // A second mask can be redundant even on a different path and even
    // with a different immediate. Demand just the physical bits it could
    // change, including the implicit high-half clear on a 32-bit write.
    void identity(Index p,const FunctionOp &op,const MicroOp &cur) {
        using Facts=fixed_width::KnownFacts;
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto m=op.ins.mnemonic;
        const auto id=static_cast<unsigned>(gpr_number(dst.reg.value));
        if (cur.flags().read || visible_flags(op,cur) || cur.gpr(id).replaced!=UINT64_MAX) return;
        const auto width=fixed_width::low(dst.size);
        std::uint64_t changed=~width,expected=0;
        if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !src.imm.is_relative) {
            const auto bits=src.imm.value.u&width;
            if (m==ZYDIS_MNEMONIC_AND) changed=~bits;
            else if (m==ZYDIS_MNEMONIC_OR) changed|=(expected=bits);
            else return;
        } else if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX) &&
                   src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)==int(id) &&
                   cur.gpr(id).read==fixed_width::low(src.size)) changed=~fixed_width::low(src.size);
        else return;

        const BraunSSA ssa(cfg,pass.entry,p,work,image,{SSARegister::Bank::Gpr,id,UINT64_MAX},{},&pass.code);
        if (ssa.bounded() || !ssa.size()) return;
        const auto defs=ssa.sources();
        if (defs.unresolved || defs.from_entry || defs.writers.empty()) return;
        for (const auto q:defs.writers) {
            const auto j=anchor(q);
            if (q==p || j==ValueProjection::missing || pass.erased[j]) return;
            const auto ir=pass.decode(q);
            if (!ir || ir.gpr(id).replaced!=UINT64_MAX) return;
            const auto written=ir.gpr(id);
            auto facts=Facts::bits(written.zero,0);
            const auto op2=ir.ins->mnemonic;
            if (ir.ins->operand_count_visible==2 && word(ir.operands[0]) &&
                ir.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !ir.operands[1].imm.is_relative &&
                gpr_number(ir.operands[0].reg.value)==int(id) && plain(*ir.ins)) {
                const auto value=Facts::exact(ir.operands[1].imm.value.u);
                const unsigned bits=ir.operands[0].size;
                if (op2==ZYDIS_MNEMONIC_MOV) facts=value.slice(bits);
                if (op2==ZYDIS_MNEMONIC_AND || op2==ZYDIS_MNEMONIC_OR)
                    facts=Facts::arithmetic(op2,bits,Facts::top(),value).slice(bits);
            }
            if (facts.is_bottom() || (facts.known&changed)!=changed || (facts.value&changed)!=expected)
                return;
        }
        for (const auto q:defs.writers) pass.absorb(pass.visible[p],anchor(q));
    }

    void inspect() {
        for (Index p=0;p<cfg.instructions.size() && work;++p) {
            if (!pass.editable(p) || !pass.may_erase(pass.visible[p])) continue;
            const auto &row=pass.input[pass.visible[p]];
            const auto &op=*row.op;
            if (op.ins.operand_count_visible!=2 || !plain(op.ins) ||
                (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
                 op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && op.ins.mnemonic!=ZYDIS_MNEMONIC_AND &&
                 op.ins.mnemonic!=ZYDIS_MNEMONIC_OR) ||
                !display::operand_preview(image,row.rva,op).empty()) continue;
            const auto ir=pass.decode(p);
            if (!ir) continue;
            if (word(op.ops[0])) {
                if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY)
                    reload(p,op);
                else {
                    identity(p,op,ir);
                    if (!pass.erased[pass.visible[p]]) repeated(p,op,ir);
                }
            } else if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) dead_store(p,op.ops[0]);
        }
    }
};
}

void ScalarProjection::reuse() {
    Available(*this).inspect();
}
} // namespace dfa::native::ir
