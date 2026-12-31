#include "local_expressions.hpp"
#include "native_leaf_slots.hpp"
#include "../display/native_display.hpp"
#include "native_memory_ssa.hpp"
#include <algorithm>
#include <set>

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;
using Index=unsigned;
constexpr auto missing=FunctionCFG::absent;

bool scalar(const ZydisDecodedOperand &arg) {
    if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || (arg.size!=32 && arg.size!=64)) return false;
    const auto id=gpr_number(arg.reg.value);
    return id>=0 && id<16 && id!=4;
}

const char *operation(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADD:return "+";
    case ZYDIS_MNEMONIC_SUB:return "-";
    case ZYDIS_MNEMONIC_OR:return "|";
    case ZYDIS_MNEMONIC_XOR:return "^";
    case ZYDIS_MNEMONIC_AND:return "&";
    case ZYDIS_MNEMONIC_MOV:return "";
    default:return nullptr;
    }
}

// Unknown effects, traps, memory, calls and returns stop the proof.
bool safe(const FlowInstruction &item,const MicroOp &op) {
    if (!op || micro::opaque(*op.ins) || op.ins->encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_BND|
                            ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE))) return false;
    if (item.flow==Flow::Conditional || item.flow==Flow::Jump) return item.target!=missing;
    if (item.flow!=Flow::Next) return false;
    const auto m=op.ins->mnemonic;
    if (m==ZYDIS_MNEMONIC_NOP) return true;
    if (m==ZYDIS_MNEMONIC_LEA) return op.ins->address_width==64;
    if (!operation(m) && m!=ZYDIS_MNEMONIC_TEST && m!=ZYDIS_MNEMONIC_CMP) return false;
    for (const auto &v:op.operands) {
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)<0 &&
            v.reg.value!=ZYDIS_REGISTER_RFLAGS && v.reg.value!=ZYDIS_REGISTER_EFLAGS) return false;
    }
    return true;
}

bool available(const BodyRow &row) {
    return row.kind==Kind::Statement && row.op && row.count==1 && !row.compact_exit() &&
           !row.saved_input && !row.preview_input && !row.late_preview && !row.source_rows &&
           !row.projected_calls && row.region==RegionForm::None && !row.op->names &&
           !row.op->object_inputs[0] && !row.op->object_inputs[1] && !row.op->non_branch_entry &&
           !row.op->indirect_entry && !row.op->folded && !row.op->guard && !row.op->inline_guard &&
           !row.op->loop_latch && row.op->ins.operand_count_visible==2;
}

struct Projection {
    const Image &image;
    const FunctionCode &code;
    const FunctionCFG &cfg;
    FunctionBody &body;
    std::span<const BodyRow> input;
    unsigned work;
    std::vector<Index> visible;
    std::vector<bool> erased,locked;
    std::map<Index,std::string> replacements;
    std::uint32_t entry;

    Projection(const Image &im,const FunctionCode &fn,const FunctionCFG &graph,FunctionBody &plan)
        : image(im),code(fn),cfg(graph),body(plan),
          input(plan.ordered_rows.empty()?plan.rows:plan.ordered_rows),
          work(static_cast<unsigned>(std::min<std::size_t>(CopyBudget::max_steps,
                                      cfg.instructions.size()*CopyBudget::per_instruction))),
          visible(cfg.instructions.size(),missing),erased(input.size()),locked(input.size()),
          entry(cfg.instructions.front().ip) {
        for (Index i=0;i<input.size();++i) {
            const auto &r=input[i];
            if (!available(r) || fn.transfers.contains(r.rva)) continue;
            const auto p=cfg.index_at(r.rva);
            if (p!=missing && &fn.ops.at(r.rva)==r.op) visible[p]=i;
        }
    }
    MicroOp decode(Index p) const {
        const auto ip=cfg.instructions[p].ip;
        return micro_op(image,code,ip,code.ops.at(ip));
    }
    bool may_erase(Index i) const {
        const auto &op=*input[i].op;
        return !locked[i] && !op.incoming && !op.guard_end && !op.loop_head &&
               !code.intersects_dispatch(input[i].rva,std::uint64_t(input[i].rva)+op.ins.length);
    }
    void absorb(Index removed,Index kept,std::string text={}) {
        erased[removed]=locked[removed]=locked[kept]=true;
        body.ordered_inputs[input[kept].rva].push_back(input[removed].rva);
        if (!text.empty()) replacements.emplace(kept,std::move(text));
    }

    // Charge every visit including repeated joins. Require every successor
    // to terminate the proof. Cycles fail at the same finite horizon.
    enum class Result { Continue, Done, Reject };
    template<class Step> bool after(Index pos,Step step) {
        unsigned remaining=CopyBudget::path_steps;
        return walk(pos,remaining,step);
    }
    template<class Step> bool walk(Index pos,unsigned &remaining,Step &step) {
        const auto &block=cfg.blocks[cfg.owner[pos]];
        for (auto i=pos+1;i<=block.last;++i) {
            if (!remaining || !work) return false;
            --work; --remaining;
            const auto r=step(i);
            if (r!=Result::Continue) return r==Result::Done;
        }
        if (block.exit!=FunctionCFG::Exit::None || cfg.instructions[block.last].flow==Flow::IndirectJump)
            return false;
        bool ok=true,any=false;
        cfg.successors(cfg.owner[pos],[&](unsigned next) {
            if (!ok || !remaining || !work) {ok=false;return;}
            any=true;
            --remaining; --work;
            const auto p=cfg.blocks[next].first;
            const auto r=step(p);
            ok=r==Result::Done || (r==Result::Continue && walk(p,remaining,step));
        });
        return ok && any;
    }

    void copies() {
        for (Index p=0;p<visible.size() && work;++p) {
            const auto i=visible[p];
            if (i==missing || !may_erase(i)) continue;
            const auto &seed=*input[i].op;
            if (seed.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !scalar(seed.ops[0]) ||
                !scalar(seed.ops[1]) || seed.ops[0].reg.value==seed.ops[1].reg.value ||
                !safe(cfg.instructions[p],decode(p))) continue;
            const auto temp=seed.ops[0].reg.value,src=seed.ops[1].reg.value;
            const auto id=static_cast<unsigned>(gpr_number(temp)),source=static_cast<unsigned>(gpr_number(src));
            Index use=missing;
            bool across=false;
            if (!after(p,[&](Index q) {
                const auto op=decode(q);
                if (!safe(cfg.instructions[q],op)) return Result::Reject;
                across|=cfg.owner[p]!=cfg.owner[q];
                const auto acc=op.gpr(id);
                if (acc.read) {
                    if (use!=missing && use!=q) return Result::Reject;
                    use=q;
                    return Result::Done;
                }
                if (acc.written) return acc.replaced==UINT64_MAX ? Result::Done : Result::Reject;
                return op.gpr(source).written ? Result::Reject : Result::Continue;
            }) || use==missing || visible[use]==missing || locked[visible[use]]) continue;
            const auto j=visible[use];
            const auto &op=*input[j].op;
            const auto &d=op.ops[0],&s=op.ops[1];
            const auto sign=operation(op.ins.mnemonic);
            if (!sign || !scalar(d) || !scalar(s) || s.reg.value!=temp || d.reg.value==src ||
                d.reg.value==temp || d.size!=s.size || (op.live_flags_after&decode(use).flags().written) ||
                code.intersects_dispatch(input[j].rva,std::uint64_t(input[j].rva)+op.ins.length)) continue;
            // A phi may join equal copies. Check every writer, including
            // every path out of it, before changing the use or a single arm.
            const BraunSSA ssa(cfg,entry,use,work,image,{SSARegister::Bank::Gpr,id,UINT64_MAX},{},&code);
            if (ssa.bounded() || !ssa.size()) continue;
            const auto defs=ssa.sources();
            if (defs.from_entry || defs.unresolved || std::ranges::find(defs.writers,p)==defs.writers.end())
                continue;
            const auto same=[&](Index w) {
                if (w==p) return true;
                const auto r=visible[w];
                if (r==missing || !may_erase(r)) return false;
                const auto &copy=*input[r].op;
                if (copy.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !scalar(copy.ops[0]) || !scalar(copy.ops[1]) ||
                    copy.ops[0].reg.value!=temp || copy.ops[1].reg.value!=src ||
                    !safe(cfg.instructions[w],decode(w))) return false;
                return after(w,[&](Index n) {
                    if (n==use) return Result::Done;
                    const auto inst=decode(n);
                    if (!safe(cfg.instructions[n],inst)) return Result::Reject;
                    const auto acc=inst.gpr(id);
                    if (acc.read || inst.gpr(source).written) return Result::Reject;
                    if (acc.written) return acc.replaced==UINT64_MAX ? Result::Done : Result::Reject;
                    return Result::Continue;
                });
            };
            if (!std::ranges::all_of(defs.writers,same)) continue;
            if (!after(use,[&](Index q) {
                const auto inst=decode(q);
                if (!safe(cfg.instructions[q],inst)) return Result::Reject;
                across|=cfg.owner[use]!=cfg.owner[q];
                const auto acc=inst.gpr(id);
                if (acc.read) return Result::Reject;
                if (!acc.written) return Result::Continue;
                return acc.replaced==UINT64_MAX ? Result::Done : Result::Reject;
            })) continue;
            if (!across && use==p+1 && defs.writers.size()==1) continue; // owned by the adjacent pass
            for (auto w:defs.writers) if (w!=p) absorb(visible[w],j);
            absorb(i,j,std::string(ZydisRegisterGetString(d.reg.value))+sign+"="+ZydisRegisterGetString(src)+";");
        }
    }

    unsigned next_name=0;

    // The snapshot is useful only if it has multiple consumers. Every
    // path must kill the whole temporary, and every consumer must see
    // exactly this definition. Never infer equality from register names.
    void shared_values() {
        for (Index p=0;p<visible.size() && work;++p) {
            const auto i=visible[p];
            if (i==missing || !may_erase(i)) continue;
            const auto &seed=*input[i].op;
            if (seed.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !scalar(seed.ops[0]) ||
                !scalar(seed.ops[1]) || seed.ops[0].reg.value==seed.ops[1].reg.value ||
                !safe(cfg.instructions[p],decode(p))) continue;
            const auto tmp=seed.ops[0].reg.value,src=seed.ops[1].reg.value;
            const auto id=static_cast<unsigned>(gpr_number(tmp));
            std::set<Index> uses;
            bool stable=true;
            if (!after(p,[&](Index q) {
                const auto inst=decode(q);
                if (!safe(cfg.instructions[q],inst)) return Result::Reject;
                const auto acc=inst.gpr(id);
                if (acc.read) {
                    const auto j=visible[q];
                    if (j==missing || locked[j] || input[j].result_bits) return Result::Reject;
                    const auto &op=*input[j].op;
                    if (!operation(op.ins.mnemonic) || !scalar(op.ops[0]) || !scalar(op.ops[1]) ||
                        op.ops[1].reg.value!=tmp || acc.written || op.ops[0].reg.value==src ||
                        (op.live_flags_after&inst.flags().written)) return Result::Reject;
                    uses.insert(q);
                }
                if (acc.written) return acc.replaced==UINT64_MAX ? Result::Done : Result::Reject;
                if (inst.gpr(gpr_number(src)).written) stable=false;
                return Result::Continue;
            }) || uses.size()<2 || !std::ranges::all_of(uses,[&](Index q) {
                if (!work) return false;
                const BraunSSA ssa(cfg,entry,q,work,image,{SSARegister::Bank::Gpr,id,UINT64_MAX},{},&code);
                if (ssa.bounded() || !ssa.size()) return false;
                const auto defs=ssa.sources();
                return !defs.unresolved && !defs.from_entry && defs.writers.size()==1 && defs.writers[0]==p;
            })) continue;
            const auto name=stable ? std::string(ZydisRegisterGetString(src)) : "v"+std::to_string(next_name++);
            if (!stable) {
                locked[i]=true;
                replacements.emplace(i,name+"="+ZydisRegisterGetString(tmp)+"="+ZydisRegisterGetString(src)+";");
            }
            for (auto q:uses) {
                const auto j=visible[q];
                const auto &op=*input[j].op;
                const auto text=std::string(ZydisRegisterGetString(op.ops[0].reg.value))+
                                operation(op.ins.mnemonic)+"="+name+";";
                if (stable) absorb(i,j,text);
                else {
                    replacements.emplace(j,text);
                    body.ordered_inputs[input[j].rva].push_back(input[i].rva);
                    locked[j]=true;
                }
            }
        }
    }

    struct Slot {
        MemoryDef write;
        MemoryUse read{};
        bool exact=false;
    };

    // Only the balanced leaf-frame scanner below may supply slots.
    // Keep the physical store. A short name denotes its value, never a
    // guessed type for the address. Partial aliases and phis veto naming.
    void snapshots(std::span<const Slot> slots,Index first,Index last) {
        for (Index p=first;p<last && work;++p) {
            const auto i=visible[p];
            const auto &store=slots[p].write;
            if (i==missing || locked[i] || (store.bytes!=4 && store.bytes!=8)) continue;
            const auto &mem=input[i].op->ops[0],&src=input[i].op->ops[1];
            if (mem.mem.base!=ZYDIS_REGISTER_RSP || mem.mem.index!=ZYDIS_REGISTER_NONE ||
                !scalar(src) || src.size!=store.bytes*8) continue;
            std::vector<Index> uses;
            bool safe_reads=true;
            for (Index q=first;q<last;++q) {
                if (!work) return;
                --work;
                if (q==p || !slots[q].exact) continue;
                const auto &r=slots[q].read;
                const auto &w=slots[q].write;
                if (!r.bits) {
                    const MemoryUse overlap{w.address,static_cast<unsigned>(w.bytes*8)};
                    if (store.alias(overlap)!=AliasClass::NoAlias) { safe_reads=false; break; }
                    continue;
                }
                if (store.alias(r)==AliasClass::NoAlias) continue;
                if (store.address!=r.address || store.bytes*8!=r.bits || visible[q]==missing ||
                    locked[visible[q]] || !scalar(input[visible[q]].op->ops[0]) || !work) {
                    safe_reads=false; break;
                }
                const MemorySSA ssa(cfg,entry,q,work,r,[&](unsigned n){return slots[n].write;});
                if (ssa.bounded()) { safe_reads=false; break; }
                const auto defs=ssa.sources();
                if (defs.unresolved || defs.from_entry || defs.writers.size()!=1 || defs.writers[0]!=p) {
                    safe_reads=false; break;
                }
                uses.push_back(q);
            }
            if (!safe_reads || uses.size()<2) continue;
            const auto name="v"+std::to_string(next_name++);
            locked[i]=true;
            replacements.emplace(i,name+"=[rsp"+display::hex_offset(mem.mem.disp.value)+"]="+
                                   ZydisRegisterGetString(src.reg.value)+";");
            for (auto q:uses) {
                const auto j=visible[q];
                locked[j]=true;
                replacements.emplace(j,std::string(ZydisRegisterGetString(input[j].op->ops[0].reg.value))+
                                       "="+name+";");
                body.ordered_inputs[input[j].rva].push_back(input[i].rva);
            }
        }
    }

    // Admit only balanced leaf frames. Every access to a local must be
    // a plain fixed MOV. In particular, computing a stack address, saving
    // a base, calling a helper, or using a computed alias ends the proof.
    void slots() {
        if (!code.bound || !code.switches.empty() || code.back_edge || code.ops.size()<4) return;
        const auto frame=ScalarFrame::find(code,image,entry,true);
        if (!frame || frame->bottom>=frame->top || frame->sp!=frame->bottom) return;
        const auto first=cfg.index_at(frame->body->first),last=cfg.index_at(frame->restore->first);
        if (first==missing || last==missing || first>=last || !cfg.predecessors(0).empty()) return;
        if (first && cfg.owner[first-1]!=0) return;
        std::vector<Slot> slots(visible.size());
        for (Index p=first;p<last;++p) {
            if (!work) return;
            --work;
            const auto &item=cfg.instructions[p];
            const auto &b=cfg.blocks[cfg.owner[p]];
            if (b.exit!=FunctionCFG::Exit::None && b.last<last) return;
            const auto inst=decode(p);
            if (!inst || item.flow==Flow::Call || item.flow==Flow::IndirectJump ||
                item.flow==Flow::Stop || inst.gpr(4).written || (frame->bp && inst.gpr(5).written)) return;
            for (const auto &v:inst.operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto id=gpr_number(v.reg.value);
                    if (id==4 || (frame->bp && id==5)) return;
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                if (inst.ins->mnemonic!=ZYDIS_MNEMONIC_MOV || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    inst.ins->operand_count_visible!=2 || inst.ins->encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                    (inst.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_BND|
                                          ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE))) return;
                const auto at=frame->offset(v);
                if (!at || *at<frame->bottom || *at+v.size/8>frame->top) return;
                auto &slot=slots[p];
                if (v.actions==ZYDIS_OPERAND_ACTION_WRITE) slot.write={*at,v.size/8};
                else if (v.actions==ZYDIS_OPERAND_ACTION_READ) slot.read={*at,v.size};
                else return;
                slot.exact=true;
            }
            if (!slots[p].exact && !safe(item,inst)) return;
        }
        for (Index p=first;p<last && work;++p) {
            const auto i=visible[p];
            const auto &store=slots[p].write;
            if (!store.bytes || i==missing || !may_erase(i) || store.bytes<4) continue;
            const MemoryUse target{store.address,static_cast<unsigned>(store.bytes*8)};
            const auto &source=input[i].op->ops[1];
            const bool reg=scalar(source);
            Index reload=missing;
            std::set<Index> overwrites;
            // Stop at the next covering write or a single exact reload.
            // A partial write, unequal join or a second consumer is not a
            // proof of dead storage. Keep every original access in doubt.
            if (!after(p,[&](Index q) {
                if (q<first || q>=last) return Result::Reject;
                const auto &slot=slots[q];
                if (slot.read.bits && store.alias(slot.read)!=AliasClass::NoAlias) {
                    if (!reg || slot.read.address!=target.address || slot.read.bits!=target.bits ||
                        (reload!=missing && reload!=q)) return Result::Reject;
                    reload=q;
                    return Result::Done;
                }
                const auto relation=slot.write.alias(target);
                if (relation==AliasClass::MustAlias) {
                    if (slot.write.address!=store.address || slot.write.bytes!=store.bytes) return Result::Reject;
                    overwrites.insert(q);
                    return Result::Done;
                }
                // Even a disjoint access can fault before the second
                // store. Do not discard an earlier observable write.
                if (slot.exact || relation!=AliasClass::NoAlias ||
                    (reg && decode(q).gpr(gpr_number(source.reg.value)).written))
                    return Result::Reject;
                return Result::Continue;
            })) continue;
            const auto describe=[&](unsigned n){return slots[n].write;};
            if (!overwrites.empty()) {
                // Every arm kills exactly the stored bytes without a
                // read. Associate the original PC with each visible kill.
                if (reload!=missing || !std::ranges::all_of(overwrites,[&](Index q) {
                    if (visible[q]==missing || locked[visible[q]] || !work) return false;
                    const MemorySSA ssa(cfg,entry,q,work,target,describe);
                    if (ssa.bounded()) return false;
                    const auto defs=ssa.sources();
                    return !defs.unresolved && !defs.from_entry && defs.writers.size()==1 && defs.writers[0]==p;
                })) continue;
                for (auto q:overwrites) absorb(i,visible[q]);
                continue;
            }
            if (reload==missing || visible[reload]==missing || locked[visible[reload]]) continue;
            const MemorySSA ssa(cfg,entry,reload,work,target,describe);
            if (ssa.bounded()) continue;
            const auto defs=ssa.sources();
            if (defs.unresolved || defs.from_entry || std::ranges::find(defs.writers,p)==defs.writers.end()) continue;
            const auto j=visible[reload];
            const auto &dst=input[j].op->ops[0];
            if (!scalar(dst) || dst.size!=source.size) continue;
            // All incoming stores, including those off the seed path,
            // must carry exactly this slice of a still-live register.
            if (!std::ranges::all_of(defs.writers,[&](Index w) {
                if (w==p) return true;
                const auto r=visible[w];
                if (r==missing || locked[r] || slots[w].write.address!=store.address ||
                    slots[w].write.bytes!=store.bytes) return false;
                const auto &v=input[r].op->ops[1];
                return scalar(v) && v.reg.value==source.reg.value && after(w,[&](Index n) {
                    if (n==reload) return Result::Done;
                    if (n<first || n>=last || slots[n].exact ||
                        decode(n).gpr(gpr_number(source.reg.value)).written) return Result::Reject;
                    return Result::Continue;
                });
            })) continue;
            const bool self=dst.reg.value==source.reg.value;
            if (self && dst.size==64) {
                if (may_erase(j) && defs.writers.size()==1) absorb(j,i);
                continue;
            }
            const auto src_name=std::string(ZydisRegisterGetString(source.reg.value));
            const auto dst_name=std::string(ZydisRegisterGetString(self ? enclosing64(dst.reg.value) : dst.reg.value));
            replacements.emplace(j,dst_name+"="+(self ? "u32("+src_name+")" : src_name)+";");
            locked[j]=true;
            for (auto w:defs.writers) {
                locked[visible[w]]=true;
                body.ordered_inputs[input[j].rva].push_back(input[visible[w]].rva);
            }
        }
        snapshots(slots,first,last);
    }

    void finish() {
        if (body.ordered_inputs.empty()) return;
        std::vector<BodyRow> rows;
        rows.reserve(input.size());
        for (Index i=0;i<input.size();++i) {
            if (erased[i]) continue;
            auto &row=rows.emplace_back(input[i]);
            if (auto it=replacements.find(i);it!=replacements.end()) {
                row.kind=Kind::Expression;
                row.compact_count=1;
                row.text=std::move(it->second);
            }
        }
        body.ordered_rows=std::move(rows);
    }
};
}

void path_expressions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.ops.empty() || code.apx || code.cfg_eh || code.resume_rva || body.split_entry ||
        !code.local_dispatch_closed() || !code.jumps.empty()) return;
    const auto &cfg=function_cfg(image,code);
    if (cfg.exceptions || cfg.instructions.empty() || cfg.has_extra_entry(cfg.instructions.front().ip)) return;
    Projection pass(image,code,cfg,body);
    pass.slots();
    pass.copies();
    pass.shared_values();
    pass.finish();
}
} // namespace dfa::native::ir
