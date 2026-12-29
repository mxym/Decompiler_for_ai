#pragma once
#include "native_abi_summary.hpp"
#include "native_abi_frame.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include "native_local.hpp"
#include "native_xmm.hpp"
#include <bit>
#include <map>
#include <optional>

namespace dfa::native {
// Origins of a result are distinct from the inputs of the function.
// A compare or a write through an argument consumes the pointer, but
// only a derivation of its value can carry it back in a register.
class AbiFrameReturns {
    using U32=std::uint32_t;
    using Mask=std::uint64_t;
    static constexpr Mask memory=Mask{1}<<62,unknown=Mask{1}<<63;
    static constexpr auto &abi=win64_abi;
    static constexpr Mask arguments=abi.arguments();
    static constexpr Mask clobbers=abi.volatile_gpr|(Mask{abi.volatile_xmm}<<16);
    static constexpr Mask saved=abi.preserved_gpr()|(Mask{abi.preserved_xmm()}<<16);
    static constexpr std::array<unsigned,9> outputs{0,abi.win[0],abi.win[1],abi.win[2],abi.win[3],16,17,18,19};

    struct Effect {
        std::array<Mask,outputs.size()> from{};
        bool returns=false;
        bool operator==(const Effect &) const=default;
        void merge(const Effect &other) {
            returns|=other.returns;
            for (unsigned i=0;i<from.size();++i) from[i]|=other.from[i];
        }
    };
    struct Step {
        Mask inputs=0,written=0,replaced=0;
        Mask stored=0;
        Mask before(Mask demand) const {
            return (demand&~replaced)|((demand&written) ? inputs : 0)|
                   ((demand&memory) ? stored : 0);
        }
    };
    struct Block : AbiEquation<Block> {
        std::vector<Step> steps;
        bool returns=false;
        Effect result;
        static bool update(Block &b) {
            Effect next;
            if (b.returns) {
                next.returns=true;
                for (unsigned i=0;i<outputs.size();++i) next.from[i]=Mask{1}<<outputs[i];
            }
            for (auto *s:b.dependencies) next.merge(s->result);
            for (auto it=b.steps.rbegin();it!=b.steps.rend();++it)
                for (auto &mask:next.from) mask=it->before(mask);
            if (b.result==next) return false;
            b.result=next;
            return true;
        }
    };

    // A whole-register definition kills the old address on every
    // successor. Partial and conditional writes retain that origin.
    static bool step(const MicroOp &op,const AbiFrame &frame,Step &out) {
        const auto &ins=*op.ins;
        if (micro::opaque(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
            restores_vector_state(ins.mnemonic)) return false;
        const auto regs=op.gprs();
        out.inputs=regs.read;
        out.written=regs.written;
        for (auto mask=regs.written;mask;mask&=mask-1) {
            const unsigned id=std::countr_zero(mask);
            if (op.gpr(id).replaced==UINT64_MAX) out.replaced|=1u<<id;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL)
            out.written=out.replaced=Mask{65535}<<16;
        for (const auto &v:op.operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto id=xmm_id(v.reg.value);
            if (id<0) continue;
            const auto access=op.low_vector(id);
            const Mask bit=Mask{1}<<(16+id);
            if (access.read) out.inputs|=bit;
            if (access.written) out.written|=bit;
            if (access.replaced==15) out.replaced|=bit;
        }
        const auto access=op.memory();
        if (access.reads) out.inputs|=memory;
        for (const auto &v:op.operands) {
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.visibility==ZYDIS_OPERAND_VISIBILITY_EXPLICIT &&
                !(regs.written&(1u<<4)) && v.mem.base==ZYDIS_REGISTER_RSP &&
                v.mem.index==ZYDIS_REGISTER_NONE && ins.address_width==64 &&
                v.mem.disp.value>=0 && v.mem.disp.value+std::int64_t(v.size/8)<=-std::int64_t(frame.sp)) {
                // A private local is not an address in the caller.
                // Any value stored there is still a dependency.
                out.inputs&=~(Mask{1}<<4);
            }
            if (!access.writes || v.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                !(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
            const int id=gpr_number(v.reg.value);
            if (id>=0 && (id!=4 || v.visibility==ZYDIS_OPERAND_VISIBILITY_EXPLICIT))
                out.stored|=Mask{1}<<id;
            if (const int lane=xmm_id(v.reg.value);lane>=0) out.stored|=Mask{1}<<(16+lane);
        }
        return true;
    }

    static U32 extent(const Image &image,U32 entry) {
        const auto piece=image.runtime_piece(entry);
        if (!piece || !piece->win64_unwind || piece->begin!=entry || piece->entry!=entry ||
            piece->end!=piece->entry_end || piece->end<=entry || piece->handler_flags ||
            piece->handler || piece->handler_data || abi_at(image,entry).id!=abi.id) return 0;
        return piece->end-entry;
    }

    // With no frame argument, a stale accumulator is the only
    // outstanding input. A full replacement before *any* use
    // discharges it without asking a large function for its result.
    MicroIR prefix;
    bool overwritten(const Image &image,U32 entry,Mask sources,unsigned &work) {
        const auto size=extent(image,entry);
        AbiFrame frame;
        for (U32 at=entry;work && at<entry+size && at-entry<96;) {
            --work;
            const auto op=prefix.read(image,at);
            if (!op || !op.ins->length || op.ins->length>entry+size-at ||
                op.ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
            at+=op.ins->length;
            Step effect;
            if (!step(op,frame,effect) || !frame.step(*op.ins,op.operands.data(),true) ||
                (effect.inputs&1) || (effect.stored&1)) return false;
            if (effect.written&1)
                return (effect.replaced&1) && !(effect.inputs&sources) && !op.gpr(4).read &&
                    image.readonly_section(entry,at-entry,true) && image.contiguous_code(entry,at-entry) &&
                    image.loader_unchanged(entry,at-entry);
            const auto from=effect.inputs&sources;
            if (op.ins->mnemonic!=ZYDIS_MNEMONIC_PUSH && (effect.stored&sources)) sources|=memory;
            sources&=~effect.replaced;
            if (from) sources|=effect.written;
        }
        return false;
    }

    struct Graph {
        const Image &image;
        AbiBudget &work;
        DirectLeafCache &leaves;
        std::map<U32,std::vector<Block>> bodies;
        struct Transfer {Block *block; U32 entry;};
        std::vector<Transfer> edges;

        // Accept the Win64 nonvolatile convention only at an ordinary
        // entry with a verified frame. Otherwise require explicit
        // preservation by the shared leaf proof. A broken leaf can
        // write a saved register even if it has an unwind record.
        Mask preserved(U32 site,const MicroOp &op,U32 target,U32 size) {
            if (!work.spend() || size>4096 || !image.readonly_section(target,size,true) ||
                !image.contiguous_code(target,size) || !image.loader_unchanged(target,size)) return 0;
            const auto frame=win64_frame_prefix(image,target,target+size);
            if (frame.begin==target && frame.end==target+size && frame.body>target &&
                frame.body<frame.end && frame.bytes && !frame.probe_call &&
                work.spend(frame.body-target)) return saved;
            return saved&leaves.lookup(image,site,*op.ins,work.remaining);
        }

        Block *body(U32 entry) {
            if (!work.spend()) return nullptr;
            if (auto it=bodies.find(entry);it!=bodies.end()) return it->second.data();
            const auto size=extent(image,entry);
            if (!size || size>work.remaining || !image.readonly_section(entry,size,true) ||
                !image.contiguous_code(entry,size) || !image.loader_unchanged(entry,size)) return nullptr;
            const FlowRange range{entry,entry+size};
            const auto listing=peer_listing(image,range,nullptr);
            if (!work.spend(static_cast<unsigned>(listing.ops.size())) ||
                listing.ops.empty() || listing.ops.front().ip!=entry || listing.overlapping ||
                !listing.partial.empty() || !listing.switches.empty() || !listing.jumps.empty()) return nullptr;
            const FunctionCFG cfg(listing,{},range);
            if (cfg.has_extra_entry(entry)) return nullptr;
            auto &blocks=bodies.try_emplace(entry,cfg.blocks.size()).first->second;
            std::vector<std::optional<AbiFrame>> starts(blocks.size());
            std::vector<unsigned> pending{0};
            starts[0]=AbiFrame{};
            for (std::size_t k=0;k<pending.size();++k) {
                const auto n=pending[k];
                const auto &b=cfg.blocks[n];
                auto &row=blocks[n];
                auto frame=*starts[n];
                using Exit=FunctionCFG::Exit;
                if (b.exit==Exit::Unresolved || b.exit==Exit::NoReturn) return nullptr;
                bool forward=false;
                for (unsigned i=b.first;i<=b.last;++i) {
                    const auto &ins=cfg.instructions[i];
                    if (ins.interrupt || ins.no_return || !work.spend()) return nullptr;
                    const auto op=cfg.micro_ir().read(image,ins.ip,ins.length);
                    if (!op || micro::opaque(*op.ins)) return nullptr;
                    const auto m=op.ins->mnemonic;
                    if (ins.flow==Flow::Stop) {
                        if (frame.sp || m!=ZYDIS_MNEMONIC_RET || ins.length!=1) return nullptr;
                        row.returns=!forward;
                        continue;
                    }
                    if (ins.flow==Flow::Jump || ins.flow==Flow::Conditional) {
                        if (ins.target==UINT32_MAX) return nullptr;
                        if (b.exit==Exit::Tail) {
                            if (frame.sp) return nullptr;
                            edges.push_back({&row,ins.target});
                        }
                        continue;
                    }
                    if (ins.flow==Flow::Call) {
                        if (!abi.call_frame(frame.sp) || ins.target==ins.ip+ins.length) return nullptr;
                        const auto nested=ins.target!=UINT32_MAX && ins.length==5 &&
                            op.ins->raw.imm[0].is_relative ? extent(image,ins.target) : 0;
                        if (nested && i+2==b.last && b.exit==Exit::Stop) {
                            if (!work.spend()) return nullptr;
                            const auto &after=cfg.instructions[i+1];
                            const auto leave=cfg.micro_ir().read(image,after.ip,after.length);
                            forward=leave && leave.ins->mnemonic==ZYDIS_MNEMONIC_ADD &&
                                leave.ins->operand_count_visible==2 &&
                                leave.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                leave.operands[0].reg.value==ZYDIS_REGISTER_RSP &&
                                leave.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                                leave.operands[1].imm.value.u==U32(-frame.sp);
                        }
                        if (forward) edges.push_back({&row,ins.target});
                        else {
                            // A direct call may return or spill *any*
                            // volatile input, including a stale RAX.
                            // A saved GPR is not a volatile argument.
                            const auto kept=nested ? preserved(ins.ip,op,ins.target,nested) : 0;
                            const auto from=kept==saved ? clobbers|memory : unknown;
                            row.steps.push_back({from,kept==saved ? clobbers : ~kept,0,from});
                        }
                        continue;
                    }
                    Step effect;
                    if (ins.flow!=Flow::Next || !step(op,frame,effect) ||
                        !frame.step(*op.ins,op.operands.data(),true)) return nullptr;
                    if (effect.written || effect.stored) row.steps.push_back(effect);
                }
                bool compatible=true;
                cfg.successors(n,[&](unsigned j){
                    row.depends(blocks[j]);
                    if (starts[j]) compatible&=*starts[j]==frame;
                    else {starts[j]=frame;pending.push_back(j);}
                });
                if (!compatible) return nullptr;
            }
            return blocks.data();
        }

        std::optional<Effect> inspect(U32 entry) {
            auto root=body(entry);
            if (!root) return {};
            for (std::size_t i=0;i<edges.size();++i) {
                const auto [row,target]=edges[i];
                auto child=body(target);
                if (!child) return {};
                row->depends(*child);
            }
            const auto update=[&](Block &b) {
                return work.spend(static_cast<unsigned>(b.steps.size())) && Block::update(b);
            };
            if (!solve_abi(*root,work,update) || !work.remaining || !root->result.returns) return {};
            return root->result;
        }
    };
    AbiSummaryCache<std::optional<Effect>,5> cache;
public:
    std::optional<bool> result(const Image &image,U32 ip,const ZydisDecodedInstruction &ins,
                               Mask sources,unsigned &work,Mask &killed,DirectLeafCache &leaves) {
        if (!work || !ins.raw.imm[0].value.s || !image.loader_unchanged(ip,ins.length)) return {};
        const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (target<=0 || target>=image.pe.image_size) return {};
        const AbiTarget key{static_cast<U32>(target),abi.id};
        if (!(sources&arguments)) {
            if (!(sources&1)) return {};
            if (overwritten(image,key.entry,sources,work)) return false;
        }
        const auto limit=std::min(work,4096u);
        if (!limit) return {};
        std::optional<Effect> answer;
        if (const auto *hit=cache.find(key,limit,work)) answer=*hit;
        else {
            AbiBudget budget{limit};
            answer=Graph{image,budget,leaves}.inspect(key.entry);
            work-=limit-budget.remaining;
            cache.store(key,limit,limit-budget.remaining,answer);
        }
        if (!answer || (answer->from[0]&(unknown|1))) return {};
        for (unsigned i=1;i<outputs.size();++i)
            if (!(answer->from[i]&(sources|unknown))) killed|=Mask{1}<<outputs[i];
        return (answer->from[0]&sources)!=0;
    }
};
} // namespace dfa::native
