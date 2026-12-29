#pragma once
#include "native_abi_frame.hpp"
#include "native_abi_inputs.hpp"
#include "native_memory_ssa.hpp"
#include "native_micro_ir.hpp"
#include <map>

namespace dfa::native {

// A helper can transfer a pointer through a return register or through
// an output argument. Both answers are projections of the same returns.
// Caller addresses are never part of the cached, formal summary.
class PointerEffects {
    using U32=std::uint32_t;
    using I64=std::int64_t;
    using Operand=ZydisDecodedOperand;
    static constexpr unsigned extent=160,instructions=32,allowance=512;
public:
    struct Address {
        unsigned input=0;
        std::int32_t offset=0,member=0;
        U32 load=0;
        bool operator==(const Address &) const=default;
        explicit operator bool() const {return input!=0;}
        Address shifted(I64 by) const {
            const auto delta=offset+by;
            if (!input || delta<INT32_MIN || delta>INT32_MAX) return {};
            auto result=*this;
            result.offset=static_cast<std::int32_t>(delta);
            return result;
        }
    };
    struct Store {
        std::int32_t offset=0;
        unsigned base=0,source=0,bytes=0; // One-based input IDs, zero for an unknown value.
        bool operator==(const Store &) const=default;
    };
    struct Outputs {
        std::array<Store,8> stores{};
        unsigned count=0;
        bool operator==(const Outputs &) const=default;
    };
    struct Summary : Outputs {
        Address returned;
        bool operator==(const Summary &) const=default;
    };

private:
    struct Values {
        AbiFrame frame;
        bool saved=false,closing=false,loaded=false;
        std::array<Address,16> regs{};
        std::map<int,Address> copies;
        Outputs outputs;

        unsigned weight() const {return unsigned(copies.size())+outputs.count;}
        std::optional<AbiChange> merge(const Values &other) {
            if (frame!=other.frame || saved!=other.saved || closing!=other.closing || outputs!=other.outputs)
                return {};
            bool changed=!loaded && other.loaded;
            loaded|=other.loaded;
            for (unsigned i=0;i<regs.size();++i) if (regs[i] && regs[i]!=other.regs[i]) {
                regs[i]={};
                changed=true;
            }
            changed|=std::erase_if(copies,[&](const auto &item) {
                const auto found=other.copies.find(item.first);
                return found==other.copies.end() || found->second!=item.second;
            })!=0;
            return AbiChange{changed};
        }

        bool local(int at,unsigned bytes,const AbiDescriptor &abi) const {
            if (at==AbiFrame::none) return false;
            return (at>=frame.sp && I64(at)+bytes<=(saved ? -8 : 0)) ||
                   (at>=8 && I64(at)+bytes<=abi.entry_stack());
        }
        static bool ordinary(const Operand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                v.mem.index==ZYDIS_REGISTER_NONE &&
                (v.mem.segment==ZYDIS_REGISTER_DS || v.mem.segment==ZYDIS_REGISTER_SS);
        }
        bool load(U32 ip,const Operand &src,unsigned bytes,const AbiDescriptor &abi,Address &value) {
            if (!ordinary(src)) return false;
            if (frame_slot(src,64)) {
                const auto at=frame.address(src);
                if (local(at,bytes,abi)) {
                    if (auto it=copies.find(at);bytes==8 && it!=copies.end()) value=it->second;
                    return true;
                }
                if (bytes!=8 || at<int(abi.entry_stack()) || at>512 || at%8) return false;
                value.input=unsigned(abi.gprs.size())+1+(unsigned(at)-abi.entry_stack())/8;
                loaded=true; // No unproved helper-side store may alias this input.
                return !outputs.count;
            }
            const auto base=gpr_number(src.mem.base);
            if (base<0 || regs[base].load || bytes!=8 || outputs.count) return false;
            value=regs[base].shifted(src.mem.disp.value);
            if (!value) return false;
            value.member=value.offset;
            value.offset=0;
            value.load=ip;
            loaded=true;
            return true;
        }
        bool store(const Operand &dst,unsigned bytes,const AbiDescriptor &abi,Address value) {
            if (!ordinary(dst)) return false;
            if (frame_slot(dst,64)) {
                const auto at=frame.address(dst);
                if (!local(at,bytes,abi)) return false;
                const MemoryDef write{at,bytes};
                std::erase_if(copies,[&](const auto &cell) {
                    return write.alias({cell.first,64})!=AliasClass::NoAlias;
                });
                if (value) copies.emplace(at,value);
                return true;
            }
            if (loaded || value.offset || value.load || value.input>abi.gprs.size() ||
                outputs.count==outputs.stores.size()) return false;
            const auto base=gpr_number(dst.mem.base);
            if (base<0) return false;
            const auto where=regs[base].shifted(dst.mem.disp.value);
            if (!where || where.load || where.input>abi.gprs.size()) return false;
            outputs.stores[outputs.count++]={where.offset,where.input,value.input,bytes};
            return true;
        }

        bool data(const MicroOp &op,U32 ip,const AbiDescriptor &abi) {
            const auto &ins=*op.ins;
            const auto m=ins.mnemonic;
            const auto v=op.operands;
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) return true;
            if (ins.operand_count_visible==1 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                v[0].reg.value==ZYDIS_REGISTER_RBP && ins.operand_width==64) {
                if (m==ZYDIS_MNEMONIC_PUSH && !closing && frame.sp==0 && !saved) saved=true;
                else if (m==ZYDIS_MNEMONIC_POP && saved && frame.sp==-8) {saved=false;closing=true;}
                else return false;
                return frame.step(ins,v.data());
            }
            if (closing || ins.operand_count_visible!=2) return false;
            const auto &dst=v[0],&src=v[1];
            if (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP)
                return dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       (src.type==ZYDIS_OPERAND_TYPE_REGISTER || src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE);

            const bool reg=dst.type==ZYDIS_OPERAND_TYPE_REGISTER;
            const int r=reg ? gpr_number(dst.reg.value) : -1;
            if (reg && dst.reg.value==ZYDIS_REGISTER_RSP && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto delta=src.imm.value.s;
                if (delta<=0 || delta>4096 || delta%8) return false;
                const int top=saved ? -8 : 0;
                if (m==ZYDIS_MNEMONIC_ADD && frame.sp+delta==top) closing=true;
                else if (m!=ZYDIS_MNEMONIC_SUB || frame.sp!=top) return false;
                return frame.step(ins,v.data());
            }
            if (reg && dst.reg.value==ZYDIS_REGISTER_RBP && saved && frame.bp==AbiFrame::none)
                return frame.step(ins,v.data()) && frame.bp!=AbiFrame::none;
            const auto scratch=[&](int id) {return id>=0 && (abi.volatile_gpr&(1u<<id));};
            if (reg && !scratch(r)) return false;
            if (reg && dst.size==64 && m==ZYDIS_MNEMONIC_LEA) {
                if (ins.address_width!=64 || src.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                    src.mem.index!=ZYDIS_REGISTER_NONE) return false;
                const auto base=gpr_number(src.mem.base);
                if (base<0) return false;
                regs[r]=regs[base].shifted(src.mem.disp.value);
                return true;
            }
            if (reg && dst.size==64 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
                if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
                const auto delta=I64(static_cast<std::int32_t>(src.imm.value.u));
                regs[r]=regs[r].shifted(m==ZYDIS_MNEMONIC_ADD ? delta : -delta);
                return true;
            }
            if (dst.size!=8 && dst.size!=16 && dst.size!=32 && dst.size!=64) return false;
            const unsigned bytes=dst.size/8;
            Address value{};
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int id=gpr_number(src.reg.value);
                if (id<0 || id==4 || id==5 || src.size!=dst.size) return false;
                if (bytes==8) value=regs[id];
                if (reg && m==ZYDIS_MNEMONIC_XCHG) {
                    if (!scratch(id)) return false;
                    regs[id]=bytes==8 ? regs[r] : Address{};
                    regs[r]=value;
                    return true;
                }
                if (reg && ins.meta.category==ZYDIS_CATEGORY_CMOV) {
                    if (regs[r]!=value) regs[r]={};
                    return true;
                }
            } else if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (!reg || ins.address_width!=64 || !load(ip,src,bytes,abi,value)) return false;
            } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            if (m!=ZYDIS_MNEMONIC_MOV) return false;
            if (!reg) return ins.address_width==64 && store(dst,bytes,abi,value);
            regs[r]=value;
            return true;
        }
    };

    static Summary inspect(const Image &image,AbiTarget key,AbiBudget &work) {
        if (!work.spend() || key.abi!=AbiId::Win64) return {};
        const auto &abi=abi_descriptor(key.abi);
        const auto start=key.entry;
        const auto owner=image.runtime_piece(start);
        if (owner && (owner->begin!=start || owner->entry!=start || owner->handler)) return {};
        const auto limit=std::min<std::size_t>(extent,image.at(start,true).size());
        const auto bytes=owner ? std::min<std::size_t>(limit,owner->end-start) :
                                 image.inferred_length(start,limit);
        if (!bytes || bytes>UINT32_MAX-start || !image.contiguous_code(start,bytes)) return {};
        const FlowRange range{start,start+static_cast<U32>(bytes)};
        const auto listing=discover_local_body(image,range,instructions,0,LocalBody::Leaf);
        if (!work.spend(unsigned(listing.ops.size())) || listing.ops.empty() || listing.ops.size()>instructions ||
            listing.apx || !listing.partial.empty() || listing.resume || listing.overlapping ||
            !listing.call_entries.empty() || !listing.jumps.empty() || !listing.switches.empty() ||
            !listing.transfers.empty()) return {};
        const FunctionCFG cfg(listing,{},range);
        if (cfg.has_extra_entry(start) || cfg.instructions.front().ip!=start) return {};
        Values initial;
        for (unsigned i=0;i<abi.gprs.size();++i) initial.regs[abi.gprs[i]].input=i+1;

        std::optional<Summary> result;
        const auto &ir=cfg.micro_ir();
        const auto step=[&](unsigned id,Values &s) {
            const auto &b=cfg.blocks[id];
            if (b.exit!=FunctionCFG::Exit::None && b.exit!=FunctionCFG::Exit::Stop) return false;
            for (unsigned i=b.first;i<=b.last;++i) {
                const auto &row=cfg.instructions[i];
                if (!work.spend() || row.interrupt || row.no_return ||
                    !image.readonly_section(row.ip,row.length,true) ||
                    !image.loader_unchanged(row.ip,row.length)) return false;
                const auto op=ir.read(image,row.ip,row.length);
                if (!op || (op.ins->attributes&ZYDIS_ATTRIB_HAS_LOCK)) return false;
                const auto &ins=*op.ins;
                if (row.flow==Flow::Next) {
                    if (!s.data(op,row.ip,abi)) return false;
                    continue;
                }
                if (i!=b.last) return false;
                if (row.flow==Flow::Conditional || row.flow==Flow::Jump)
                    return b.taken!=FunctionCFG::absent && ins.raw.imm[0].is_relative &&
                        (row.flow==Flow::Jump ? ins.mnemonic==ZYDIS_MNEMONIC_JMP :
                         b.fall!=FunctionCFG::absent && ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN &&
                         !op.gprs().written);
                if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_count_visible || ins.operand_width!=64 || s.saved || s.frame.sp) return false;
                // Keep a single witness IP for a dereference. Distinct
                // loads at two exits are not interchangeable evidence.
                Summary out{s.outputs,{}};
                if (!out.count && (!owner || owner->win64_unwind)) out.returned=s.regs[0];
                if (result && *result!=out) return false;
                result=out;
                return true;
            }
            return b.fall!=FunctionCFG::absent;
        };
        if (!abi_inputs(cfg,0,unsigned(cfg.blocks.size()),std::move(initial),work.remaining,step) ||
            !result) return {};
        return *result;
    }

    using Cache=AbiSummaryCache<Summary,3>;
    std::unique_ptr<Cache> cache;
public:
    Summary project(const Image &image,U32 target,unsigned &remaining) {
        if (!remaining) return {};
        const AbiTarget key{target,abi_at(image,target).id};
        if (!cache) cache=std::make_unique<Cache>();
        if (const auto *hit=cache->find(key,allowance,remaining)) return *hit;
        AbiBudget work{allowance};
        const auto summary=inspect(image,key,work);
        const unsigned cost=allowance-work.remaining;
        if (cost>remaining) {remaining=0;return {};}
        remaining-=cost;
        cache->store(key,allowance,cost,summary);
        return summary;
    }
};

} // namespace dfa::native
