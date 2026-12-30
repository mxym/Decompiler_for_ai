#include "native_micro_ir.hpp"
#include "native_function_cfg.hpp"
#include "native_function.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"
#include <cstring>

namespace dfa::native {
using U32=std::uint32_t;

void MicroInstruction::assign(const MicroInstruction &source) {
    ins=source.ins;
    if (ins.operand_count==2) std::memcpy(op,source.op,2*sizeof(*op));
    else if (ins.operand_count==1) op[0]=source.op[0];
    else std::memcpy(op,source.op,ins.operand_count*sizeof(*op));
}

// Hits are a hash probe and a page lease. At capacity give pages read
// again a second turn. A page with external leases is only detached.
MicroIR::Entry *MicroIR::fill(const Image &image,U32 ip,unsigned length) const {
    const auto bytes=image.at(ip,true);
    if (bytes.empty() || bytes.size()<length) return nullptr;
    while (reused&(1u<<hand)) {
        reused&=~(1u<<hand);
        hand=(hand+1)%unsigned(pages.size());
    }
    auto &page=pages[hand];
    if (page && page->used==page->rows.size()) {
        for (auto &old:page->rows) {
            auto **link=&bucket(old.ip);
            while (*link!=&old) link=&(*link)->next;
            *link=old.next;
        }
        if (page.use_count()!=1) page.reset();
        else page->used=0;
    }
    if (!page) page=std::make_shared_for_overwrite<Page>();
    auto &slot=page->rows[page->used];
    auto &row=slot.record;
    if (!intel_decoder().read_data_selected(bytes,row.ins,row.op) ||
        (length && row.ins.length!=length)) return nullptr;
    auto &head=bucket(ip);
    slot.ip=ip;
    slot.page=hand;
    slot.next=head;
    head=&slot;
    if (++page->used==page->rows.size()) hand=(hand+1)%unsigned(pages.size());
    return &slot;
}

MicroOp MicroIR::read(const Image &image,U32 ip,unsigned length) const {
    auto *at=bucket(ip);
    while (at && at->ip!=ip) at=at->next;
    if (!at) {
        at=fill(image,ip,length);
        if (!at) return {};
    } else {
        if (length && at->record.ins.length!=length) return {};
        const auto &page=*pages[at->page];
        if (page.used==page.rows.size()) reused|=1u<<at->page;
    }
    const auto &record=at->record;
    return {&record.ins,{record.op,record.ins.operand_count},{pages[at->page],&record}};
}

std::size_t MicroIR::storage_bytes() const {
    const auto occupied=std::count_if(pages.begin(),pages.end(),[](const auto &p){return bool(p);});
    return sizeof(*this)+occupied*(sizeof(Page)+2*sizeof(void *));
}

MicroOp micro_op(const Image &image,const FunctionCode &code,U32 ip,const FunctionOp &op) {
    const auto &ins=op.ins;
    if (visible_data(ins)) return {&ins,{op.ops,ins.operand_count_visible},{}};
    auto selected=function_cfg(image,code).micro_ir().read(image,ip,ins.length);
    if (!selected || selected.ins->mnemonic!=ins.mnemonic || selected.ins->operand_count!=ins.operand_count ||
        selected.ins->operand_count_visible!=ins.operand_count_visible) return {};
    return selected;
}

namespace micro {
ShiftCount shift_count(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (!ins.operand_count_visible) return {};
    const auto &count=ops[ins.operand_count_visible-1];
    const auto width=ops[0].size;
    if (!width || count.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto masked=static_cast<unsigned>(count.imm.value.u)&(width==64 ? 63u : 31u);
    unsigned effective=masked;
    if (carry_rotate(ins.mnemonic)) effective%=width+1;
    else if (ins.mnemonic==ZYDIS_MNEMONIC_ROL || ins.mnemonic==ZYDIS_MNEMONIC_ROR) effective%=width;
    return {masked,effective,true};
}

ShiftWrite shift_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    const auto m=ins.mnemonic;
    if (!shift_or_rotate(m) && !carry_rotate(m) && !funnel_shift(m)) return ShiftWrite::Written;
    const auto count=shift_count(ins,ops);
    if (!count.immediate) return ShiftWrite::Possible;
    if (!count.effective) return ShiftWrite::Unchanged;
    return funnel_shift(m) && count.effective>ops[0].size ? ShiftWrite::Possible : ShiftWrite::Written;
}

bool opaque(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_SYSCALL: case ZYDIS_CATEGORY_SYSRET: case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSTEM: case ZYDIS_CATEGORY_UINTR: case ZYDIS_CATEGORY_VTX: case ZYDIS_CATEGORY_SGX:
        return true;
    default: return ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                    ins.mnemonic==ZYDIS_MNEMONIC_XABORT;
    }
}
} // namespace micro

namespace {
bool clears(const MicroOp &op) {
    const auto m=op.ins->mnemonic;
    return (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
        op.ins->operand_count_visible==2 && op.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.operands[0].reg.value==op.operands[1].reg.value;
}
}

MicroRegisters MicroOp::gprs() const {
    MicroRegisters result;
    // WIDENOP can expose both a memory shape and an encoded GPR.
    // Neither is a data operand, including in register-only encodings.
    if (ins->mnemonic==ZYDIS_MNEMONIC_NOP) return result;
    const bool reset=clears(*this);
    for (const auto &v:operands) {
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && !address_hint(*ins)) {
            for (auto r:{v.mem.base,v.mem.index}) if (const auto id=gpr_number(r);id>=0) result.read|=1u<<id;
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto id=gpr_number(v.reg.value);
        if (id<0) continue;
        if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !reset) result.read|=1u<<id;
        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
            result.written|=1u<<id;
            if (v.size==64) result.wide|=1u<<id;
        }
    }
    return result;
}

MicroAccess MicroOp::gpr(unsigned id) const {
    MicroAccess out;
    if (id>=16 || ins->mnemonic==ZYDIS_MNEMONIC_NOP) return out;
    const bool reset=clears(*this);
    for (unsigned i=0;i<operands.size();++i) {
        const auto &v=operands[i];
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && !address_hint(*ins) &&
            (gpr_number(v.mem.base)==int(id) || gpr_number(v.mem.index)==int(id)))
            out.read|=fixed_width::low(ins->address_width);
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(v.reg.value)!=int(id)) continue;
        const auto mask=fixed_width::low(v.size)<<fixed_width::byte_shift(v.reg.value);
        if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !reset) out.read|=mask;
        if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (out.operand==UINT32_MAX) out.operand=i;
        out.implicit|=v.visibility!=ZYDIS_OPERAND_VISIBILITY_EXPLICIT;
        const auto shift=i ? micro::ShiftWrite::Written : micro::shift_write(*ins,operands.data());
        // With a zero source BSF/BSR leave the destination undefined.
        // A possible write is insufficient to discard the previous value.
        const bool conditional=(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
            ins->mnemonic==ZYDIS_MNEMONIC_BSF || ins->mnemonic==ZYDIS_MNEMONIC_BSR;
        if (shift!=micro::ShiftWrite::Unchanged) {
            out.written|=mask;
            if (shift==micro::ShiftWrite::Written && !conditional) {
                out.replaced|=mask;
                if (reset) out.zero|=mask;
            }
        }
        if (v.size==32) {
            constexpr auto high=UINT64_C(0xffffffff00000000);
            out.written|=high;
            if (!conditional || ins->meta.category==ZYDIS_CATEGORY_CMOV) {
                out.replaced|=high;
                out.zero|=high;
            }
        }
    }
    return out;
}

MicroVectors MicroOp::vectors() const {
    const auto m=ins->mnemonic;
    if (m==ZYDIS_MNEMONIC_VZEROUPPER) return {};
    if (m==ZYDIS_MNEMONIC_VZEROALL) return {0xffff};
    if (restores_vector_state(m)) return {UINT32_MAX};
    MicroVectors out;
    for (unsigned i=0;i<operands.size();++i) {
        const auto &v=operands[i];
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (const auto id=xmm_id(v.reg.value);id>=0) {
            out.written|=1u<<id;
            if (!i && ins->operand_count_visible) out.primary=id;
        }
    }
    return out;
}

MicroAccess MicroOp::low_vector(unsigned id) const {
    MicroAccess out;
    if (id>=32 || ins->mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) return out;
    if (id<16 && ins->mnemonic==ZYDIS_MNEMONIC_VZEROALL) return {0,15,15,15,UINT32_MAX,true};
    if (restores_vector_state(ins->mnemonic)) return {0,15,0,0,UINT32_MAX,true};
    const auto *v=operands.data();
    XmmWrite write;
    if (ins->operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        xmm_id(v[0].reg.value)>=0 && (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
        write=xmm_write(*ins,v,15);
    for (unsigned i=0;i<operands.size();++i) {
        const auto &arg=v[i];
        if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(arg.reg.value)!=int(id)) continue;
        if (write.known && i<ins->operand_count_visible) out.read|=write.inputs[i];
        else if (arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ) out.read|=xmm_use_lanes(*ins,v,id);
        if (!(arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        out.operand=i;
        out.implicit|=arg.visibility!=ZYDIS_OPERAND_VISIBILITY_EXPLICIT;
        if (!i && write.known) {
            out.written|=write.affected;
            out.zero|=write.zero;
            if (!write.masked || ins->avx.mask.mode==ZYDIS_MASK_MODE_ZEROING)
                out.replaced|=write.affected;
        } else out.written=15;
    }
    return out;
}

MicroMemory MicroOp::memory() const {
    MicroMemory out;
    if (address_hint(*ins) || ins->mnemonic==ZYDIS_MNEMONIC_LEA) return out;
    for (const auto &v:operands) if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN) {
        out.reads|=(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)!=0;
        out.writes|=(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
        out.conditional|=(v.actions&(ZYDIS_OPERAND_ACTION_CONDREAD|ZYDIS_OPERAND_ACTION_CONDWRITE))!=0;
    }
    return out;
}

MicroFlags MicroOp::flags() const {
    if (!ins->cpu_flags) return {};
    const auto &f=*ins->cpu_flags;
    const auto written=f.modified|f.set_0|f.set_1|f.undefined;
    MicroFlags out{f.tested,written,written,f.undefined,f.set_0,f.set_1};
    const auto m=ins->mnemonic;
    if (micro::shift_or_rotate(m) || micro::carry_rotate(m) || micro::funnel_shift(m)) {
        const auto count=micro::shift_count(*ins,operands.data());
        if (!count.immediate) return {f.tested,written,0,f.undefined};
        if (!count.masked || (micro::carry_rotate(m) && !count.effective)) return {};
        // Zydis cannot distinguish a dynamic shift count from a known
        // immediate here. Compute the definitely defined flags once,
        // including byte rotates through CF and out-of-width SHLD/SHRD.
        const auto width=operands[0].size;
        const bool rotate=m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR || micro::carry_rotate(m);
        std::uint32_t established=0;
        if (!micro::funnel_shift(m) || count.masked<=width) {
            if (!rotate) established=ZYDIS_CPUFLAG_PF|ZYDIS_CPUFLAG_ZF|ZYDIS_CPUFLAG_SF;
            if (rotate || micro::funnel_shift(m) || m==ZYDIS_MNEMONIC_SAR || count.masked<width)
                established|=ZYDIS_CPUFLAG_CF;
            if (count.masked==1) established|=ZYDIS_CPUFLAG_OF;
        }
        out.undefined=written&~established;
    }
    if (ins->meta.category==ZYDIS_CATEGORY_STRINGOP &&
        (ins->attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE)))
        out.replaced=out.zero=out.one=0;
    return out;
}
} // namespace dfa::native
