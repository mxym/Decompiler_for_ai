#include "../native_switch.hpp"
#include "../native_micro_ir.hpp"
#include "../native_xref_decode.hpp"
#include <algorithm>
#include <bit>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Arg=ZydisDecodedOperand;
using Reg=ZydisRegister;
using M=ZydisMnemonic;
constexpr U32 unknown=UINT32_MAX;
bool plain(const MicroOp &op) {
    return op && op.ins->encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && op.ins->address_width==64 &&
        !(op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_REP|
                              ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_BND));
}
Reg reg(const Arg &a,unsigned width) {
    return a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.size==width &&
        gpr_number(a.reg.value)>=0 && gpr_number(a.reg.value)<16 ?
        a.reg.value : ZYDIS_REGISTER_NONE;
}
bool binary(const MicroOp &op,M m) {
    return plain(op) && op.ins->mnemonic==m && op.ins->operand_count_visible==2;
}
struct Tail {
    U32 compare,base_slot,mask,count;
    Reg selector,origin;
};
std::optional<Tail> decode_tail(const Image &image,MicroIR &ir,std::span<const U32> seq) {
    // CMP byte, JA, MOVZX, indexed dword load, XOR, MOVSXD, ADD, JMP.
    // One independent scalar copy may be scheduled before the JMP.
    if (seq.size()<8) return {};
    const auto jump=ir.read(image,seq.back());
    if (!plain(jump) || jump.ins->mnemonic!=ZYDIS_MNEMONIC_JMP || jump.ins->operand_count_visible!=1)
        return {};
    const auto dest=reg(jump.operands[0],64);
    if (!dest || dest==ZYDIS_REGISTER_RSP) return {};
    auto cursor=seq.size()-1;
    auto prev=[&]() {
        const auto p=--cursor;
        return ir.read(image,seq[p],seq[p+1]-seq[p]);
    };
    auto add=prev();
    if (binary(add,ZYDIS_MNEMONIC_MOV) && seq.size()>=9 && reg(add.operands[0],32) &&
        reg(add.operands[1],32) && !add.gpr(gpr_number(dest)).written && !add.gpr(4).written) add=prev();
    if (!binary(add,ZYDIS_MNEMONIC_ADD) || reg(add.operands[0],64)!=dest) return {};
    const auto origin=reg(add.operands[1],64);
    if (!origin || origin==dest || origin==ZYDIS_REGISTER_RSP) return {};
    const auto ext=prev();
    if (!binary(ext,ZYDIS_MNEMONIC_MOVSXD) || reg(ext.operands[0],64)!=dest) return {};
    const auto index=reg(ext.operands[1],32);
    if (!index || enclosing64(index)==origin || enclosing64(index)==ZYDIS_REGISTER_RSP) return {};
    const auto unmask=prev();
    if (!binary(unmask,ZYDIS_MNEMONIC_XOR) || reg(unmask.operands[0],32)!=index) return {};
    const auto &key=unmask.operands[1];
    if (key.type!=ZYDIS_OPERAND_TYPE_MEMORY || key.mem.base!=ZYDIS_REGISTER_RIP || key.size!=32) return {};
    const auto mask=xref::static_address(image,seq[cursor],*unmask.ins,key);
    if (!mask || image.at(*mask).size()<4) return {};
    const auto load=prev();
    if (!binary(load,ZYDIS_MNEMONIC_MOV) || reg(load.operands[0],32)!=index) return {};
    const auto &mem=load.operands[1];
    if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.mem.base!=ZYDIS_REGISTER_RSP ||
        mem.mem.index!=enclosing64(index) || mem.mem.segment!=ZYDIS_REGISTER_SS ||
        mem.mem.scale!=4 || mem.size!=32 || mem.mem.disp.value<0 || mem.mem.disp.value%4) return {};
    const auto zx=prev();
    if (!binary(zx,ZYDIS_MNEMONIC_MOVZX) || reg(zx.operands[0],32)!=index) return {};
    const auto selector=reg(zx.operands[1],8);
    const auto ja=prev();
    if (!selector || !plain(ja) || ja.ins->mnemonic!=ZYDIS_MNEMONIC_JNBE ||
        ja.operands[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto cmp=prev();
    if (!binary(cmp,ZYDIS_MNEMONIC_CMP) || reg(cmp.operands[0],8)!=selector ||
        cmp.operands[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto max=cmp.operands[1].imm.value.u;
    if (!max || max>=SwitchFacts::stack_slots) return {};
    return Tail{seq[cursor],U32(mem.mem.disp.value),*mask,U32(max+1),selector,origin};
}

// Each symbol is an operand of the particular stack initializer. Never
// replace a mutable mask by the bytes currently present in the file.
struct Symbol {
    enum Kind { Unknown, Label, LowLabel, Mask, Difference, Encoded } kind=Unknown;
    U32 label=0,origin=0;
};
struct Initializer {
    const Image &image;
    const Tail &tail;
    const U32 start,end;
    std::array<Symbol,16> regs{};
    std::array<U32,SwitchFacts::stack_slots> targets{};
    U32 base=unknown,stored=0;
    unsigned origin_id;
    Initializer(const Image &im,const Tail &t,U32 lo,U32 hi)
        : image(im),tail(t),start(lo),end(hi),origin_id(gpr_number(t.origin)) {
        targets.fill(unknown);
    }
    Symbol assignment(U32 pc,const MicroOp &op) const {
        if (!plain(op) || op.ins->operand_count_visible!=2) return {};
        const auto &d=op.operands[0],&s=op.operands[1];
        if (s.type==ZYDIS_OPERAND_TYPE_MEMORY && s.mem.base==ZYDIS_REGISTER_RIP) {
            const auto address=xref::static_address(image,pc,*op.ins,s);
            if (!address) return {};
            if (reg(d,64) && op.ins->mnemonic==ZYDIS_MNEMONIC_LEA && *address>=start && *address<end)
                return {Symbol::Label,*address};
            if (reg(d,32) && op.ins->mnemonic==ZYDIS_MNEMONIC_MOV && *address==tail.mask)
                return {Symbol::Mask};
            return {};
        }
        if (!reg(d,32) || !reg(s,32)) return {};
        const auto &x=regs[gpr_number(d.reg.value)],&y=regs[gpr_number(s.reg.value)];
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_MOV)
            return y.kind==Symbol::Label ? Symbol{Symbol::LowLabel,y.label} : y;
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_SUB && (x.kind==Symbol::Label || x.kind==Symbol::LowLabel) &&
            y.kind==Symbol::Label && enclosing64(s.reg.value)==tail.origin)
            return {Symbol::Difference,x.label,y.label};
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_XOR && x.kind==Symbol::Difference && y.kind==Symbol::Mask)
            return {Symbol::Encoded,x.label,x.origin};
        return {};
    }
    bool write(const MicroOp &op) {
        if (!op.memory().writes) return true;
        const auto &slot=op.operands[0];
        if (!frame_slot(slot,op.ins->address_width) || slot.mem.base!=ZYDIS_REGISTER_RSP ||
            slot.actions!=ZYDIS_OPERAND_ACTION_WRITE) return !stored;
        const auto offset=slot.mem.disp.value-tail.base_slot;
        if (offset+slot.size/8<=0 || offset>=4*tail.count) return true;
        if (!binary(op,ZYDIS_MNEMONIC_MOV) || slot.size!=32 || (offset&3) ||
            !reg(op.operands[1],32)) return !stored;
        const auto &value=regs[gpr_number(op.operands[1].reg.value)];
        if (value.kind!=Symbol::Encoded) return !stored;
        auto &target=targets[std::size_t(offset/4)];
        if (target!=unknown || (base!=unknown && base!=value.origin)) return false;
        const auto delta=std::int64_t(value.label)-value.origin;
        if (delta<INT32_MIN || delta>INT32_MAX) return false;
        target=value.label;
        base=value.origin;
        ++stored;
        return true;
    }
    bool scan(MicroIR &ir,SwitchFacts &facts) {
        auto pc=start;
        auto left=SwitchFacts::stack_scan_ops;
        while (pc<tail.compare) {
            if (!left || !facts.stack_budget) return false;
            --left;
            --facts.stack_budget;
            const auto op=ir.read(image,pc);
            if (!op || op.ins->length>tail.compare-pc || micro::opaque(*op.ins)) return false;
            const auto cat=op.ins->meta.category;
            if (cat==ZYDIS_CATEGORY_RET) return false;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_CALL) {
                // A later level can be reached via another dispatcher.
                // At that point only the initial layout is known.
                if (stored) {
                    if (stored!=tail.count || cat==ZYDIS_CATEGORY_CALL) return false;
                    if (cat==ZYDIS_CATEGORY_UNCOND_BR) break;
                } else {
                    if (cat!=ZYDIS_CATEGORY_CALL) return false;
                    regs={};
                }
            } else {
                if ((stored && (op.gpr(4).written || op.gpr(origin_id).written)) || !write(op)) return false;
                auto assigned=assignment(pc,op);
                for (auto ids=op.gprs().written&0xffffu;ids;ids&=ids-1)
                    regs[std::countr_zero(ids)]={};
                if (assigned.kind!=Symbol::Unknown)
                    regs[gpr_number(op.operands[0].reg.value)]=assigned;
            }
            pc+=op.ins->length;
        }
        return stored==tail.count && regs[origin_id].kind==Symbol::Label && regs[origin_id].label==base;
    }
};
}
std::optional<SwitchTable> stack_dispatch(const Image &image,std::span<const U32> seq,U32 start,U32 end,SwitchFacts &facts) {
    if (image.is_macho() || seq.size()<8 || end<=start) return {};
    MicroIR ir;
    const auto tail=decode_tail(image,ir,seq);
    if (!tail || tail->compare<=start) return {};
    Initializer init(image,*tail,start,end);
    if (!init.scan(ir,facts)) return {};
    SwitchTable table{};
    table.partial_paths=table.stack_candidate=true;
    table.compare=table.proof_start=tail->compare;
    table.selector="XOR rel32 if slots, frame, "+std::string(ZydisRegisterGetString(tail->origin))+
        " and mask +0x"+hex_rva(tail->mask)+" unchanged: "+ZydisRegisterGetString(tail->selector);
    // Preserve physical order. Duplicate labels are allowed, overlapping
    // entry instructions are not independent pieces of supporting evidence.
    unsigned runs=0;
    for (auto target:std::span(init.targets).first(tail->count)) {
        if (table.targets.empty() || table.targets.back()!=target) {
            if (runs && !(runs%8)) table.case_pages.push_back(U32(table.targets.size()));
            ++runs;
        }
        table.targets.push_back(target);
    }
    auto sorted=std::span(init.targets).first(tail->count);
    std::ranges::sort(sorted);
    U32 previous=unknown;
    std::uint64_t after=0;
    for (auto t:sorted) {
        if (t==previous) continue;
        if (t<after || (t>=tail->compare && t<=seq.back())) return {};
        const auto op=ir.read(image,t);
        if (!op || op.ins->length>end-t) return {};
        after=std::uint64_t(t)+op.ins->length;
        ++table.distinct_targets;
        previous=t;
    }
    if (table.distinct_targets<2) return {};
    return table;
}
bool has_stack_dispatch(const std::map<U32,SwitchTable> &tables) {
    return std::ranges::any_of(tables,[](const auto &entry){return entry.second.stack_candidate;});
}
void qualify_stack_dispatch(NativeAnswer &out) {
    if (!out.error.empty()) return;
    if (out.scope.find("XOR")==out.scope.npos) out.scope+="; partial: XOR stack dispatch stability unverified";
    for (auto &row:out.lines)
        if (!row.text.starts_with(stack_dispatch_assumption))
            row.text.insert(0,std::string(stack_dispatch_assumption)+" ");
}
void qualify_stack_dispatch(NativeAnswer &out,const std::map<U32,SwitchTable> &tables,bool assembly) {
    if (!has_stack_dispatch(tables)) return;
    if (assembly) {
        for (auto &row:out.lines) row.text.append(" ; ").append(stack_dispatch_assumption);
    } else qualify_stack_dispatch(out);
}
} // namespace dfa::native
