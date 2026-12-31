#include "../native_switch.hpp"
#include "../ir/total_integer.hpp"
#include "../native_abi_frame.hpp"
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
    return op && ir::plain(*op.ins);
}
Reg reg(const Arg &a,unsigned width) {
    return a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.size==width &&
        gpr_number(a.reg.value)>=0 && gpr_number(a.reg.value)<16 ?
        a.reg.value : ZYDIS_REGISTER_NONE;
}
bool binary(const MicroOp &op,M m) {
    return plain(op) && op.ins->mnemonic==m && op.ins->operand_count_visible==2;
}
struct Mask {
    U32 value=0;
    bool literal=false;
    bool operator==(const Mask &) const=default;
};
std::optional<Mask> mask_operand(const Image &image,U32 pc,const MicroOp &op,const Arg &arg) {
    if (arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !arg.imm.is_relative)
        return Mask{U32(arg.imm.value.u),true};
    if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        arg.mem.base!=ZYDIS_REGISTER_RIP || arg.size!=32) return {};
    const auto addr=xref::static_address(image,pc,*op.ins,arg);
    if (!addr || image.at(*addr).size()<4) return {};
    return Mask{*addr,false};
}
struct Tail {
    U32 compare,count;
    Reg selector,origin,frame;
    std::int64_t base_slot;
    Mask mask;
};

// A switch is being discovered, so its CFG does not yet exist. Use
// physical MicroIR definitions in the verified fall-through window of
// switch_at. The window bounds the work, not a prescribed instruction
// sequence. Unknown and partial writes kill the entire affected term.
struct Term {
    enum Kind { Unknown, Input, Key, Slot, Decoded, Delta, Target } kind=Unknown;
    Reg input=ZYDIS_REGISTER_NONE,frame=ZYDIS_REGISTER_NONE;
    unsigned bits=0;
    std::int64_t slot=0;
    Mask mask{};
};
struct TailFlow {
    const Image &image;
    Reg selector;
    unsigned width;
    std::array<Term,16> regs{};
    TailFlow(const Image &im,Reg reg,unsigned bits) : image(im),selector(reg),width(bits) {
        for (ZyanU8 i=0;i<regs.size();++i)
            regs[i]={Term::Input,ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,i),ZYDIS_REGISTER_NONE,64};
    }
    Term get(Reg r) const {
        const int i=gpr_number(r);
        return i>=0 && i<16 ? regs[i] : Term{};
    }
    bool bounded(Reg r) const {
        const auto index=get(r);
        // CMP r32 does not clear the high half of a 64-bit address
        // register. Require an actual extension of the tested slice.
        return index.kind==Term::Input && index.input==enclosing64(selector) && index.bits==width;
    }
    static Term sum(Term a,Term b) {
        if (a.kind==Term::Input) std::swap(a,b);
        if (a.kind!=Term::Delta || b.kind!=Term::Input || b.bits!=64 || b.input==ZYDIS_REGISTER_RSP)
            return {};
        a.kind=Term::Target;
        a.input=b.input;
        return a;
    }
    Term operand(U32 pc,const MicroOp &op,const Arg &arg) const {
        if (reg(arg,32) || reg(arg,64)) return get(arg.reg.value);
        if (auto mask=mask_operand(image,pc,op,arg)) {
            Term key{Term::Key};
            key.mask=*mask;
            return key;
        }
        if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            arg.size!=32 || arg.mem.scale!=4 || arg.mem.disp.value%4 ||
            (arg.mem.base!=ZYDIS_REGISTER_RSP && arg.mem.base!=ZYDIS_REGISTER_RBP) ||
            arg.mem.segment!=ZYDIS_REGISTER_SS || !bounded(arg.mem.index)) return {};
        const auto frame=get(arg.mem.base);
        if (frame.kind!=Term::Input || frame.input!=arg.mem.base || frame.bits!=64) return {};
        Term part{Term::Slot};
        part.frame=arg.mem.base;
        part.slot=arg.mem.disp.value;
        return part;
    }
    Term term(U32 pc,const MicroOp &op) const {
        const auto &d=op.operands[0],&s=op.operands[1];
        const auto m=op.ins->mnemonic;
        if (m==ZYDIS_MNEMONIC_LEA && d.size==64 && s.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            s.mem.type==ZYDIS_MEMOP_TYPE_AGEN && !s.mem.disp.value && s.mem.scale==1)
            return sum(get(s.mem.base),get(s.mem.index));
        if (m==ZYDIS_MNEMONIC_MOVZX && (reg(s,8) || reg(s,16))) {
            if (s.reg.value>=ZYDIS_REGISTER_AH && s.reg.value<=ZYDIS_REGISTER_BH) return {};
            auto src=get(s.reg.value);
            if (src.kind!=Term::Input) return {};
            src.bits=std::min<unsigned>(src.bits,s.size);
            return src;
        }
        auto src=operand(pc,op,s);
        if (m==ZYDIS_MNEMONIC_MOV) {
            if (d.size==32) {
                if (src.kind==Term::Target || src.kind==Term::Delta) return {};
                if (src.kind==Term::Input) src.bits=std::min(src.bits,32u);
            }
            return src;
        }
        auto dst=get(d.reg.value);
        if (m==ZYDIS_MNEMONIC_XOR && d.size==32) {
            if (dst.kind==Term::Key) std::swap(dst,src);
            if (dst.kind!=Term::Slot || src.kind!=Term::Key) return {};
            dst.kind=Term::Decoded;
            dst.mask=src.mask;
            return dst;
        }
        if (m==ZYDIS_MNEMONIC_MOVSXD && d.size==64 && s.size==32 && src.kind==Term::Decoded) {
            src.kind=Term::Delta;
            return src;
        }
        if (m==ZYDIS_MNEMONIC_ADD && d.size==64 && reg(s,64)) return sum(dst,src);
        return {};
    }
    bool apply(U32 pc,const MicroOp &op,bool guarded) {
        if (!plain(op) || op.gpr(4).written || op.memory().writes) return false;
        const bool load=!ir::total_integer(op);
        if (load && !binary(op,ZYDIS_MNEMONIC_MOV) && !binary(op,ZYDIS_MNEMONIC_XOR)) return false;
        Term value;
        int dst=-1;
        if (op.ins->operand_count_visible==2 && (reg(op.operands[0],32) || reg(op.operands[0],64))) {
            dst=gpr_number(op.operands[0].reg.value);
            if (op.gpr(dst).replaced==UINT64_MAX) value=term(pc,op);
        }
        if (load && value.kind!=Term::Key && value.kind!=Term::Slot && value.kind!=Term::Decoded) return false;
        if (!guarded && value.kind==Term::Slot) return false;
        for (auto ids=op.gprs().written&0xffffu;ids;ids&=ids-1) regs[std::countr_zero(ids)]={};
        if (dst>=0 && value.kind!=Term::Unknown) regs[dst]=value;
        return true;
    }
};

std::optional<Tail> decode_tail(const Image &image,MicroIR &ir,std::span<const U32> seq) {
    if (seq.empty() || seq.size()>SwitchSequence{}.size()) return {};
    const auto jump=ir.read(image,seq.back());
    if (!plain(jump) || jump.ins->mnemonic!=ZYDIS_MNEMONIC_JMP || jump.ins->operand_count_visible!=1)
        return {};
    const auto dest=reg(jump.operands[0],64);
    if (!dest || dest==ZYDIS_REGISTER_RSP) return {};
    std::array<MicroOp,SwitchSequence{}.size()> ops;
    const auto last=seq.size()-1;
    auto guard=last;
    // The guard consumes the flags of the bound on this very path.
    // Interleaved instructions which redefine any demanded flag veto it.
    for (auto i=last;i;) {
        --i;
        auto &op=ops[i];
        op=ir.read(image,seq[i],seq[i+1]-seq[i]);
        if (!plain(op)) return {};
        const auto m=op.ins->mnemonic;
        if (guard==last) {
            if (op.ins->meta.category!=ZYDIS_CATEGORY_COND_BR) {
                if (op.ins->meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || op.memory().writes) return {};
                continue;
            }
            if ((m!=ZYDIS_MNEMONIC_JNBE && m!=ZYDIS_MNEMONIC_JNB) ||
                op.ins->operand_count_visible!=1 || op.operands[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                !op.operands[0].imm.is_relative) return {};
            const auto other=std::int64_t(seq[i+1])+op.operands[0].imm.value.s;
            if (other>=seq[i+1] && other<std::int64_t(seq.back())+jump.ins->length) return {};
            guard=i;
            continue;
        }
        const auto flags=ops[guard].flags().read;
        if (!flags || !(op.flags().written&flags)) continue;
        if (!binary(op,ZYDIS_MNEMONIC_CMP) || (op.flags().replaced&flags)!=flags ||
            op.operands[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        const auto width=op.operands[0].size;
        const auto selector=reg(op.operands[0],width);
        if (!selector || (selector>=ZYDIS_REGISTER_AH && selector<=ZYDIS_REGISTER_BH)) return {};
        auto count=op.operands[1].imm.value.u;
        if (count>SwitchFacts::stack_slots) return {};
        count+=ops[guard].ins->mnemonic==ZYDIS_MNEMONIC_JNBE;
        if (count<2 || count>SwitchFacts::stack_slots) return {};
        TailFlow state(image,selector,width);
        for (auto j=i+1;j<last;++j)
            if (j!=guard && !state.apply(seq[j],ops[j],j>guard)) return {};
        const auto root=state.get(dest);
        if (root.kind!=Term::Target) return {};
        return Tail{seq[i],U32(count),selector,root.input,root.frame,root.slot,root.mask};
    }
    return {};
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
    AbiFrame frame;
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
        }
        if (reg(d,64) && reg(s,64) && op.ins->mnemonic==ZYDIS_MNEMONIC_MOV)
            return regs[gpr_number(s.reg.value)];
        if (!reg(d,32)) return {};
        const auto key=mask_operand(image,pc,op,s);
        if (key && *key==tail.mask) {
            if (op.ins->mnemonic==ZYDIS_MNEMONIC_MOV) return {Symbol::Mask};
            const auto &value=regs[gpr_number(d.reg.value)];
            if (op.ins->mnemonic==ZYDIS_MNEMONIC_XOR && value.kind==Symbol::Difference)
                return {Symbol::Encoded,value.label,value.origin};
        }
        if (!reg(s,32)) return {};
        const auto &x=regs[gpr_number(d.reg.value)],&y=regs[gpr_number(s.reg.value)];
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_MOV)
            return y.kind==Symbol::Label ? Symbol{Symbol::LowLabel,y.label} : y;
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_SUB && (x.kind==Symbol::Label || x.kind==Symbol::LowLabel) &&
            (y.kind==Symbol::Label || y.kind==Symbol::LowLabel))
            return {Symbol::Difference,x.label,y.label};
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_XOR) {
            if (x.kind==Symbol::Difference && y.kind==Symbol::Mask) return {Symbol::Encoded,x.label,x.origin};
            if (y.kind==Symbol::Difference && x.kind==Symbol::Mask) return {Symbol::Encoded,y.label,y.origin};
        }
        return {};
    }
    bool write(const MicroOp &op) {
        if (!op.memory().writes) return true;
        const auto &slot=op.operands[0];
        if (!plain(op) || !frame_slot(slot,op.ins->address_width) ||
            slot.actions!=ZYDIS_OPERAND_ACTION_WRITE) return !stored;
        const auto at=frame.address(slot);
        const auto first=AbiFrame::offset(frame.coordinate(tail.frame),tail.base_slot);
        if (at==AbiFrame::none || first==AbiFrame::none || first<frame.sp) return !stored;
        const auto offset=std::int64_t(at)-first;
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
                    frame={};
                }
            } else {
                if ((stored && (op.gpr(4).written || op.gpr(gpr_number(tail.frame)).written ||
                                op.gpr(origin_id).written)) || !write(op)) return false;
                if ((op.gpr(4).written || op.gpr(5).written) &&
                    (!plain(op) || !frame.step(*op.ins,op.operands.data(),true))) return false;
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
    if (image.is_macho() || seq.empty() || end<=start) return {};
    MicroIR ir;
    const auto tail=decode_tail(image,ir,seq);
    if (!tail || tail->compare<=start) return {};
    Initializer init(image,*tail,start,end);
    if (!init.scan(ir,facts)) return {};
    SwitchTable table{};
    table.partial_paths=table.stack_candidate=true;
    table.compare=table.proof_start=tail->compare;
    table.selector="XOR rel32 if slots, frame, "+std::string(ZydisRegisterGetString(tail->origin))+
        (tail->mask.literal ? " unchanged, literal XOR 0x"+hex_rva(tail->mask.value) :
                              " and mask +0x"+hex_rva(tail->mask.value)+" unchanged")+
        ": "+ZydisRegisterGetString(tail->selector);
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
