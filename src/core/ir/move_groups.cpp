#include "move_groups.hpp"
#include "../display/native_display.hpp"
#include "../native_micro_ir.hpp"

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;

bool simple(const BodyRow &row,const FunctionCode &code) {
    if ((row.kind!=Kind::Statement && row.kind!=Kind::Vector) || !row.op || row.count!=1 ||
        row.compact_exit() || row.saved_input || row.preview_input || row.late_preview ||
        row.source_rows || row.projected_calls || row.region!=RegionForm::None) return false;
    const auto &op=*row.op;
    return !op.names && !op.object_inputs[0] && !op.object_inputs[1] && !op.non_branch_entry &&
        !op.indirect_entry && !op.folded && !op.fixed_index && !op.guard && !op.inline_guard &&
        !op.loop_latch && op.ins.operand_count_visible==2 && op.ins.address_width==64 &&
        !code.transfers.contains(row.rva) && !code.intersects_dispatch(row.rva,std::uint64_t(row.rva)+op.ins.length) &&
        !(op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_BND|
                             ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE));
}
bool small(const ZydisDecodedOperand &v) {
    // Only the C0 control range, below any printable literal.
    return v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative && v.imm.value.u<' ';
}
bool member(const FunctionCode &code,const BodyRow &row) {
    return simple(row,code) && row.kind==Kind::Statement && row.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
        row.op->ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        (row.op->ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || small(row.op->ops[1]));
}

struct Spelling {
    unsigned count=0;
    std::string text;
};
std::string name(ZydisRegister reg) {return ZydisRegisterGetString(reg);}

// Keep the original register order. Only independent values may be
// written as a tuple. A self XOR also needs a proof for all flags.
Spelling setup(const Image &image,const FunctionCode &code,auto get) {
    unsigned used=0,written=0,n=0;
    std::string lhs,rhs;
    for (;n<MoveGroup::register_limit;++n) {
        const auto *row=get(n);
        if (!row || row->kind!=Kind::Statement) break;
        const auto &op=*row->op;
        if (op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) break;
        const auto &d=op.ops[0],&s=op.ops[1];
        if (d.type!=ZYDIS_OPERAND_TYPE_REGISTER || (d.size!=32 && d.size!=64)) break;
        const int dst=gpr_number(d.reg.value);
        if (dst<0 || dst>=16 || dst==4 || (used&(1u<<dst))) break;
        const auto m=op.ins.mnemonic;
        std::string term;
        if (m==ZYDIS_MNEMONIC_MOV && small(s)) term=std::to_string(s.imm.value.u);
        // The only possibly faulting operation is first. Every later
        // component is independent and total. In particular this is
        // never a gather or a reordering of memory relative to writes.
        else if (!n && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                        m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD) &&
                 s.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                 s.mem.type==ZYDIS_MEMOP_TYPE_MEM && s.mem.index==ZYDIS_REGISTER_NONE &&
                 s.mem.base>=ZYDIS_REGISTER_RAX && s.mem.base<=ZYDIS_REGISTER_R15 &&
                 (s.mem.segment==ZYDIS_REGISTER_SS || s.mem.segment==ZYDIS_REGISTER_DS) &&
                 (m==ZYDIS_MNEMONIC_MOV ? d.size==s.size : s.size<d.size)) {
            const auto base=gpr_number(s.mem.base);
            if (base==dst || base<0 || base>=16) break;
            used|=1u<<base;
            term="["+name(s.mem.base)+display::hex_offset(s.mem.disp.value)+"]";
            if (m!=ZYDIS_MNEMONIC_MOV)
                term=(m==ZYDIS_MNEMONIC_MOVZX ? "u" : "i")+std::to_string(s.size)+"("+term+")";
        }
        else if (m==ZYDIS_MNEMONIC_XOR && s.type==ZYDIS_OPERAND_TYPE_REGISTER && d.reg.value==s.reg.value) {
            const auto op_ir=micro_op(image,code,row->rva,op);
            if (!op_ir || (op_ir.flags().written&op.live_flags_after) || op_ir.gpr(dst).zero!=UINT64_MAX) break;
            term="0";
        } else {
            const bool addr=m==ZYDIS_MNEMONIC_LEA && s.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                s.mem.type==ZYDIS_MEMOP_TYPE_AGEN && s.mem.base>=ZYDIS_REGISTER_RAX &&
                s.mem.base<=ZYDIS_REGISTER_R15;
            if (!addr && (m!=ZYDIS_MNEMONIC_MOV || s.type!=ZYDIS_OPERAND_TYPE_REGISTER || d.size!=s.size)) break;
            const auto r=addr ? s.mem.base : s.reg.value;
            const int src=gpr_number(r);
            if (src<0 || src>=16 || dst==src || (written&(1u<<src))) break;
            term=name(r);
            if (addr) {
                if (s.mem.index!=ZYDIS_REGISTER_NONE) {
                    const int idx=gpr_number(s.mem.index);
                    if (idx<0 || idx>=16 || idx==dst || !s.mem.scale || (written&(1u<<idx))) break;
                    term+="+"+name(s.mem.index);
                    if (s.mem.scale!=1) term+="*"+std::to_string(s.mem.scale);
                    used|=1u<<idx;
                }
                term+=display::hex_offset(s.mem.disp.value);
            }
            used|=1u<<src;
        }
        used|=1u<<dst;
        written|=1u<<dst;
        if (n) {lhs+=',';rhs+=',';}
        lhs+=name(d.reg.value);
        rhs+=term;
    }
    return n>=2 ? Spelling{n,lhs+"="+rhs+";"} : Spelling{};
}

Spelling vector_bank(const FunctionOp &first,auto get) {
    bool aligned=false;
    switch (first.ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVAPD: case ZYDIS_MNEMONIC_MOVDQA:
    case ZYDIS_MNEMONIC_VMOVAPS: case ZYDIS_MNEMONIC_VMOVAPD: case ZYDIS_MNEMONIC_VMOVDQA:
        aligned=true;break;
    case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVUPD: case ZYDIS_MNEMONIC_MOVDQU:
    case ZYDIS_MNEMONIC_VMOVUPS: case ZYDIS_MNEMONIC_VMOVUPD: case ZYDIS_MNEMONIC_VMOVDQU:
        break;
    default:return {};
    }
    const unsigned m=first.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0u : 1u;
    const auto &mem=first.ops[m];
    if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || (mem.size!=128 && mem.size!=256) ||
        mem.mem.base<ZYDIS_REGISTER_RAX || mem.mem.base>ZYDIS_REGISTER_R15) return {};
    const auto start=mem.mem.disp.value;
    std::int64_t step=mem.size/8;
    unsigned n=0,seen=0;
    std::string regs;
    for (;n<MoveGroup::memory_limit;++n) {
        const auto *row=get(n);
        if (!row || row->op->ins.mnemonic!=first.ins.mnemonic) break;
        const auto &op=*row->op;
        if (op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX) break;
        const auto &v=op.ops[m],&r=op.ops[1-m];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=mem.size || v.mem.base!=mem.mem.base ||
            v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.mem.index!=ZYDIS_REGISTER_NONE ||
            (v.mem.segment!=ZYDIS_REGISTER_SS && v.mem.segment!=ZYDIS_REGISTER_DS) ||
            r.type!=ZYDIS_OPERAND_TYPE_REGISTER || r.size!=v.size) break;
        if (n==1 && v.mem.disp.value<start) step=-step;
        if (v.mem.disp.value!=start+step*n) break;
        const auto id=unsigned(ZydisRegisterGetId(r.reg.value));
        if (id>=16 || (m && (seen&(1u<<id)))) break;
        seen|=1u<<id;
        if (n) regs+=',';
        regs+=name(r.reg.value);
    }
    if (n<2) return {};
    auto access=std::string(aligned ? "aligned" : "mem")+std::to_string(mem.size)+"["+name(mem.mem.base)+
        (start ? display::hex_offset(start) : "+$0")+".."+display::hex_offset(start+step*(n-1),false)+"]";
    if (m && first.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX) access="{"+access+"}";
    return {n,(m ? regs+"="+access : access+"="+regs)+";"};
}
}

void ordered_moves(const Image &image,const FunctionCode &code,FunctionBody &body) {
    const auto &rows=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    std::vector<BodyRow> result;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &head=rows[i];
        const auto get=[&](unsigned j)->const BodyRow * {
            if (!j) return &head;
            if (i+j>=rows.size()) return nullptr;
            const auto &row=rows[i+j],&prev=rows[i+j-1];
            if (row.indented!=head.indented || !simple(row,code) || row.op->incoming ||
                row.op->loop_head || row.op->guard_end || prev.rva+prev.op->ins.length!=row.rva ||
                body.ordered_inputs.contains(row.rva)) return nullptr;
            return &row;
        };
        if (i+1<rows.size() && simple(head,code) && !body.ordered_inputs.contains(head.rva)) {
            auto rendered=vector_bank(*head.op,get);
            if (!rendered.count) rendered=setup(image,code,get);
            const auto memory=[&](unsigned k) {
                const auto *row=get(k);
                return row && member(code,*row) ? row : nullptr;
            };
            const auto n=rendered.count ? rendered.count : memory_moves(*head.op,memory).count;
            if (n>=2) {
                if (result.empty()) {
                    result.reserve(rows.size());
                    result.insert(result.end(),rows.begin(),rows.begin()+i);
                }
                auto &row=result.emplace_back(head);
                row.count=static_cast<std::uint8_t>(n);
                row.compact_count=1;
                row.text.clear();
                if (rendered.count) {
                    row.kind=Kind::Expression;
                    row.text=std::move(rendered.text);
                } else row.kind=Kind::MoveList;
                i+=n-1;
                continue;
            }
        }
        if (!result.empty()) result.push_back(head);
    }
    if (!result.empty()) body.ordered_rows=std::move(result);
}
} // namespace dfa::native::ir
