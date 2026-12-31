#include "value_runs.hpp"
#include "move_groups.hpp"
#include "../display/native_display.hpp"
#include "../native_micro_ir.hpp"

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;
using Reg=ZydisRegister;

bool word(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.size==32 || v.size==64) &&
           gpr_number(v.reg.value)>=0 && gpr_number(v.reg.value)<16 && gpr_number(v.reg.value)!=4;
}
bool normal(const FunctionOp &op) {
    constexpr auto deny=ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_REP|
                        ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_BND;
    return op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && op.ins.address_width==64 &&
           !(op.ins.attributes&deny) && !op.names && !op.object_inputs[0] && !op.object_inputs[1] &&
           !op.fixed_index && !op.folded && !op.non_branch_entry && !op.indirect_entry &&
           !op.guard && !op.inline_guard && !op.loop_latch && !micro::opaque(op.ins);
}
bool simple(const FunctionCode &code,const FunctionBody &body,const BodyRow &r) {
    return r.kind==Kind::Statement && r.op && r.count==1 && r.op->ins.operand_count_visible==2 &&
           !r.result_bits && !r.compact_exit() && !r.saved_input && !r.preview_input && !r.late_preview &&
           !r.source_rows && !r.projected_calls && r.region==RegionForm::None &&
           normal(*r.op) && !code.transfers.contains(r.rva) && !body.ordered_inputs.contains(r.rva);
}
const char *binary(ZydisMnemonic m) {
    switch (m) {
        case ZYDIS_MNEMONIC_ADD:return "+";
        case ZYDIS_MNEMONIC_SUB:return "-";
        case ZYDIS_MNEMONIC_AND:return "&";
        case ZYDIS_MNEMONIC_OR:return "|";
        case ZYDIS_MNEMONIC_XOR:return "^";
        default:return nullptr;
    }
}
struct Values {
    const Image &image;
    const FunctionCode &code;
    const FunctionBody &body;
    StatementText render;
    std::string pair(const BodyRow &a,const BodyRow &b) {
        if (!simple(code,body,a) || !simple(code,body,b) || a.indented!=b.indented ||
            b.op->incoming || b.op->guard_end || b.op->loop_head || a.rva+a.op->ins.length!=b.rva ||
            code.intersects_dispatch(a.rva,std::uint64_t(b.rva)+b.op->ins.length)) return {};
        const auto &first=*a.op,&last=*b.op;
        const auto &tmp=first.ops[0],&src=first.ops[1],&dst=last.ops[0],&rhs=last.ops[1];
        const bool addr=first.ins.mnemonic==ZYDIS_MNEMONIC_LEA && tmp.size==64;
        if ((!addr && first.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) || !word(tmp) || tmp.size!=src.size ||
            !(word(src) || src.type==ZYDIS_OPERAND_TYPE_MEMORY) ||
            (word(src) && tmp.reg.value==src.reg.value) ||
            !display::operand_preview(image,a.rva,first).empty() ||
            !display::operand_preview(image,b.rva,last).empty()) return {};
        const auto m=last.ins.mnemonic;
        const auto sign=binary(m);
        if (!sign && m!=ZYDIS_MNEMONIC_MOV) return {};
        if (dst.size!=tmp.size || rhs.size!=tmp.size) return {};
        const bool into=word(dst) && dst.reg.value==tmp.reg.value;
        const bool from=word(rhs) && rhs.reg.value==tmp.reg.value;
        const auto name=std::string(ZydisRegisterGetString(tmp.reg.value));
        const auto assign=render(image,a.rva,first,true,false,true);
        if (!assign.starts_with(name+"=") || assign.find_first_of(";\n")!=assign.npos) return {};
        const auto value=assign.substr(name.size()+1);
        // A store can fault. Keep the assignment to its physical input,
        // and never fold the temporary into its own address computation.
        if (!sign && from && dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            dst.mem.base>=ZYDIS_REGISTER_RAX && dst.mem.base<=ZYDIS_REGISTER_R15 &&
            dst.mem.index==ZYDIS_REGISTER_NONE && dst.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
            gpr_number(dst.mem.base)!=gpr_number(tmp.reg.value)) {
            return "["+std::string(ZydisRegisterGetString(dst.mem.base))+
                   display::hex_offset(dst.mem.disp.value)+"]="+assign+";";
        }
        if (addr) return {};
        // The second instruction cannot fault. A destination equal to
        // the source register is evaluated before its own write.
        if (sign && into && word(rhs) && !from) {
            const auto arg=std::string(ZydisRegisterGetString(rhs.reg.value));
            const auto ir=micro_op(image,code,b.rva,last);
            if (!ir || ir.flags().read) return {};
            if (last.live_flags_after&ir.flags().written)
                return name+",flags="+ZydisMnemonicGetString(m)+"("+value+","+arg+");";
            return name+"="+value+sign+arg+";";
        }
        if (from && word(dst) && !into && (!word(src) || dst.reg.value!=src.reg.value)) {
            const auto out=std::string(ZydisRegisterGetString(dst.reg.value));
            const bool dead=!code.cfg_eh && code.partial.empty() &&
                replaced_before_read(image,code,b.rva+last.ins.length,gpr_number(tmp.reg.value));
            // A live register-to-register move stays separate. Chaining
            // assignments is useful only to keep a single explicit load.
            if (!dead && (!sign || word(src))) return {};
            if (!sign) return out+"="+(dead ? value : assign)+";";
            const auto ir=micro_op(image,code,b.rva,last);
            if (!ir || ir.flags().read || (last.live_flags_after&ir.flags().written)) return {};
            return out+sign+"="+(dead ? value : "("+assign+")")+";";
        }
        if (m!=ZYDIS_MNEMONIC_MOV || tmp.size!=64 || !word(dst) ||
            rhs.type!=ZYDIS_OPERAND_TYPE_MEMORY || rhs.mem.base!=tmp.reg.value ||
            rhs.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return {};
        // Preserve a self-based pointer read as its own row unless the
        // same physical destination is explicitly overwritten.
        if (!into && (word(src) || src.mem.base==tmp.reg.value || src.mem.index==tmp.reg.value)) return {};
        std::string index;
        if (rhs.mem.index!=ZYDIS_REGISTER_NONE) {
            if (rhs.mem.index==tmp.reg.value || rhs.mem.index<ZYDIS_REGISTER_RAX ||
                rhs.mem.index>ZYDIS_REGISTER_R15 || !rhs.mem.scale) return {};
            index="+"+std::string(ZydisRegisterGetString(rhs.mem.index));
            if (rhs.mem.scale!=1) index+="*"+std::to_string(rhs.mem.scale);
        }
        // Keep the intermediate assignment even for a same-register
        // chain. If the outer access faults, the inner result is live.
        return std::string(ZydisRegisterGetString(dst.reg.value))+"=[("+assign+")"+index+
               display::hex_offset(rhs.mem.disp.value)+"];";
    }
};
}

void value_runs(const Image &im,const FunctionCode &code,FunctionBody &body,StatementText render) {
    if (im.legacy_text || im.project || im.is_macho() || code.overlap || code.windowed ||
        code.fragment || !code.local_branches_known()) return;
    const bool eligible=code.local_dispatch_closed() && code.jumps.empty() &&
        !code.apx && !code.resume_rva && code.ops.size()<=RunBudget::instructions;
    // Prove dead assignments before the presentation groups independent
    // moves. An unrelated register move must not block a def-use proof.
    if (eligible) eliminate_values(im,code,body,render);
    ordered_moves(im,code,body);
    if (!eligible) return;
    const auto &rows=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    Values pass{im,code,body,render};
    std::vector<BodyRow> out;
    for (std::size_t i=0;i<rows.size();++i) {
        if (i+1<rows.size()) {
            auto text=pass.pair(rows[i],rows[i+1]);
            if (!text.empty()) {
                if (out.empty()) {
                    out.reserve(rows.size());
                    out.insert(out.end(),rows.begin(),rows.begin()+i);
                }
                auto &r=out.emplace_back(rows[i++]);
                r.kind=Kind::Expression;
                r.count=2;
                r.compact_count=1;
                r.text=std::move(text);
                continue;
            }
        }
        if (!out.empty()) out.push_back(rows[i]);
    }
    if (!out.empty()) body.ordered_rows=std::move(out);
}
} // namespace dfa::native::ir
