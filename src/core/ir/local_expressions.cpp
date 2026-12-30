#include "local_expressions.hpp"
#include "native_function.hpp"
#include "native_micro_ir.hpp"

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;

bool reg(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.size==32 || v.size==64) &&
           gpr_number(v.reg.value)>=0 && enclosing64(v.reg.value)!=ZYDIS_REGISTER_RSP;
}

const char *symbol(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: return "";
    case ZYDIS_MNEMONIC_ADD: return "+";
    case ZYDIS_MNEMONIC_SUB: return "-";
    case ZYDIS_MNEMONIC_AND: return "&";
    case ZYDIS_MNEMONIC_OR: return "|";
    case ZYDIS_MNEMONIC_XOR: return "^";
    default: return nullptr;
    }
}

bool plain(const FunctionCode &code,std::uint32_t ip,const FunctionOp &op) {
    const auto &ins=op.ins;
    constexpr auto exclude=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
        ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BND;
    return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !(ins.attributes&exclude) &&
        !micro::opaque(ins) && !op.incoming && !op.guard && !op.guard_end && !op.loop_head &&
        !op.non_branch_entry && !op.indirect_entry && !op.names && !op.folded &&
        !op.object_inputs[0] && !op.object_inputs[1] && !code.transfers.contains(ip) &&
        ins.operand_count_visible==2 && symbol(ins.mnemonic) && reg(op.ops[0]) &&
        (reg(op.ops[1]) || op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE);
}

// A single use is insufficient. The whole physical register must be
// replaced without an intervening observable use, even of a narrower alias.
// Only total, non-faulting integer operations can separate the use and kill.
bool replaced(const Image &image,const FunctionCode &code,std::uint32_t ip,unsigned temp) {
    auto it=code.ops.find(ip);
    for (unsigned n=0;n<replacement_window && it!=code.ops.end() && it->first==ip;++n,++it) {
        const auto &op=it->second;
        if (!plain(code,ip,op)) return false;
        const auto instruction=micro_op(image,code,ip,op);
        if (!instruction) return false;
        const auto access=instruction.gpr(temp);
        if (access.read) return false;
        if (access.written) return access.replaced==UINT64_MAX;
        ip+=op.ins.length;
    }
    return false;
}

bool eligible(const FunctionCode &code,const BodyRow &row) {
    return row.kind==Kind::Statement && row.op && row.count==1 &&
        !row.compact_exit() && row.region==RegionForm::None && !row.result_bits &&
        !row.source_rows && !row.saved_input && !row.projected_calls && !row.preview_input &&
        !row.late_preview && plain(code,row.rva,*row.op);
}

std::string substitute(const Image &image,const FunctionCode &code,const BodyRow &seed,const BodyRow &use) {
    if (!eligible(code,seed) || seed.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        seed.rva+seed.op->ins.length!=use.rva || seed.indented!=use.indented || !eligible(code,use)) return {};
    const auto &temp=seed.op->ops[0],&src=seed.op->ops[1],&dst=use.op->ops[0],&rhs=use.op->ops[1];
    if (!reg(src) || !reg(rhs)) return {};
    // An overwritten copy has no surviving definition. A self-write to
    // a 32-bit register, however, consumes its low half to clear the high.
    if (use.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && temp.reg.value==dst.reg.value &&
        gpr_number(rhs.reg.value)!=gpr_number(temp.reg.value)) {
        const auto kill=micro_op(image,code,use.rva,*use.op);
        if (kill && kill.gpr(gpr_number(temp.reg.value)).replaced==UINT64_MAX)
            return std::string(ZydisRegisterGetString(dst.reg.value))+"="+ZydisRegisterGetString(rhs.reg.value)+";";
        return {};
    }
    if (temp.reg.value!=rhs.reg.value || temp.reg.value==dst.reg.value ||
        temp.size!=dst.size || src.reg.value==temp.reg.value || src.reg.value==dst.reg.value) return {};
    const auto id=static_cast<unsigned>(gpr_number(temp.reg.value));
    const auto def=micro_op(image,code,seed.rva,*seed.op);
    const auto read=micro_op(image,code,use.rva,*use.op);
    if (!def || !read || def.gpr(id).replaced!=UINT64_MAX || !read.gpr(id).read ||
        (use.op->live_flags_after&read.flags().written) ||
        !replaced(image,code,use.rva+use.op->ins.length,id)) return {};
    return std::string(ZydisRegisterGetString(dst.reg.value))+symbol(use.op->ins.mnemonic)+
           "="+ZydisRegisterGetString(src.reg.value)+";";
}
}

void ordered_expressions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.legacy_text || image.project || code.overlap || code.fragment || code.windowed ||
        !code.partial.empty() || !code.local_branches_known()) return;
    // Never mutate the compact layout or its source links. Allocate an
    // ordered view lazily only when we have a complete substitution.
    const auto &input=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    std::vector<BodyRow> out;
    for (std::size_t i=0;i<input.size();++i) {
        if (i+1<input.size()) {
            auto text=substitute(image,code,input[i],input[i+1]);
            if (!text.empty()) {
                if (out.empty()) {
                    out.reserve(input.size());
                    out.insert(out.end(),input.begin(),input.begin()+i);
                }
                auto row=input[i++];
                row.kind=Kind::Expression;
                row.count=2;
                row.compact_count=1;
                row.text=std::move(text);
                out.push_back(std::move(row));
                continue;
            }
        }
        if (!out.empty()) out.push_back(input[i]);
    }
    if (!out.empty()) body.ordered_rows=std::move(out);
}
}
