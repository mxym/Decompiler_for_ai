#include "local_expressions.hpp"
#include "../display/native_display.hpp"
#include "move_groups.hpp"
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

}

// A single use is insufficient. The whole physical register must be
// replaced without an intervening observable use, even of a narrower alias.
// Only total, non-faulting integer operations can separate the use and kill.
bool replaced_before_read(const Image &image,const FunctionCode &code,std::uint32_t ip,unsigned temp) {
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

namespace {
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
        !replaced_before_read(image,code,use.rva+use.op->ins.length,id)) return {};
    return std::string(ZydisRegisterGetString(dst.reg.value))+symbol(use.op->ins.mnemonic)+
           "="+ZydisRegisterGetString(src.reg.value)+";";
}
}

// Keep the actual flag assignment in the init-statement of the
// branch. No repeated loads or regenerated register comparisons. A
// branch reachable without its writer must remain a separate row.
static bool pair_flags(const Image &image,const FunctionCode &code,const BodyRow &a,const BodyRow &b) {
    constexpr auto exclude=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
        ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BND;
    if (a.kind!=Kind::ShortAssembly || !a.op || !b.op ||
        (b.kind!=Kind::Condition && b.kind!=Kind::ShortAssembly) || a.count!=1 || b.count!=1 ||
        a.compact_exit() || b.compact_exit() || a.region!=RegionForm::None ||
        (b.region!=RegionForm::None && b.region!=RegionForm::If && b.region!=RegionForm::Taken) ||
        a.indented!=b.indented || a.source_rows || b.source_rows || a.preview_input || b.preview_input ||
        a.late_preview || b.late_preview || a.saved_input || b.saved_input || b.has_action()) return false;
    const auto &cmp=*a.op,&branch=*b.op;
    if ((cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
        !cmp.ins.cpu_flags || cmp.ins.operand_count_visible!=2 || cmp.names || cmp.folded ||
        ((cmp.ins.attributes|branch.ins.attributes)&exclude) || branch.names || cmp.guard_end ||
        cmp.indirect_entry || cmp.incoming || cmp.non_branch_entry || cmp.loop_head ||
        a.rva+cmp.ins.length!=b.rva || !branch.direct || branch.ins.meta.category!=ZYDIS_CATEGORY_COND_BR ||
        branch.incoming || branch.indirect_entry || branch.non_branch_entry || branch.comparisons ||
        branch.compare_back || branch.pair!=FunctionOp::Single || branch.guard_end ||
        branch.loop_head || branch.loop_latch || branch.inline_guard || branch.folded ||
        code.transfers.contains(a.rva) || code.transfers.contains(b.rva) ||
        code.intersects_dispatch(a.rva,std::uint64_t(b.rva)+branch.ins.length)) return false;
    return display::operand_preview(image,a.rva,cmp).empty();
}

// A live load on the first arm of a short-circuit expression cannot
// disappear. The existing LoadedCondition renderer can keep the exact
// assignment inside a self TEST or a CMP with one exact register use.
static bool assigned_test(const Image &image,const FunctionCode &code,const BodyRow &a,const BodyRow &b) {
    if (a.kind!=Kind::Statement || b.kind!=Kind::Condition || !a.op || !b.op ||
        a.count!=1 || b.count!=1 || a.source_rows || b.source_rows ||
        a.indented!=b.indented || a.region!=RegionForm::None ||
        (b.region!=RegionForm::None && b.region!=RegionForm::If && b.region!=RegionForm::Taken) ||
        a.compact_exit() || b.compact_exit() || a.saved_input || b.saved_input || b.has_action() ||
        a.preview_input || b.preview_input || a.late_preview || b.late_preview ||
        a.projected_calls || b.projected_calls) return false;
    const auto &load=*a.op,&branch=*b.op;
    if (load.ins.operand_count_visible!=2 || load.ins.address_width!=64 ||
        load.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || !reg(load.ops[0]) ||
        (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && load.ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
         load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD &&
         load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX) || load.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        load.names || load.object_inputs[0] || load.object_inputs[1] || load.fixed_index ||
        load.folded || load.inline_guard || load.guard_end || load.loop_head ||
        !branch.comparisons || branch.pair!=FunctionOp::Single || branch.compare_back ||
        branch.loop_head || branch.loop_latch || branch.inline_guard || branch.folded ||
        a.rva+load.ins.length!=b.rva || code.transfers.contains(a.rva) ||
        code.intersects_dispatch(a.rva,std::uint64_t(b.rva)+1)) return false;
    const auto cmp=code.ops.find(b.rva);
    if (cmp==code.ops.end() || std::next(cmp)==code.ops.end()) return false;
    const auto &test=cmp->second,&jump=std::next(cmp)->second;
    constexpr auto exclude=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
        ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BND;
    if (test.incoming || test.non_branch_entry || test.indirect_entry || test.loop_head || test.guard_end ||
        test.names || jump.incoming || jump.indirect_entry || jump.non_branch_entry ||
        ((test.ins.attributes|load.ins.attributes|jump.ins.attributes)&exclude) ||
        test.ins.operand_count_visible!=2 || test.object_inputs[0] || test.object_inputs[1] ||
        !display::operand_preview(image,a.rva,load).empty()) return false;
    const auto equality=jump.ins.mnemonic==ZYDIS_MNEMONIC_JZ || jump.ins.mnemonic==ZYDIS_MNEMONIC_JNZ;
    const auto &lhs=test.ops[0],&rhs=test.ops[1];
    const auto id=load.ops[0].reg.value;
    if (test.ins.mnemonic==ZYDIS_MNEMONIC_TEST)
        return equality && reg(lhs) && reg(rhs) && lhs.reg.value==id && rhs.reg.value==id;
    if (test.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || !reg(lhs) ||
        (!reg(rhs) && rhs.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
        (reg(rhs) && lhs.reg.value==rhs.reg.value) ||
        (lhs.reg.value!=id && (!reg(rhs) || rhs.reg.value!=id)) ||
        !display::operand_preview(image,b.rva,test).empty()) return false;
    switch (jump.ins.mnemonic) {
    case ZYDIS_MNEMONIC_JB: case ZYDIS_MNEMONIC_JNB: case ZYDIS_MNEMONIC_JBE:
    case ZYDIS_MNEMONIC_JNBE: case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JNL:
    case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JNLE: return true;
    default:return equality;
    }
}

void ordered_expressions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.legacy_text || image.project || code.overlap || code.fragment || code.windowed ||
        !code.local_branches_known()) return;
    // Never mutate the compact layout or its source links. Allocate an
    // ordered view lazily only when we have a complete substitution.
    const auto &input=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    const bool extended=!image.is_macho();
    std::vector<BodyRow> out;
    for (std::size_t i=0;i<input.size();++i) {
        if (i+1<input.size()) {
            const bool assign=extended && assigned_test(image,code,input[i],input[i+1]);
            if (assign || (extended && pair_flags(image,code,input[i],input[i+1]))) {
                if (out.empty()) {
                    out.reserve(input.size());
                    out.insert(out.end(),input.begin(),input.begin()+i);
                }
                auto &row=out.emplace_back(input[i+1]);
                row.kind=assign ? Kind::LoadedCondition : Kind::FlagCondition;
                row.keep_effect=true;
                row.count=assign ? 1 : 2;
                row.rva=input[i++].rva;
                row.text.clear();
                continue;
            }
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
    if (!extended) return;
    if (code.partial.empty()) {
        linear_expressions(image,code,body);
        path_expressions(image,code,body);
    }
    ordered_moves(image,code,body);
}
}
