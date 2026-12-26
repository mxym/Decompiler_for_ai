#include "native_integer_select.hpp"

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
constexpr auto prefixes=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                        ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
                        ZYDIS_ATTRIB_HAS_REPNE;

// INC and DEC produce exactly the signed comparison flags of the old
// value against -1 and 1 respectively. A sign test on the wrapped result
// would reverse the boundary at INT_MAX/INT_MIN. Keep the actual write
// and read memory just once, including for a reference count in a field.
std::string counted(const FunctionOp &op,ZydisMnemonic j,bool inverse) {
    const auto m=op.ins.mnemonic;
    if (op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
    const bool add=m==ZYDIS_MNEMONIC_ADD,sub=m==ZYDIS_MNEMONIC_SUB;
    bool down=m==ZYDIS_MNEMONIC_DEC;
    const auto &a=op.ops[0];
    if (add || sub) {
        if (op.ins.operand_count_visible!=2 || op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        const auto mask=~std::uint64_t{}>>(64-a.size);
        const auto value=op.ops[1].imm.value.u&mask;
        if (value!=1 && value!=mask) return {};
        down=(value==1)==sub;
    } else if ((!down && m!=ZYDIS_MNEMONIC_INC) || op.ins.operand_count_visible!=1) return {};
    const auto name=scalar_source(op,a);
    if (name.empty()) return {};
    const auto old=name+(down ? "--" : "++");
    const auto width=std::to_string(a.size);
    if (j==ZYDIS_MNEMONIC_JL || j==ZYDIS_MNEMONIC_JNL ||
        j==ZYDIS_MNEMONIC_JLE || j==ZYDIS_MNEMONIC_JNLE) {
        const bool less=(j==ZYDIS_MNEMONIC_JL || j==ZYDIS_MNEMONIC_JLE)!=inverse;
        const bool equal=(j==ZYDIS_MNEMONIC_JNL || j==ZYDIS_MNEMONIC_JLE)!=inverse;
        return "i"+width+"("+old+")"+(less ? " <" : " >")+(equal ? "= " : " ")+(down ? "1" : "-1");
    }
    // INC/DEC do not set CF. For ADD +/-1 the zero result is already
    // included in the carry case. SUB 1 has a distinct below-or-equal.
    if (!add && !sub) return {};
    const bool inclusive=j==ZYDIS_MNEMONIC_JBE || j==ZYDIS_MNEMONIC_JNBE;
    if (!inclusive && j!=ZYDIS_MNEMONIC_JB && j!=ZYDIS_MNEMONIC_JNB) return {};
    const bool carry=(j==ZYDIS_MNEMONIC_JB || j==ZYDIS_MNEMONIC_JBE)!=inverse;
    if (inclusive && sub) {
        if (!down) return {};
        return "u"+width+"("+old+")"+(carry ? " <= 1" : " > 1");
    }
    if (down) return old+(carry==sub ? " == 0" : " != 0");
    return "i"+width+"("+old+")"+(carry==add ? " == -1" : " != -1");
}

// PTEST is a bit test of the full integer vector. VTESTPS/PD test
// only the lane sign bits. KORTEST checks an OR at the encoded width,
// which can be narrower than the physical mask register.
std::string bit_mask(const FunctionOp &op,ZydisMnemonic j,bool inverse) {
    if (op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
    unsigned width=0;
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_PTEST: case ZYDIS_MNEMONIC_VPTEST: break;
    case ZYDIS_MNEMONIC_KORTESTB: width=8; break;
    case ZYDIS_MNEMONIC_KORTESTW: width=16; break;
    case ZYDIS_MNEMONIC_KORTESTD: width=32; break;
    case ZYDIS_MNEMONIC_KORTESTQ: width=64; break;
    default: return {};
    }
    const bool carry=j==ZYDIS_MNEMONIC_JB || j==ZYDIS_MNEMONIC_JNB;
    if (carry ? width!=0 : (j!=ZYDIS_MNEMONIC_JZ && j!=ZYDIS_MNEMONIC_JNZ)) return {};
    const bool clear=(j==ZYDIS_MNEMONIC_JZ || j==ZYDIS_MNEMONIC_JB)!=inverse;
    const auto a=op.ops[0].reg.value,b=op.ops[1].reg.value;
    std::string term=ZydisRegisterGetString(a);
    if (carry && a==b) return {};
    if (a!=b) {
        if (carry) term.insert(0,"~");
        term+=width ? " | " : " & ";
        term+=ZydisRegisterGetString(b);
    }
    if (width && width<64) term="u"+std::to_string(width)+"("+term+")";
    else if (a!=b) term="("+term+")";
    return term+(clear ? " == 0" : " != 0");
}

// A scheduled LEA can advance the iterator between a comparison and
// its consumer. Use the old iterator exactly once. A 32-bit iterator
// write cannot stand in for an update to a 64-bit address or vice versa.
std::string advancing(const FunctionOp &cmp,const FunctionOp &lea,ZydisMnemonic j,bool inverse) {
    const auto m=cmp.ins.mnemonic;
    if ((m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) || cmp.ins.operand_count_visible!=2 ||
        cmp.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || !comparison_supported(cmp,j) ||
        lea.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || lea.ins.operand_count_visible!=2 ||
        lea.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || lea.ins.address_width!=64 || lea.fixed_index)
        return {};
    const auto &dst=lea.ops[0],&addr=lea.ops[1];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || gpr_number(dst.reg.value)<0 ||
        addr.type!=ZYDIS_OPERAND_TYPE_MEMORY || addr.mem.index!=ZYDIS_REGISTER_NONE ||
        !addr.mem.disp.value) return {};
    const auto parent=enclosing64(dst.reg.value);
    if (parent==ZYDIS_REGISTER_RSP || addr.mem.base!=parent) return {};
    const std::string name=ZydisRegisterGetString(dst.reg.value);
    const auto delta=addr.mem.disp.value;
    const bool unit=delta==1 || delta==-1;
    const auto step=delta>0 ? "++" : "--";
    auto update=name+step;
    const auto &a=cmp.ops[0],&b=cmp.ops[1];
    std::optional<std::uint64_t> value;
    if (b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) value=b.imm.value.u&(~std::uint64_t{}>>(64-a.size));
    unsigned uses=0;
    const auto term=[&](const ZydisDecodedOperand &v)->std::string {
        auto text=scalar_source(cmp,v);
        if (text.empty()) return {};
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (enclosing64(v.reg.value)!=parent) return text;
            if (v.reg.value!=dst.reg.value || !unit) return {};
            ++uses;
            return update;
        }
        // A walk may test [old] or [old + stride] before advancing. For
        // an indexed load the displacement must include the scale. Never
        // move an unrelated load across a register update.
        if (dst.size!=64) return {};
        const auto &mem=v.mem;
        const bool indexed=mem.index==parent && mem.base!=parent;
        if (!indexed && (mem.base!=parent || mem.index!=ZYDIS_REGISTER_NONE)) return {};
        const auto scale=indexed ? mem.scale : 1;
        if (mem.disp.value==delta*scale) {
            if (unit) update=step+name;
            else {
                const auto magnitude=delta<0 ? 0-static_cast<std::uint64_t>(delta) : static_cast<std::uint64_t>(delta);
                update=name+(delta>0 ? "+=" : "-=")+(magnitude<1000 ? std::to_string(magnitude) : "0x"+hex_rva(magnitude));
            }
        } else if (mem.disp.value || !unit) return {};
        ++uses;
        auto address=update;
        if (indexed) {
            address=std::string(ZydisRegisterGetString(mem.base))+"+("+address+")";
            if (scale>1) address+="*"+std::to_string(scale);
        }
        const bool implied=a.type==ZYDIS_OPERAND_TYPE_REGISTER || b.type==ZYDIS_OPERAND_TYPE_REGISTER;
        return (implied ? "" : "mem"+std::to_string(v.size))+"["+address+"]";
    };
    auto left=term(a);
    const bool self=m==ZYDIS_MNEMONIC_TEST && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    b.type==a.type && a.reg.value==b.reg.value;
    auto right=self ? left : value ? (*value<1000 ? std::to_string(*value) : "0x"+hex_rva(*value)) : term(b);
    if (uses!=1 || left.empty() || right.empty()) return {};
    auto condition=comparison_condition(m,j,a.size,std::move(left),std::move(right),value,inverse);
    if (!condition) return {};
    const auto pos=condition->find(update);
    if (pos==std::string::npos || condition->find(update,pos+update.size())!=std::string::npos) return {};
    return std::move(*condition);
}

bool ordinary(const FunctionCode &code,const BodyRow &row) {
    if (!row.op || row.saved_input || row.preview_input || row.late_preview || row.projected_calls ||
        row.count!=1 || row.compact_count!=1 || code.transfers.contains(row.rva)) return false;
    const auto &op=*row.op;
    return !op.folded && !op.no_return && !op.names && !op.non_branch_entry && !op.remote_label &&
        !op.object_inputs[0] && !op.object_inputs[1] && !(op.ins.attributes&prefixes);
}
}

std::optional<BodyRow> compact_flag_branch(const Image &image,const FunctionCode &code,FunctionBody &body,
                                           const BodyRow &first,const BodyRow &test,const BodyRow *step,
                                           bool single_loop) {
    if ((first.kind!=Kind::Assembly && first.kind!=Kind::ShortAssembly) ||
        (test.kind!=Kind::Condition && test.kind!=Kind::ShortAssembly) ||
        !ordinary(code,first) || !ordinary(code,test) || test.compact_label || first.compact_exit() ||
        first.region!=RegionForm::None || test.region==RegionForm::While || test.region==RegionForm::WhileTaken ||
        test.region==RegionForm::ElseIf) return {};
    const auto &writer=*first.op,&jump=*test.op;
    auto pc=first.rva+writer.ins.length;
    if (step) {
        if (step->kind!=Kind::Statement || step->rva!=pc || !ordinary(code,*step) || step->compact_exit() ||
            step->indented!=first.indented || step->region!=RegionForm::None || step->compact_label ||
            step->op->incoming || step->op->loop_head || step->op->ins.mnemonic!=ZYDIS_MNEMONIC_LEA) return {};
        pc+=step->op->ins.length;
    }
    if (pc!=test.rva || !jump.direct || !jump.destination ||
        jump.incoming || jump.loop_head || jump.live_flags_after || jump.comparisons || jump.compare_back ||
        jump.tests_result || jump.pair!=FunctionOp::Single || jump.exit_import ||
        jump.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) return {};
    const auto region=test.region;
    const bool latch=(jump.loop_latch && region==RegionForm::None) ||
                     region==RegionForm::Latch || region==RegionForm::LatchUnless;
    if (first.indented!=test.indented+unsigned(latch) ||
        (latch && !single_loop && (first.compact_label || writer.incoming || writer.loop_head))) return {};
    const bool inverse=(jump.guard && region==RegionForm::None) || region==RegionForm::If ||
                       region==RegionForm::BreakUnless || region==RegionForm::LatchUnless;
    const auto j=jump.ins.mnemonic;
    auto predicate=step ? advancing(writer,*step->op,j,inverse) : counted(writer,j,inverse);
    // Keep a direct short opcode pair when spelling out its update,
    // signed cast and explicit transfer would cost more than the pair.
    if (!step && !predicate.empty() && test.short_assembly()) return {};
    if (!step && predicate.empty()) predicate=bit_mask(writer,j,inverse);
    if (predicate.empty()) return {};
    if (single_loop) {
        if (!latch || inverse) return {};
        return BodyRow{.rva=first.rva,.kind=Kind::Text,.indented=test.indented,.op=nullptr,
                       .text="while ("+predicate+") {}"};
    }
    // A focused CALL can add inputs or its result receiver later. Keep
    // its original row, even when layout projected it onto a guard.
    if (test.has_action()) {
        const auto &action=body.compact_at(test.inline_action-1);
        // Layout can attach a local exit as an action instead of a
        // region. Its destination is already fixed by the graph.
        const bool local=action.kind==Kind::Text && !action.op && !action.projected_calls &&
            !action.saved_input && !action.preview_input && !action.late_preview &&
            (action.text=="break" || action.text=="continue" || action.text=="ret" ||
             action.text.starts_with("goto L"));
        if (action.compact_exit() || action.compact_label ||
            (!local && (action.kind!=Kind::Statement || !ordinary(code,action) ||
                        action.op->ins.meta.category==ZYDIS_CATEGORY_CALL))) return {};
    }
    if (jump.inline_guard) {
        const auto it=code.ops.find(test.rva+jump.ins.length);
        if (it==code.ops.end() || it->second.ins.meta.category==ZYDIS_CATEGORY_CALL ||
            code.transfers.contains(it->first)) return {};
    }
    // Preserve the layout's exact transfer, body, exit or latch. Replace
    // only a matching predicate generated for the same branch direction.
    auto gate=test;
    gate.structure(region);
    gate.text.clear();
    const std::string prefix=latch ? "} while (" : "if (";
    auto text=compact_operation(image,code,body,gate);
    const auto old=branch_expression(image,code,gate,!inverse,nullptr);
    if (old.empty() || !text.starts_with(prefix+old+")")) return {};
    text.replace(prefix.size(),old.size(),predicate);
    if (first.compact_label) text.insert(0,"L"+hex_rva(first.rva)+": ");
    const auto form=!test.has_action() && (region==RegionForm::If || region==RegionForm::Taken ||
        (region==RegionForm::None && jump.guard && !jump.inline_guard)) ? RegionForm::If : RegionForm::None;
    return BodyRow{.rva=first.rva,.kind=Kind::Text,.indented=test.indented,.region=form,
                   .op=nullptr,.text=std::move(text)};
}
}
