#include "vector_display.hpp"

#include "native_function.hpp"
#include <string_view>
#include <utility>

namespace dfa::native::display {
namespace {

enum class Form { None, ClearUpper, ScalarMove, Move, AlignedMove, Logic, Compare, Mask, Shuffle, Unpack, Packed, Scalar, Sqrt, Broadcast };

struct Operation {
    Form form=Form::None;
    std::string_view name{};
    unsigned bits=0;
};

Operation operation(ZydisMnemonic mnemonic) {
    using F=Form;
    switch (mnemonic) {
    case ZYDIS_MNEMONIC_VZEROUPPER: return {F::ClearUpper};
    case ZYDIS_MNEMONIC_VMOVSS: return {F::ScalarMove,"movss",32};
    case ZYDIS_MNEMONIC_VMOVSD: return {F::ScalarMove,"movsd",64};
    case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVUPD: case ZYDIS_MNEMONIC_MOVDQU:
    case ZYDIS_MNEMONIC_VMOVUPS: case ZYDIS_MNEMONIC_VMOVUPD: case ZYDIS_MNEMONIC_VMOVDQU:
        return {F::Move};
    case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVAPD: case ZYDIS_MNEMONIC_MOVDQA:
    case ZYDIS_MNEMONIC_VMOVAPS: case ZYDIS_MNEMONIC_VMOVAPD: case ZYDIS_MNEMONIC_VMOVDQA:
        return {F::AlignedMove};
    case ZYDIS_MNEMONIC_PXOR: case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_XORPD:
    case ZYDIS_MNEMONIC_VPXOR: case ZYDIS_MNEMONIC_VXORPS: case ZYDIS_MNEMONIC_VXORPD:
        return {F::Logic,"^"};
    case ZYDIS_MNEMONIC_PAND: case ZYDIS_MNEMONIC_ANDPS: case ZYDIS_MNEMONIC_ANDPD:
    case ZYDIS_MNEMONIC_VPAND: case ZYDIS_MNEMONIC_VANDPS: case ZYDIS_MNEMONIC_VANDPD:
        return {F::Logic,"&"};
    case ZYDIS_MNEMONIC_POR: case ZYDIS_MNEMONIC_ORPS: case ZYDIS_MNEMONIC_ORPD:
    case ZYDIS_MNEMONIC_VPOR: case ZYDIS_MNEMONIC_VORPS: case ZYDIS_MNEMONIC_VORPD:
        return {F::Logic,"|"};
    case ZYDIS_MNEMONIC_PCMPEQB: case ZYDIS_MNEMONIC_VPCMPEQB: return {F::Compare,"eq8"};
    case ZYDIS_MNEMONIC_PCMPEQW: case ZYDIS_MNEMONIC_VPCMPEQW: return {F::Compare,"eq16"};
    case ZYDIS_MNEMONIC_PCMPEQD: case ZYDIS_MNEMONIC_VPCMPEQD: return {F::Compare,"eq32"};
    case ZYDIS_MNEMONIC_PCMPEQQ: case ZYDIS_MNEMONIC_VPCMPEQQ: return {F::Compare,"eq64"};
    case ZYDIS_MNEMONIC_PMOVMSKB: case ZYDIS_MNEMONIC_VPMOVMSKB: return {F::Mask,"msb8"};
    case ZYDIS_MNEMONIC_PSHUFD: case ZYDIS_MNEMONIC_VPSHUFD: return {F::Shuffle};
    case ZYDIS_MNEMONIC_PUNPCKLBW: case ZYDIS_MNEMONIC_VPUNPCKLBW: return {F::Unpack,"ziplo8"};
    case ZYDIS_MNEMONIC_PUNPCKHBW: case ZYDIS_MNEMONIC_VPUNPCKHBW: return {F::Unpack,"ziphi8"};
    case ZYDIS_MNEMONIC_PUNPCKLWD: case ZYDIS_MNEMONIC_VPUNPCKLWD: return {F::Unpack,"ziplo16"};
    case ZYDIS_MNEMONIC_PUNPCKHWD: case ZYDIS_MNEMONIC_VPUNPCKHWD: return {F::Unpack,"ziphi16"};
    case ZYDIS_MNEMONIC_PUNPCKLDQ: case ZYDIS_MNEMONIC_VPUNPCKLDQ: return {F::Unpack,"ziplo32"};
    case ZYDIS_MNEMONIC_PUNPCKHDQ: case ZYDIS_MNEMONIC_VPUNPCKHDQ: return {F::Unpack,"ziphi32"};
    case ZYDIS_MNEMONIC_PUNPCKLQDQ: case ZYDIS_MNEMONIC_VPUNPCKLQDQ: return {F::Unpack,"ziplo64"};
    case ZYDIS_MNEMONIC_PUNPCKHQDQ: case ZYDIS_MNEMONIC_VPUNPCKHQDQ: return {F::Unpack,"ziphi64"};
    case ZYDIS_MNEMONIC_VADDPS: return {F::Packed,"addps"};
    case ZYDIS_MNEMONIC_VADDPD: return {F::Packed,"addpd"};
    case ZYDIS_MNEMONIC_VSUBPS: return {F::Packed,"subps"};
    case ZYDIS_MNEMONIC_VSUBPD: return {F::Packed,"subpd"};
    case ZYDIS_MNEMONIC_VMULPS: return {F::Packed,"mulps"};
    case ZYDIS_MNEMONIC_VMULPD: return {F::Packed,"mulpd"};
    case ZYDIS_MNEMONIC_VDIVPS: return {F::Packed,"divps"};
    case ZYDIS_MNEMONIC_VDIVPD: return {F::Packed,"divpd"};
    case ZYDIS_MNEMONIC_VMAXPS: return {F::Packed,"maxps"};
    case ZYDIS_MNEMONIC_VMAXPD: return {F::Packed,"maxpd"};
    case ZYDIS_MNEMONIC_VMINPS: return {F::Packed,"minps"};
    case ZYDIS_MNEMONIC_VMINPD: return {F::Packed,"minpd"};
    case ZYDIS_MNEMONIC_VSQRTPS: return {F::Sqrt,"sqrtps"};
    case ZYDIS_MNEMONIC_VSQRTPD: return {F::Sqrt,"sqrtpd"};
    case ZYDIS_MNEMONIC_VADDSS: return {F::Scalar,"addss",32};
    case ZYDIS_MNEMONIC_VADDSD: return {F::Scalar,"addsd",64};
    case ZYDIS_MNEMONIC_VSUBSS: return {F::Scalar,"subss",32};
    case ZYDIS_MNEMONIC_VSUBSD: return {F::Scalar,"subsd",64};
    case ZYDIS_MNEMONIC_VMULSS: return {F::Scalar,"mulss",32};
    case ZYDIS_MNEMONIC_VMULSD: return {F::Scalar,"mulsd",64};
    case ZYDIS_MNEMONIC_VDIVSS: return {F::Scalar,"divss",32};
    case ZYDIS_MNEMONIC_VDIVSD: return {F::Scalar,"divsd",64};
    case ZYDIS_MNEMONIC_VBROADCASTSS: return {F::Broadcast,"splat",32};
    case ZYDIS_MNEMONIC_VBROADCASTSD: return {F::Broadcast,"splat",64};
    default: return {};
    }
}

unsigned vector_width(const ZydisDecodedOperand &operand) {
    if (operand.type!=ZYDIS_OPERAND_TYPE_REGISTER) return 0;
    switch (ZydisRegisterGetClass(operand.reg.value)) {
    case ZYDIS_REGCLASS_XMM: return 128;
    case ZYDIS_REGCLASS_YMM: return 256;
    default: return 0;
    }
}


Operation liftable_operation(const FunctionOp &op) {
    const auto &ins=op.ins;
    const bool vex=ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX;
    constexpr auto special=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
                           ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                           ZYDIS_ATTRIB_HAS_SEGMENT;
    const auto count=ins.operand_count_visible;
    if ((!vex && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) || (ins.attributes&special)) return {};
    if (vex && !count && ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) return {Form::ClearUpper};
    if (count<2) return {};

    const auto spec=operation(ins.mnemonic);
    if (spec.form==Form::None) return {};
    const auto &dst=op.ops[0],&src=op.ops[1];
    const auto width=vector_width(dst),source_width=vector_width(src);
    const auto memory=[](const ZydisDecodedOperand &arg,unsigned bits) {
        return arg.type==ZYDIS_OPERAND_TYPE_MEMORY && arg.size==bits;
    };
    if (spec.form==Form::ScalarMove) {
        const bool pair=count==2 && ((width==128 && memory(src,spec.bits)) ||
                                    (source_width==128 && memory(dst,spec.bits)));
        const bool merge=count==3 && width==128 && source_width==128 && vector_width(op.ops[2])==128;
        return vex && (pair || merge) ? spec : Operation{};
    }
    if (spec.form==Form::Move || spec.form==Form::AlignedMove) {
        const bool load=width && (source_width==width || memory(src,width));
        const bool store=source_width && memory(dst,source_width);
        return count==2 && (load || store) ? spec : Operation{};
    }
    if (spec.form==Form::Mask) {
        return count==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==32 && source_width &&
            ZydisRegisterGetClass(dst.reg.value)==ZYDIS_REGCLASS_GPR32 ? spec : Operation{};
    }
    if (!width) return {};
    if (spec.form==Form::Shuffle)
        return count==3 && source_width==width && op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? spec : Operation{};
    if (spec.form==Form::Broadcast)
        return count==2 && (source_width==128 || memory(src,spec.bits)) ? spec : Operation{};
    if (spec.form==Form::Sqrt)
        return count==2 && (source_width==width || memory(src,width)) ? spec : Operation{};
    const unsigned right_index=vex ? 2 : 1;
    if (count!=right_index+1 || (vex && source_width!=width)) return {};
    const auto &right=op.ops[right_index];
    const auto right_width=spec.form==Form::Scalar ? spec.bits : width;
    // Legacy non-move memory operands can require instruction-specific
    // alignment. Their decoded width alone does not establish that behavior.
    return vector_width(right)==width || (vex && memory(right,right_width)) ? spec : Operation{};
}

}

bool liftable_vector(const FunctionOp &op) {
    return liftable_operation(op).form!=Form::None;
}

std::string vector_statement(const FunctionOp &op,bool compact,const std::function<std::string(unsigned)> &value) {
    const auto spec=liftable_operation(op);
    if (spec.form==Form::None) return {};
    if (spec.form==Form::ClearUpper) return compact ? "vzeroupper()" : "vzeroupper();";
    const bool vex=op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX;
    const auto &dst=op.ops[0],&src=op.ops[1];
    const auto width=vector_width(dst);
    const auto suffix=compact ? "" : ";";
    const auto assign="=";
    const auto comma=",";

    // Treat a vector register as its decoded architectural name. Named
    // fields cannot replace a sized memory access unless the width is visible.
    const auto reg=[](const ZydisDecodedOperand &arg) {
        return std::string(ZydisRegisterGetString(arg.reg.value));
    };
    const auto memory=[&](unsigned i,unsigned bits,bool aligned=false) -> std::string {
        const auto &operand=op.ops[i];
        if (operand.type!=ZYDIS_OPERAND_TYPE_MEMORY || operand.size!=bits) return {};
        auto text=value(i);
        const auto size=std::to_string(bits);
        const auto tag="mem"+size;
        if (text.starts_with(tag+"[")) text.erase(0,tag.size());
        if (!text.starts_with('[') || !text.ends_with(']')) return {};
        return (aligned ? "aligned" : "mem")+size+text;
    };
    const auto assign_vector=[&](std::string expression) {
        // VEX clears every architectural bit above VL. The full register
        // spelling and aggregate's implicit zeros describe this for 128/256.
        if (vex && expression!="0") expression="{"+expression+"}";
        auto name=vex ? "zmm"+std::to_string(dst.reg.value-
                          (width==128 ? ZYDIS_REGISTER_XMM0 : ZYDIS_REGISTER_YMM0)) : reg(dst);
        return name+assign+expression+suffix;
    };
    const auto call=[&](std::string_view name,const std::string &left,const std::string &right) {
        return std::string(name)+"("+left+comma+right+")";
    };

    if (spec.form==Form::ScalarMove) {
        if (op.ins.operand_count_visible==3)
            return assign_vector(call(spec.name,reg(src),reg(op.ops[2])));
        const auto access=memory(width ? 1 : 0,spec.bits);
        if (access.empty()) return {};
        if (width) return assign_vector(access);
        return access+assign+reg(src)+(spec.bits==32 ? ".lo32" : ".lo64")+suffix;
    }
    if (spec.form==Form::Move || spec.form==Form::AlignedMove) {
        const auto source_width=vector_width(src);
        const bool aligned=spec.form==Form::AlignedMove;
        if (width) {
            auto input=source_width==width ? reg(src) : memory(1,width,aligned);
            // A legacy unaligned move may infer the access size from its
            // whole XMM destination. VEX's full-register spelling cannot.
            if (!vex && compact && !aligned && !source_width && input.starts_with("mem128["))
                input.erase(0,6);
            return input.empty() ? std::string{} : assign_vector(std::move(input));
        }
        const auto output=source_width ? memory(0,source_width,aligned) : std::string{};
        if (output.empty()) return {};
        if (compact && !aligned) return output.substr(output.find('['))+assign+reg(src);
        return output+assign+reg(src)+suffix;
    }

    if (spec.form==Form::Mask) {
        // XMM gives 16 byte signs and YMM gives 32. Writing the encoded
        // 32-bit GPR zeroes its high half by the normal register rule.
        return reg(dst)+assign+std::string(spec.name)+"("+reg(src)+")"+suffix;
    }

    if (spec.form==Form::Shuffle) {
        const auto mask=op.ops[2].imm.value.u & 255;
        if (width==256) return assign_vector(call("shufd",reg(src),std::to_string(mask)));
        auto lanes=reg(src)+".";
        for (unsigned i=0;i<4;++i) lanes+="xyzw"[(mask>>(2*i))&3];
        return assign_vector(std::move(lanes));
    }

    if (spec.form==Form::Broadcast) {
        const auto input=vector_width(src)==128 ? reg(src)+(spec.bits==32 ? ".x" : ".lo64") : memory(1,spec.bits);
        if (input.empty()) return {};
        return assign_vector(std::string(spec.name)+std::to_string(width/spec.bits)+"("+input+")");
    }

    if (spec.form==Form::Sqrt) {
        const auto input=vector_width(src)==width ? reg(src) : memory(1,width);
        if (input.empty()) return {};
        return assign_vector(std::string(spec.name)+"("+input+")");
    }

    const unsigned right_index=vex ? 2 : 1;
    const auto &left=vex ? src : dst;
    const auto &right=op.ops[right_index];
    const auto right_width=spec.form==Form::Scalar ? spec.bits : width;
    const auto rhs=vector_width(right)==width ? reg(right) : memory(right_index,right_width);
    if (rhs.empty()) return {};
    const auto lhs=reg(left);
    if (spec.form==Form::Logic) {
        if (spec.name=="^" && lhs==rhs) return assign_vector("0");
        if (!vex) {
            const auto space=compact ? "" : " ";
            return lhs+space+std::string(spec.name)+"="+space+rhs+suffix;
        }
        return assign_vector(lhs+std::string(spec.name)+rhs);
    }
    // Preserve x86 floating-point source order. Scalar operations modify
    // the lowest lane and take the rest of their 128 bits from the left input.
    return assign_vector(call(spec.name,lhs,rhs));
}
}
