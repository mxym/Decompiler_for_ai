#include "vector_display.hpp"

#include "native_function.hpp"
#include <string_view>
#include <utility>

namespace dfa::native::display {
namespace {

enum class Form {
    None, ClearUpper, ScalarMove, Move, AlignedMove, LowMove, Logic, Compare, Mask,
    Shuffle, ShuffleLowWords, ShufflePacked, PermuteImmediate, PermuteIndexed, Blend,
    DuplicateOdd, ExtractHalf, InsertHalf, InsertQuad, Unpack, Packed, Scalar, Sqrt,
    Broadcast, ConvertSigned, ComparePacked
};

struct Operation {
    Form form=Form::None;
    std::string_view name{};
    unsigned bits=0;
    bool limited_to_pe_elf=false;
};

Operation operation(ZydisMnemonic mnemonic) {
    using F=Form;
    const auto pe_elf=[](F form,std::string_view name={},unsigned bits=0) {return Operation{form,name,bits,true};};
    switch (mnemonic) {
    case ZYDIS_MNEMONIC_VZEROUPPER: return {F::ClearUpper};
    case ZYDIS_MNEMONIC_VMOVSS: return {F::ScalarMove,"movss",32};
    case ZYDIS_MNEMONIC_VMOVSD: return {F::ScalarMove,"movsd",64};
    case ZYDIS_MNEMONIC_VMOVD: return pe_elf(F::LowMove,{},32);
    case ZYDIS_MNEMONIC_VMOVQ: return pe_elf(F::LowMove,{},64);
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
    case ZYDIS_MNEMONIC_PSHUFLW: case ZYDIS_MNEMONIC_VPSHUFLW: return pe_elf(F::ShuffleLowWords,"shuflo16");
    case ZYDIS_MNEMONIC_VSHUFPS: return pe_elf(F::ShufflePacked,"shufps128");
    case ZYDIS_MNEMONIC_VPERMILPS: return pe_elf(F::PermuteImmediate,"shufd",32);
    case ZYDIS_MNEMONIC_VPERMILPD: return pe_elf(F::PermuteImmediate,"shufq",64);
    case ZYDIS_MNEMONIC_VPERMPS: return pe_elf(F::PermuteIndexed,"perm32x8");
    case ZYDIS_MNEMONIC_VBLENDPS: return pe_elf(F::Blend,"blend32");
    case ZYDIS_MNEMONIC_VMOVSHDUP: return pe_elf(F::DuplicateOdd,"dup_odd32");
    case ZYDIS_MNEMONIC_VEXTRACTF128: return pe_elf(F::ExtractHalf);
    case ZYDIS_MNEMONIC_VINSERTF128: return pe_elf(F::InsertHalf);
    case ZYDIS_MNEMONIC_VPINSRQ: return pe_elf(F::InsertQuad);
    case ZYDIS_MNEMONIC_PUNPCKLBW: case ZYDIS_MNEMONIC_VPUNPCKLBW: return {F::Unpack,"ziplo8"};
    case ZYDIS_MNEMONIC_PUNPCKHBW: case ZYDIS_MNEMONIC_VPUNPCKHBW: return {F::Unpack,"ziphi8"};
    case ZYDIS_MNEMONIC_PUNPCKLWD: case ZYDIS_MNEMONIC_VPUNPCKLWD: return {F::Unpack,"ziplo16"};
    case ZYDIS_MNEMONIC_PUNPCKHWD: case ZYDIS_MNEMONIC_VPUNPCKHWD: return {F::Unpack,"ziphi16"};
    case ZYDIS_MNEMONIC_PUNPCKLDQ: case ZYDIS_MNEMONIC_VPUNPCKLDQ: return {F::Unpack,"ziplo32"};
    case ZYDIS_MNEMONIC_PUNPCKHDQ: case ZYDIS_MNEMONIC_VPUNPCKHDQ: return {F::Unpack,"ziphi32"};
    case ZYDIS_MNEMONIC_PUNPCKLQDQ: case ZYDIS_MNEMONIC_VPUNPCKLQDQ: return {F::Unpack,"ziplo64"};
    case ZYDIS_MNEMONIC_PUNPCKHQDQ: case ZYDIS_MNEMONIC_VPUNPCKHQDQ: return {F::Unpack,"ziphi64"};
    case ZYDIS_MNEMONIC_VUNPCKLPS: return pe_elf(F::Unpack,"ziplo32");
    case ZYDIS_MNEMONIC_VUNPCKHPS: return pe_elf(F::Unpack,"ziphi32");
    case ZYDIS_MNEMONIC_PADDQ: case ZYDIS_MNEMONIC_VPADDQ: return pe_elf(F::Packed,"add_wrap64");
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
    case ZYDIS_MNEMONIC_VCVTSI2SD: return pe_elf(F::ConvertSigned);
    case ZYDIS_MNEMONIC_VCMPPS: return pe_elf(F::ComparePacked,"cmp_ps_mxcsr");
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

bool gpr_width(const ZydisDecodedOperand &operand,unsigned bits) {
    return operand.type==ZYDIS_OPERAND_TYPE_REGISTER && operand.size==bits &&
        ZydisRegisterGetClass(operand.reg.value)==(bits==64 ? ZYDIS_REGCLASS_GPR64 : ZYDIS_REGCLASS_GPR32);
}

bool memory_width(const ZydisDecodedOperand &operand,unsigned bits) {
    return operand.type==ZYDIS_OPERAND_TYPE_MEMORY && operand.size==bits;
}

bool immediate_byte(const ZydisDecodedOperand &operand) {
    return operand.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && operand.size==8 && !operand.imm.is_relative;
}

Operation liftable_operation(const Image &image,const FunctionOp &op) {
    const auto &ins=op.ins;
    const bool vex=ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX;
    constexpr auto special=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
                           ZYDIS_ATTRIB_HAS_REPNE | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                           ZYDIS_ATTRIB_HAS_SEGMENT;
    const auto count=ins.operand_count_visible;
    if ((!vex && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) || (ins.attributes&special)) return {};
    if (vex && !count && ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) return {Form::ClearUpper};
    if (count<2) return {};

    auto spec=operation(ins.mnemonic);
    if (spec.form==Form::None) return {};
    if (spec.limited_to_pe_elf && (image.dump ||
        (image.is_elf() ? image.pe.machine!=62 : image.symbols || !image.pe.pe64 || image.pe.machine!=0x8664))) return {};
    const auto &dst=op.ops[0],&src=op.ops[1];
    const auto width=vector_width(dst),source_width=vector_width(src);
    const auto vector_input=[&](const ZydisDecodedOperand &arg,unsigned bits) {
        return vector_width(arg)==bits || (vex && memory_width(arg,bits));
    };
    const auto integer_input=[](const ZydisDecodedOperand &arg,unsigned bits) {
        return gpr_width(arg,bits) || memory_width(arg,bits);
    };
    if (spec.form==Form::ScalarMove) {
        const bool pair=count==2 && ((width==128 && memory_width(src,spec.bits)) ||
                                    (source_width==128 && memory_width(dst,spec.bits)));
        const bool merge=count==3 && width==128 && source_width==128 && vector_width(op.ops[2])==128;
        return vex && (pair || merge) ? spec : Operation{};
    }
    if (spec.form==Form::LowMove) {
        const bool load=width==128 && (integer_input(src,spec.bits) || (spec.bits==64 && source_width==128));
        const bool store=source_width==128 && integer_input(dst,spec.bits);
        return vex && count==2 && (load || store) ? spec : Operation{};
    }
    if (spec.form==Form::Move || spec.form==Form::AlignedMove) {
        const bool load=width && (source_width==width || memory_width(src,width));
        const bool store=source_width && memory_width(dst,source_width);
        return count==2 && (load || store) ? spec : Operation{};
    }
    if (spec.form==Form::Mask)
        return count==2 && source_width && gpr_width(dst,32) ? spec : Operation{};
    if (spec.form==Form::ExtractHalf)
        return vex && count==3 && source_width==256 && vector_input(dst,128) && immediate_byte(op.ops[2]) ? spec : Operation{};
    if (!width) return {};
    if (spec.form==Form::InsertHalf || spec.form==Form::InsertQuad) {
        if (!vex || count!=4 || source_width!=width || !immediate_byte(op.ops[3])) return {};
        if (spec.form==Form::InsertQuad)
            return width==128 && integer_input(op.ops[2],64) ? spec : Operation{};
        return width==256 && vector_input(op.ops[2],128) ? spec : Operation{};
    }
    if (spec.form==Form::ConvertSigned) {
        spec.bits=op.ops[2].size;
        return vex && count==3 && width==128 && source_width==128 &&
            (spec.bits==32 || spec.bits==64) && integer_input(op.ops[2],spec.bits) ? spec : Operation{};
    }
    if (spec.form==Form::Shuffle)
        return count==3 && source_width==width && immediate_byte(op.ops[2]) ? spec : Operation{};
    if (spec.form==Form::ShuffleLowWords || spec.form==Form::PermuteImmediate)
        return count==3 && vector_input(src,width) && immediate_byte(op.ops[2]) ? spec : Operation{};
    if (spec.form==Form::ShufflePacked || spec.form==Form::Blend || spec.form==Form::ComparePacked)
        return vex && count==4 && source_width==width && vector_input(op.ops[2],width) &&
            immediate_byte(op.ops[3]) ? spec : Operation{};
    if (spec.form==Form::PermuteIndexed)
        return vex && count==3 && width==256 && source_width==width && vector_input(op.ops[2],width) ? spec : Operation{};
    if (spec.form==Form::Broadcast)
        return count==2 && (source_width==128 || memory_width(src,spec.bits)) ? spec : Operation{};
    if (spec.form==Form::Sqrt || spec.form==Form::DuplicateOdd)
        return count==2 && vector_input(src,width) ? spec : Operation{};
    const unsigned right_index=vex ? 2 : 1;
    if (count!=right_index+1 || (vex && source_width!=width)) return {};
    const auto &right=op.ops[right_index];
    const auto right_width=spec.form==Form::Scalar ? spec.bits : width;
    // Legacy non-move memory operands can require instruction-specific
    // alignment. Their decoded width alone does not establish that behavior.
    return vector_width(right)==width || (vex && memory_width(right,right_width)) ? spec : Operation{};
}

}

bool liftable_vector(const Image &image,const FunctionOp &op) {
    return liftable_operation(image,op).form!=Form::None;
}

std::string vector_statement(const Image &image,const FunctionOp &op,bool compact,
                             const std::function<std::string(unsigned)> &value) {
    const auto spec=liftable_operation(image,op);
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
        if (!memory_width(operand,bits)) return {};
        auto text=value(i);
        const auto size=std::to_string(bits);
        const auto tag="mem"+size;
        if (text.starts_with(tag+"[")) text.erase(0,tag.size());
        if (!text.starts_with('[') || !text.ends_with(']')) return {};
        return (aligned ? "aligned" : "mem")+size+text;
    };
    const auto input=[&](unsigned i,unsigned bits) {
        const auto &operand=op.ops[i];
        return operand.type==ZYDIS_OPERAND_TYPE_REGISTER ? reg(operand) : memory(i,bits);
    };
    const auto imm=[&](unsigned i,unsigned mask) {return static_cast<unsigned>(op.ops[i].imm.value.u)&mask;};
    const auto assign_vector=[&](std::string expression) {
        // Keep the decoded VL. Braces distinguish VEX zeroing above VL
        // from a legacy SSE write, including a self-move or zero idiom.
        if (vex) expression="{"+expression+"}";
        return reg(dst)+assign+expression+suffix;
    };
    const auto call=[&](std::string_view name,const std::string &first,const auto &...rest) {
        return std::string(name)+"("+first+((std::string(comma)+rest)+...+std::string{})+")";
    };
    const auto lanes=[](unsigned mask,unsigned start,unsigned count) {
        std::string text;
        for (unsigned i=start;i<start+count;++i) text+="xyzw"[(mask>>(2*i))&3];
        return text;
    };

    if (spec.form==Form::ScalarMove) {
        if (op.ins.operand_count_visible==3)
            return assign_vector(call(spec.name,reg(src),reg(op.ops[2])));
        const auto access=memory(width ? 1 : 0,spec.bits);
        if (access.empty()) return {};
        if (width) return assign_vector(access);
        return access+assign+reg(src)+(spec.bits==32 ? ".lo32" : ".lo64")+suffix;
    }
    if (spec.form==Form::LowMove) {
        if (width) {
            const auto low=vector_width(src) ? reg(src)+".lo64" : input(1,spec.bits);
            if (low.empty()) return {};
            return assign_vector(low+(spec.bits==32 ? ",0,0,0" : ",0"));
        }
        const auto output=input(0,spec.bits);
        if (output.empty()) return {};
        return output+assign+reg(src)+(spec.bits==32 ? ".lo32" : ".lo64")+suffix;
    }
    if (spec.form==Form::Move || spec.form==Form::AlignedMove) {
        const auto source_width=vector_width(src);
        const bool aligned=spec.form==Form::AlignedMove;
        if (width) {
            auto loaded=source_width==width ? reg(src) : memory(1,width,aligned);
            // A legacy unaligned move may infer the access size from its
            // whole XMM destination. VEX's full-register spelling cannot.
            if (!vex && compact && !aligned && !source_width && loaded.starts_with("mem128["))
                loaded.erase(0,6);
            return loaded.empty() ? std::string{} : assign_vector(std::move(loaded));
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

    if (spec.form==Form::ExtractHalf) {
        const auto half=reg(src)+(imm(2,1) ? ".hi128" : ".lo128");
        if (width) return assign_vector(half);
        const auto output=memory(0,128);
        return output.empty() ? std::string{} : output+assign+half+suffix;
    }
    if (spec.form==Form::InsertHalf || spec.form==Form::InsertQuad) {
        const auto bits=spec.form==Form::InsertHalf ? 128u : 64u;
        const auto inserted=input(2,bits);
        if (inserted.empty()) return {};
        const auto half=std::to_string(bits);
        return assign_vector(imm(3,1) ? reg(src)+".lo"+half+comma+inserted : inserted+comma+reg(src)+".hi"+half);
    }
    if (spec.form==Form::ConvertSigned) {
        const auto integer=input(2,spec.bits);
        if (integer.empty()) return {};
        // Integer-to-binary64 conversion observes MXCSR rounding and
        // precision exceptions. The other 64 bits come from source 1.
        return assign_vector("f64_mxcsr(i"+std::to_string(spec.bits)+"("+integer+"))"+comma+reg(src)+".hi64");
    }
    if (spec.form==Form::Shuffle || spec.form==Form::ShuffleLowWords || spec.form==Form::PermuteImmediate) {
        const auto source=input(1,width);
        if (source.empty()) return {};
        const auto mask=imm(2,spec.bits==64 ? (width==128 ? 3 : 15) : 255);
        const bool dwords=spec.form==Form::Shuffle || spec.bits==32;
        if (dwords && width==128 && vector_width(src)) return assign_vector(source+"."+lanes(mask,0,4));
        return assign_vector(call(dwords ? "shufd" : spec.name,source,std::to_string(mask)));
    }
    if (spec.form==Form::ShufflePacked || spec.form==Form::Blend || spec.form==Form::ComparePacked ||
        spec.form==Form::PermuteIndexed) {
        const auto right=input(2,width);
        if (right.empty()) return {};
        const auto left=reg(src);
        if (spec.form==Form::PermuteIndexed) {
            // VPERMPS encodes the index first and reads the selected data
            // lanes from the second source, across all 256 bits.
            return assign_vector(call(spec.name,right,left));
        }
        if (spec.form==Form::ComparePacked) {
            static constexpr std::string_view predicates[]={
                "EQ_OQ","LT_OS","LE_OS","UNORD_Q","NEQ_UQ","NLT_US","NLE_US","ORD_Q",
                "EQ_UQ","NGE_US","NGT_US","FALSE_OQ","NEQ_OQ","GE_OS","GT_OS","TRUE_UQ",
                "EQ_OS","LT_OQ","LE_OQ","UNORD_S","NEQ_US","NLT_UQ","NLE_UQ","ORD_S",
                "EQ_US","NGE_UQ","NGT_UQ","FALSE_OS","NEQ_OS","GE_OQ","GT_OQ","TRUE_US"
            };
            return assign_vector(call(spec.name,left,right,std::string(predicates[imm(3,31)])));
        }
        const auto mask=imm(3,spec.form==Form::Blend && width==128 ? 15 : 255);
        if (spec.form==Form::ShufflePacked && width==128 && vector_width(op.ops[2])) {
            if (left==right) return assign_vector(left+"."+lanes(mask,0,4));
            return assign_vector(left+"."+lanes(mask,0,2)+comma+right+"."+lanes(mask,2,2));
        }
        return assign_vector(call(spec.name,left,right,std::to_string(mask)));
    }
    if (spec.form==Form::DuplicateOdd) {
        const auto source=input(1,width);
        if (source.empty()) return {};
        if (width==128 && vector_width(src)) return assign_vector(source+".yyww");
        return assign_vector(call(spec.name,source));
    }

    if (spec.form==Form::Broadcast) {
        const auto source=vector_width(src)==128 ? reg(src)+(spec.bits==32 ? ".x" : ".lo64") : memory(1,spec.bits);
        if (source.empty()) return {};
        return assign_vector(std::string(spec.name)+std::to_string(width/spec.bits)+"("+source+")");
    }

    if (spec.form==Form::Sqrt) {
        const auto source=input(1,width);
        if (source.empty()) return {};
        return assign_vector(call(spec.name,source));
    }

    const unsigned right_index=vex ? 2 : 1;
    const auto &left=vex ? src : dst;
    const auto right_width=spec.form==Form::Scalar ? spec.bits : width;
    const auto rhs=input(right_index,right_width);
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
