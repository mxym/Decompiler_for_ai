#include "native_xmm.hpp"
#include <charconv>

namespace dfa::native {
std::optional<XmmPart> xmm_query(std::string_view name) {
    if (!name.starts_with("xmm")) return {};
    name.remove_prefix(3);
    unsigned lanes=0;
    if (name.ends_with(".f32") || name.ends_with(".f64")) {
        lanes=name.ends_with(".f32") ? 1 : 3;
        name.remove_suffix(4);
    } else if (name.ends_with(".u128")) {
        lanes=15;
        name.remove_suffix(5);
    }
    if (name.empty() || (name.size()>1 && name.front()=='0')) return {};
    unsigned id=0;
    const auto end=name.data()+name.size();
    const auto parsed=std::from_chars(name.data(),end,id);
    if (parsed.ec!=std::errc{} || parsed.ptr!=end || id>=32) return {};
    return XmmPart{id,lanes};
}
int xmm_id(ZydisRegister reg) {
    for (const auto first:{ZYDIS_REGISTER_XMM0,ZYDIS_REGISTER_YMM0,ZYDIS_REGISTER_ZMM0})
        if (reg>=first && reg<first+32) return reg-first;
    return -1;
}
std::string xmm_part(XmmPart part) {
    auto name="xmm"+std::to_string(part.id);
    if (part.lanes==1) return name+".f32";
    if (part.lanes==3) return name+".f64";
    if (part.lanes==15) return name;
    name+='[';
    for (unsigned i=0;i<4;++i) {
        if (!(part.lanes&(1u<<i))) continue;
        const auto first=i;
        while (i<3 && (part.lanes&(2u<<i))) ++i;
        if (name.back()!='[') name+=',';
        name+=std::to_string(first*32)+".."+std::to_string(i*32+31);
    }
    return name+"]";
}
namespace {
enum Form { Unknown, Copy, Low, ScalarMove, Binary, Unary, Fma, Packed, Xor, LowHalf, HighHalf, HighToLow, LowToHigh,
            ShuffleDword, WidenFloat, NarrowFloat };
struct Shape { Form form=Unknown; unsigned low=0,source=0; };
Shape shape(ZydisMnemonic m,ZydisInstructionCategory cat) {
    switch (m) {
#define SCALAR(stem, form) case ZYDIS_MNEMONIC_##stem##SS: case ZYDIS_MNEMONIC_V##stem##SS: return {form,1,1}; \
    case ZYDIS_MNEMONIC_##stem##SD: case ZYDIS_MNEMONIC_V##stem##SD: return {form,3,3};
    SCALAR(MOV,ScalarMove)
    SCALAR(ADD,Binary) SCALAR(SUB,Binary) SCALAR(MUL,Binary) SCALAR(DIV,Binary)
    SCALAR(MAX,Binary) SCALAR(MIN,Binary) SCALAR(SQRT,Unary)
    SCALAR(CVTSI2,Unary)
#undef SCALAR
    case ZYDIS_MNEMONIC_CVTSS2SD: case ZYDIS_MNEMONIC_VCVTSS2SD: return {Unary,3,1};
    case ZYDIS_MNEMONIC_CVTSD2SS: case ZYDIS_MNEMONIC_VCVTSD2SS: return {Unary,1,3};
    case ZYDIS_MNEMONIC_RCPSS: case ZYDIS_MNEMONIC_VRCPSS:
    case ZYDIS_MNEMONIC_RSQRTSS: case ZYDIS_MNEMONIC_VRSQRTSS:
    case ZYDIS_MNEMONIC_VCVTUSI2SS: return {Unary,1,1};
    case ZYDIS_MNEMONIC_VCVTUSI2SD: return {Unary,3,3};
#define BOTH(name) case ZYDIS_MNEMONIC_##name: case ZYDIS_MNEMONIC_V##name:
    BOTH(MOVD) return {Low,1,1};
    BOTH(MOVQ) return {Low,3,3};
    BOTH(MOVAPS) BOTH(MOVAPD) BOTH(MOVUPS) BOTH(MOVUPD) BOTH(MOVDQA) BOTH(MOVDQU)
    case ZYDIS_MNEMONIC_VMOVDQA32: case ZYDIS_MNEMONIC_VMOVDQA64: case ZYDIS_MNEMONIC_VMOVDQU8:
    case ZYDIS_MNEMONIC_VMOVDQU16: case ZYDIS_MNEMONIC_VMOVDQU32: case ZYDIS_MNEMONIC_VMOVDQU64: return {Copy};
    BOTH(XORPS) BOTH(XORPD) BOTH(PXOR) case ZYDIS_MNEMONIC_VPXORD: case ZYDIS_MNEMONIC_VPXORQ: return {Xor};
    BOTH(ANDPS) BOTH(ANDPD) BOTH(ANDNPS) BOTH(ANDNPD) BOTH(ORPS) BOTH(ORPD)
    BOTH(PAND) BOTH(PANDN) BOTH(POR) return {Packed};
    BOTH(ADDPS) BOTH(SUBPS) BOTH(MULPS) BOTH(DIVPS) BOTH(MAXPS) BOTH(MINPS) return {Packed,1};
    BOTH(ADDPD) BOTH(SUBPD) BOTH(MULPD) BOTH(DIVPD) BOTH(MAXPD) BOTH(MINPD) return {Packed,3};
    BOTH(MOVLPS) BOTH(MOVLPD) return {LowHalf,3,3};
    BOTH(MOVHPS) BOTH(MOVHPD) return {HighHalf,12,3};
    BOTH(MOVHLPS) return {HighToLow,3,12};
    BOTH(MOVLHPS) return {LowToHigh,12,3};
    BOTH(PSHUFD) return {ShuffleDword};
    BOTH(CVTPS2PD) return {WidenFloat};
    BOTH(CVTPD2PS) return {NarrowFloat};
#undef BOTH
    default:
        if (cat==ZYDIS_CATEGORY_VFMA) {
            const std::string_view name=ZydisMnemonicGetString(m);
            if (name.ends_with("ss")) return {Fma,1,1};
            if (name.ends_with("sd")) return {Fma,3,3};
        }
        return {};
    }
}
bool masked(const ZydisDecodedInstruction &ins) {
    return ins.avx.mask.reg>ZYDIS_REGISTER_K0 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7;
}
}
XmmWrite xmm_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned wanted) {
    XmmWrite w;
    w.affected=wanted;
    if (!ins.operand_count_visible || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return w;
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    unsigned arg[5]{}, n=0;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v[i].reg.value)==ZYDIS_REGCLASS_MASK) continue;
        if (n==5) return w;
        arg[n++]=i;
    }
    if (n<2 || spec.form==Unknown) return w;
    const unsigned last=arg[n-1], first=n>=3 ? arg[1] : 0;
    auto same=[&](unsigned a,unsigned b) {
        return v[a].type==ZYDIS_OPERAND_TYPE_REGISTER && v[b].type==ZYDIS_OPERAND_TYPE_REGISTER &&
               v[a].reg.value==v[b].reg.value;
    };
    auto copy=[&](unsigned src,unsigned dst_lanes,unsigned src_lanes) {
        if (dst_lanes==src_lanes && same(0,src)) w.affected&=~dst_lanes;
        else w.inputs[src]|=src_lanes;
    };
    w.known=true;
    const auto low=wanted&spec.low, upper=wanted&~spec.low;
    switch (spec.form) {
    case Copy: copy(last,wanted,wanted); break;
    case Low: copy(last,low,low); w.zero=upper; break;
    case ScalarMove: case Binary: case Unary: case Fma:
        if (spec.form==ScalarMove && n==2 && v[last].type==ZYDIS_OPERAND_TYPE_MEMORY) w.zero=upper;
        else copy(spec.form==Fma ? 0 : first,upper,upper);
        if (!low) break;
        if (spec.form==ScalarMove) copy(last,low,low);
        else {
            w.inputs[last]|=spec.source;
            if (spec.form==Binary || spec.form==Fma) w.inputs[first]|=spec.low;
            if (spec.form==Fma) w.inputs[0]|=spec.low;
        }
        break;
    case Packed: case Xor: {
        if (spec.form==Xor && same(first,last)) { w.zero=wanted; break; }
        const auto inputs=spec.low==3 ? ((wanted&3 ? 3u : 0u)|(wanted&12 ? 12u : 0u)) : wanted;
        w.inputs[first]=w.inputs[last]=inputs;
        break;
    }
    case LowHalf: case HighHalf: case HighToLow: case LowToHigh:
        copy(first,upper,upper);
        copy(last,low,spec.form==HighToLow ? low<<2 : spec.form==HighHalf || spec.form==LowToHigh ? low>>2 : low);
        break;
    case ShuffleDword:
        if (n!=3 || v[last].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) { w.known=false; break; }
        for (unsigned i=0;i<4;++i) if (wanted&(1u<<i))
            w.inputs[arg[1]]|=1u<<((v[last].imm.value.u>>(2*i))&3);
        break;
    case WidenFloat:
        w.inputs[last]=(wanted&3 ? 1u : 0u)|(wanted&12 ? 2u : 0u);
        break;
    case NarrowFloat:
        w.inputs[last]=(wanted&1 ? 3u : 0u)|(wanted&2 ? 12u : 0u);
        if (v[last].size<=128) w.zero=wanted&12;
        else if (wanted&12) w.known=false;
        break;
    default: break;
    }
    if (masked(ins)) {
        const auto controlled=spec.form==ScalarMove || spec.form==Binary || spec.form==Unary || spec.form==Fma ? low : wanted;
        if (controlled) {
            w.masked=true;
            if (ins.avx.mask.mode==ZYDIS_MASK_MODE_ZEROING) {
                w.inputs[0]|=controlled&~w.affected;
                w.affected|=controlled;
            }
            else { w.inputs[0]|=controlled; w.zero&=~controlled; }
        }
    }
    return w;
}
// Map dword lanes through a two-source, 128-bit legacy lane route.
// This proves source selection only, not a packed memory access or
// a value/return layout for any downstream caller.
XmmWrite xmm_origin_lane_select(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned lanes) {
    const bool shuffle=ins.mnemonic==ZYDIS_MNEMONIC_SHUFPS;
    if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible!=(shuffle ? 3 : 2) ||
        v[0].actions!=ZYDIS_OPERAND_ACTION_READWRITE || v[1].actions!=ZYDIS_OPERAND_ACTION_READ) return {};
    for (unsigned i=0;i<2;++i)
        if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[i].reg.value<ZYDIS_REGISTER_XMM0 || v[i].reg.value>ZYDIS_REGISTER_XMM15) return {};
    if (shuffle) {
        if (ins.address_width!=64 || ins.opcode_map!=ZYDIS_OPCODE_MAP_0F || ins.opcode!=0xc6 ||
            (ins.raw.prefix_count && (ins.raw.prefix_count!=1 ||
             (ins.raw.prefixes[0].value&0xf0)!=0x40)) ||
            v[0].size!=128 || v[1].size!=128 || v[2].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            ins.raw.imm[0].size!=8 || ins.raw.imm[0].is_relative || v[2].imm.value.u>255) return {};
        XmmWrite out;
        out.known=true;
        out.affected=lanes;
        const auto imm=v[2].imm.value.u;
        // Select low two dwords from the old destination and upper two
        // from the old source. The trace merges identical old registers.
        for (unsigned lane=0;lane<4;++lane)
            if (lanes&(1u<<lane)) out.inputs[lane/2]|=1u<<((imm>>(2*lane))&3);
        return out;
    }
    unsigned unit=0, half=0;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_UNPCKLPS: unit=1; break;
    case ZYDIS_MNEMONIC_UNPCKHPS: unit=1; half=2; break;
    case ZYDIS_MNEMONIC_UNPCKLPD: unit=2; break;
    case ZYDIS_MNEMONIC_UNPCKHPD: unit=2; half=2; break;
    default: return {};
    }
    // Zydis reports the selected chunk width on three register-source
    // encodings, even though the physical source is an XMM register.
    const unsigned source_bits=ins.mnemonic==ZYDIS_MNEMONIC_UNPCKHPS ? 128 : 64;
    if (v[0].size!=128 || v[1].size!=source_bits) return {};
    XmmWrite out;
    out.known=true;
    out.affected=lanes;
    for (unsigned lane=0;lane<4;++lane)
        if (lanes&(1u<<lane))
            out.inputs[(lane/unit)%2]|=1u<<(half+(lane/(2*unit))*unit+lane%unit);
    return out;
}
unsigned xmm_use_lanes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned id) {
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    auto bits=scalar_compare_width(ins.mnemonic);
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_CVTSS2SI: case ZYDIS_MNEMONIC_VCVTSS2SI:
    case ZYDIS_MNEMONIC_CVTTSS2SI: case ZYDIS_MNEMONIC_VCVTTSS2SI: bits=32; break;
    case ZYDIS_MNEMONIC_CVTSD2SI: case ZYDIS_MNEMONIC_VCVTSD2SI:
    case ZYDIS_MNEMONIC_CVTTSD2SI: case ZYDIS_MNEMONIC_VCVTTSD2SI: bits=64; break;
    default: break;
    }
    if (spec.form==ScalarMove && ins.operand_count_visible>=2) {
        const auto &src=v[ins.operand_count_visible-1];
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(src.reg.value)==int(id)) return spec.low;
        return 15;
    }
    if (bits || spec.form==Low) {
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v[i].reg.value)==int(id) &&
                (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_READ)) return bits ? (bits==32 ? 1 : 3) : spec.low;
    } else if (spec.form==Binary || spec.form==Unary || spec.form==Fma) {
        const auto read=xmm_write(ins,v,spec.low);
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (read.inputs[i] && v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v[i].reg.value)==int(id))
                return read.inputs[i];
    }
    return 15;
}
bool xmm_store_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (ins.operand_count_visible!=2 || ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(ops[1].reg.value)<0 || masked(ins)) return false;
    const auto form=shape(ins.mnemonic,ins.meta.category).form;
    return form==ScalarMove || form==Low || form==Copy || form==LowHalf;
}
bool xmm_full_copy(const ZydisDecodedInstruction &ins) {
    return shape(ins.mnemonic,ins.meta.category).form==Copy && !masked(ins);
}
bool xmm_accumulates(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    const auto form=shape(ins.mnemonic,ins.meta.category).form;
    if ((form!=Binary && form!=Fma && form!=Packed) || masked(ins) || ins.operand_count_visible<2) return false;
    for (unsigned i=0;i<ins.operand_count_visible;++i)
        if (ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(ops[i].reg.value)<0) return false;
    return ins.operand_count_visible==2 || (ins.operand_count_visible==3 && (form==Fma || ops[1].reg.value==ops[0].reg.value));
}
}
