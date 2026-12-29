#include "native_xmm.hpp"
#include <bit>
#include <charconv>

namespace dfa::native {
std::optional<XmmPart> xmm_query(std::string_view name) {
    if (!name.starts_with("xmm")) return {};
    name.remove_prefix(3);
    unsigned lanes=0;
    if (name.ends_with(".f32") || name.ends_with(".f64")) {
        lanes=name.ends_with(".f32") ? 1 : 3;
        name.remove_suffix(4);
    } else if (name.ends_with(".lo32") || name.ends_with(".lo64")) {
        lanes=name.ends_with(".lo32") ? 1 : 3;
        name.remove_suffix(5);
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
enum Form { Unknown, Copy, Low, ScalarMove, Binary, Unary, Fma, CompareMask, Round, Packed, Xor, LowHalf, HighHalf, HighToLow, LowToHigh,
            DuplicateDouble, ShuffleDword, ShufflePair, UnpackLow, UnpackHigh, WidenFloat, NarrowFloat, IntToFloat };
struct Shape { Form form=Unknown; unsigned low=0,source=0; };
Shape shape(ZydisMnemonic m,ZydisInstructionCategory cat) {
    switch (m) {
#define SCALAR(stem, form) case ZYDIS_MNEMONIC_##stem##SS: case ZYDIS_MNEMONIC_V##stem##SS: return {form,1,1}; \
    case ZYDIS_MNEMONIC_##stem##SD: case ZYDIS_MNEMONIC_V##stem##SD: return {form,3,3};
    SCALAR(MOV,ScalarMove)
    SCALAR(CMP,CompareMask)
    SCALAR(ROUND,Round)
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
    BOTH(XORPS) return {Xor,0,1};
    BOTH(XORPD) return {Xor,0,3};
    BOTH(PXOR) case ZYDIS_MNEMONIC_VPXORD: case ZYDIS_MNEMONIC_VPXORQ: return {Xor};
    BOTH(ANDPS) BOTH(ANDNPS) BOTH(ORPS) return {Packed,0,1};
    BOTH(ANDPD) BOTH(ANDNPD) BOTH(ORPD) return {Packed,0,3};
    BOTH(PAND) BOTH(PANDN) BOTH(POR) return {Packed};
    BOTH(ADDPS) BOTH(SUBPS) BOTH(MULPS) BOTH(DIVPS) BOTH(MAXPS) BOTH(MINPS) return {Packed,1};
    BOTH(ADDPD) BOTH(SUBPD) BOTH(MULPD) BOTH(DIVPD) BOTH(MAXPD) BOTH(MINPD) return {Packed,3};
    BOTH(MOVLPS) BOTH(MOVLPD) return {LowHalf,3,3};
    BOTH(MOVHPS) BOTH(MOVHPD) return {HighHalf,12,3};
    BOTH(MOVHLPS) return {HighToLow,3,12};
    BOTH(MOVLHPS) return {LowToHigh,12,3};
    BOTH(MOVDDUP) return {DuplicateDouble};
    BOTH(PSHUFD) return {ShuffleDword};
    BOTH(SHUFPS) return {ShufflePair,1};
    BOTH(SHUFPD) return {ShufflePair,3};
    BOTH(UNPCKLPS) BOTH(PUNPCKLDQ) return {UnpackLow,1};
    BOTH(UNPCKHPS) BOTH(PUNPCKHDQ) return {UnpackHigh,1};
    BOTH(UNPCKLPD) BOTH(PUNPCKLQDQ) return {UnpackLow,3};
    BOTH(UNPCKHPD) BOTH(PUNPCKHQDQ) return {UnpackHigh,3};
    BOTH(CVTPS2PD) BOTH(CVTDQ2PD) case ZYDIS_MNEMONIC_VCVTUDQ2PD: return {WidenFloat};
    BOTH(CVTDQ2PS) case ZYDIS_MNEMONIC_VCVTUDQ2PS: return {IntToFloat};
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
// Each 128-bit group duplicates its own low qword. A high dword
// in the result still depends on only one dword of that input.
unsigned duplicate_sources(unsigned lanes) { return (lanes|(lanes>>2))&3u; }
bool masked(const ZydisDecodedInstruction &ins) {
    return ins.avx.mask.reg>ZYDIS_REGISTER_K0 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7;
}
// VEX.128 VPINSRD takes the inserted dword from a scalar register
// and all other dwords from the first source before the write.
bool dword_insert(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    return ins.mnemonic==ZYDIS_MNEMONIC_VPINSRD && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX &&
        ins.avx.vector_length==128 && ins.operand_count_visible==4 &&
        v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==128 &&
        v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].size==128 &&
        v[0].reg.value>=ZYDIS_REGISTER_XMM0 && v[0].reg.value<=ZYDIS_REGISTER_XMM15 &&
        v[1].reg.value>=ZYDIS_REGISTER_XMM0 && v[1].reg.value<=ZYDIS_REGISTER_XMM15 &&
        v[2].type==ZYDIS_OPERAND_TYPE_REGISTER && v[2].size==32 &&
        v[2].reg.value>=ZYDIS_REGISTER_EAX && v[2].reg.value<=ZYDIS_REGISTER_R15D &&
        v[3].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
}
}
XmmWrite xmm_write(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned wanted) {
    XmmWrite w;
    w.affected=wanted;
    if (!ins.operand_count_visible || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return w;
    if (dword_insert(ins,v)) {
        const auto slot=1u<<(v[3].imm.value.u&3);
        w.known=true;
        w.inputs[1]=wanted&~slot;
        if (wanted&slot) w.inputs[2]=1;
        return w;
    }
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
    const auto low=wanted&spec.low, upper=wanted&~spec.low;
    const auto controlled=spec.form==ScalarMove || spec.form==Binary ||
        spec.form==Unary || spec.form==Fma ? low : wanted;
    const auto zeroing=masked(ins) && ins.avx.mask.mode==ZYDIS_MASK_MODE_ZEROING;
    auto copy=[&](unsigned src,unsigned dst_lanes,unsigned src_lanes) {
        if (dst_lanes==src_lanes && same(0,src)) {
            // A self-copy is a definition under {z}. Only the explicit
            // source supplies enabled lanes, even if it aliases the result.
            const auto selected=zeroing ? dst_lanes&controlled : 0;
            w.affected&=~(dst_lanes&~selected);
            w.inputs[src]|=selected;
        }
        else w.inputs[src]|=src_lanes;
    };
    w.known=true;
    switch (spec.form) {
    case Copy: copy(last,wanted,wanted); break;
    case Low: copy(last,low,low); w.zero=upper; break;
    case CompareMask: case Round: {
        // The immediate controls the operation. Legacy instructions
        // preserve upper lanes, VEX takes them from the first source.
        // Only the comparison also reads that source's low element.
        if ((n!=3 && n!=4) || v[last].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            w.known=false;
            break;
        }
        copy(arg[n-3],upper,upper);
        if (low) {
            if (spec.form==CompareMask) w.inputs[arg[n-3]]|=spec.low;
            w.inputs[arg[n-2]]|=spec.low;
        }
        break;
    }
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
    case DuplicateDouble:
        w.inputs[last]=duplicate_sources(wanted);
        break;
    case ShuffleDword:
        if (n!=3 || v[last].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) { w.known=false; break; }
        for (unsigned i=0;i<4;++i) if (wanted&(1u<<i))
            w.inputs[arg[1]]|=1u<<((v[last].imm.value.u>>(2*i))&3);
        break;
    case ShufflePair: case UnpackLow: case UnpackHigh: {
        const bool shuffle=spec.form==ShufflePair;
        if (v[0].size!=128 || (shuffle && v[last].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
            (n!=2+unsigned(shuffle) && n!=3+unsigned(shuffle))) { w.known=false; break; }
        const auto size=spec.low==3 ? 2u : 1u;
        const auto a=arg[n-2-unsigned(shuffle)],b=arg[n-1-unsigned(shuffle)];
        for (unsigned i=0;i<4;++i) if (wanted&(1u<<i)) {
            const auto element=i/size;
            if (shuffle) {
                const auto src=(v[last].imm.value.u>>((2/size)*element))&(4/size-1);
                w.inputs[i<2 ? a : b]|=1u<<(src*size+i%size);
            } else {
                const auto src=(spec.form==UnpackHigh ? 2u : 0u)+element/2*size+i%size;
                w.inputs[element%2 ? b : a]|=1u<<src;
            }
        }
        break;
    }
    case IntToFloat:
        w.inputs[last]=wanted;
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
    if (masked(ins) && (controlled&w.affected)) {
        w.masked=!zeroing || (controlled&w.affected&~w.zero);
        if (!zeroing) {
            w.inputs[0]|=controlled&w.affected;
            w.zero&=~controlled;
        }
    }
    return w;
}
// Narrow a masked copy only when a proved k-register value
// determines each enabled element. Byte and word copies can combine
// enabled and disabled elements within one 32-bit provenance lane.
void xmm_copy_mask(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                   std::uint64_t mask,XmmWrite &write) {
    if (!write.masked || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX || ins.operand_count_visible!=3 ||
        v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].reg.value!=ins.avx.mask.reg) return;
    const auto form=shape(ins.mnemonic,ins.meta.category).form;
    if (form==DuplicateDouble) {
        // Both result elements can need the same source. Narrow the
        // destination first, then combine the enabled source lanes.
        const unsigned enabled=(mask&1 ? 3u : 0u)|(mask&2 ? 12u : 0u);
        write.inputs[0]&=~enabled;
        write.inputs[2]&=duplicate_sources(write.affected&enabled);
        if (ins.avx.mask.mode==ZYDIS_MASK_MODE_ZEROING) write.zero|=write.affected&~enabled;
        return;
    }
    if (form!=Copy || v[2].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(v[2].reg.value)<0) return;
    const auto bits=v[0].element_size;
    if (bits!=8 && bits!=16 && bits!=32 && bits!=64) return;
    for (unsigned lane=0;lane<4;++lane) {
        const unsigned first=lane*32/bits, last=(lane*32+31)/bits;
        const auto controls=((1u<<(last-first+1))-1)<<first;
        const auto bit=1u<<lane;
        if (!(write.affected&bit)) continue;
        if ((mask&controls)==controls) write.inputs[0]&=~bit;
        if (!(mask&controls)) {
            write.inputs[2]&=~bit;
            if (ins.avx.mask.mode==ZYDIS_MASK_MODE_ZEROING) write.zero|=bit;
        }
    }
}

unsigned xmm_use_lanes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,unsigned id) {
    if (dword_insert(ins,v) && xmm_id(v[1].reg.value)==int(id))
        return 15u&~(1u<<(v[3].imm.value.u&3));
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    auto bits=scalar_compare_width(ins.mnemonic);
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_VCVTSS2USI: case ZYDIS_MNEMONIC_VCVTTSS2USI:
    case ZYDIS_MNEMONIC_CVTSS2SI: case ZYDIS_MNEMONIC_VCVTSS2SI:
    case ZYDIS_MNEMONIC_CVTTSS2SI: case ZYDIS_MNEMONIC_VCVTTSS2SI: bits=32; break;
    case ZYDIS_MNEMONIC_VCVTSD2USI: case ZYDIS_MNEMONIC_VCVTTSD2USI:
    case ZYDIS_MNEMONIC_CVTSD2SI: case ZYDIS_MNEMONIC_VCVTSD2SI:
    case ZYDIS_MNEMONIC_CVTTSD2SI: case ZYDIS_MNEMONIC_VCVTTSD2SI: bits=64; break;
    default: break;
    }
    if (spec.form==DuplicateDouble) {
        const auto effect=xmm_write(ins,v,15);
        unsigned lanes=0;
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v[i].reg.value)==int(id))
                lanes|=effect.inputs[i];
        return effect.known ? lanes : 15;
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
    } else if (spec.form==Binary || spec.form==Unary || spec.form==Fma || spec.form==CompareMask || spec.form==Round) {
        const auto read=xmm_write(ins,v,spec.low);
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (read.inputs[i] && v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v[i].reg.value)==int(id))
                return read.inputs[i];
    }
    return 15;
}
bool xmm_constant_mask(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    // Same-source integer comparisons produce a constant. Neither
    // masked writes nor floating comparisons share that guarantee.
    if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_PCMPEQB:case ZYDIS_MNEMONIC_PCMPEQW:
    case ZYDIS_MNEMONIC_PCMPEQD:case ZYDIS_MNEMONIC_PCMPEQQ:
    case ZYDIS_MNEMONIC_VPCMPEQB:case ZYDIS_MNEMONIC_VPCMPEQW:
    case ZYDIS_MNEMONIC_VPCMPEQD:case ZYDIS_MNEMONIC_VPCMPEQQ:
    case ZYDIS_MNEMONIC_PCMPGTB:case ZYDIS_MNEMONIC_PCMPGTW:
    case ZYDIS_MNEMONIC_PCMPGTD:case ZYDIS_MNEMONIC_PCMPGTQ:
    case ZYDIS_MNEMONIC_VPCMPGTB:case ZYDIS_MNEMONIC_VPCMPGTW:
    case ZYDIS_MNEMONIC_VPCMPGTD:case ZYDIS_MNEMONIC_VPCMPGTQ:break;
    default:return false;
    }
    const auto n=ins.operand_count_visible;
    return (n==2 || n==3) && v[n-1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        v[n-2].type==ZYDIS_OPERAND_TYPE_REGISTER && v[n-1].reg.value==v[n-2].reg.value &&
        xmm_id(v[n-1].reg.value)>=0;
}

void WinVectorInputs::join(const WinVectorInputs &other) {
    for (auto pending=other.active;pending;pending&=pending-1) {
        const auto i=std::countr_zero(pending);
        bytes[i]|=other.bytes[i];
    }
    active|=other.active;
}
bool WinVectorInputs::covers(const WinVectorInputs &other) const {
    if (other.active&~active) return false;
    for (auto pending=other.active;pending;pending&=pending-1) {
        const auto i=std::countr_zero(pending);
        if (other.bytes[i]&~bytes[i]) return false;
    }
    return true;
}
namespace {
unsigned dword_bytes(unsigned lanes) {
    return ((lanes&1u) ? 0x000fu : 0u) | ((lanes&2u) ? 0x00f0u : 0u) |
           ((lanes&4u) ? 0x0f00u : 0u) | ((lanes&8u) ? 0xf000u : 0u);
}
unsigned insert_width(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_PINSRB:case ZYDIS_MNEMONIC_VPINSRB:return 1;
    case ZYDIS_MNEMONIC_PINSRW:case ZYDIS_MNEMONIC_VPINSRW:return 2;
    case ZYDIS_MNEMONIC_PINSRD:case ZYDIS_MNEMONIC_VPINSRD:return 4;
    case ZYDIS_MNEMONIC_PINSRQ:case ZYDIS_MNEMONIC_VPINSRQ:return 8;
    default:return 0;
    }
}
unsigned extract_width(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_PEXTRB:case ZYDIS_MNEMONIC_VPEXTRB:return 1;
    case ZYDIS_MNEMONIC_PEXTRW:case ZYDIS_MNEMONIC_VPEXTRW:return 2;
    case ZYDIS_MNEMONIC_PEXTRD:case ZYDIS_MNEMONIC_VPEXTRD:
    case ZYDIS_MNEMONIC_EXTRACTPS:case ZYDIS_MNEMONIC_VEXTRACTPS:return 4;
    case ZYDIS_MNEMONIC_PEXTRQ:case ZYDIS_MNEMONIC_VPEXTRQ:return 8;
    default:return 0;
    }
}
unsigned element_bytes(unsigned width,std::uint64_t index) {
    return ((1u<<width)-1)<<(width*(index&(16/width-1)));
}
} // namespace

bool win64_extended_xmm_read(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,
                             WinVectorInputs &live) {
    if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL)
        for (unsigned i=0;i<16;++i) live.set(i,0);
    if (!live || !ins.operand_count_visible) return false;
    unsigned mentions=0;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto x=xmm_id(v[i].reg.value);
        if (x>=0 && live.bytes[x]) mentions|=1u<<i;
    }
    if (!mentions) return false;
    const bool vector_dest=v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v[0].reg.value)>=0 &&
        (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
    const auto effect=vector_dest ? xmm_write(ins,v,15) : XmmWrite{};
    const bool constant=xmm_constant_mask(ins,v);
    const auto n=ins.operand_count_visible;
    if (n>=3 && v[n-1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !masked(ins)) {
        const auto insert=insert_width(ins.mnemonic);
        if (insert && vector_dest && v[0].size==128 && (n==3 || n==4) &&
            v[n-3].type==ZYDIS_OPERAND_TYPE_REGISTER && v[n-3].size==128) {
            const int old=xmm_id(v[n-3].reg.value);
            if (old>=0) {
                live.set(xmm_id(v[0].reg.value),
                         live.bytes[old]&~element_bytes(insert,v[n-1].imm.value.u));
                return false;
            }
        }
        const auto extract=extract_width(ins.mnemonic);
        if (extract && n==3 && (mentions&2) && v[1].size==128)
            return (live.bytes[xmm_id(v[1].reg.value)]&element_bytes(extract,v[2].imm.value.u))!=0;
    }
    // CVTSI2SD followed by MOVAPS transfers two unmodified upper
    // lanes. Defer only those lanes, keeping them observable after
    // the copy. A real low input must still veto the ordinary ABI.
    if (vector_dest && ins.operand_count_visible==2 && (mentions&2u) &&
        v[0].size==128 && v[1].size==128 && xmm_full_copy(ins) && !masked(ins) &&
        v[0].actions==ZYDIS_OPERAND_ACTION_WRITE) {
        const auto dst=xmm_id(v[0].reg.value),src=xmm_id(v[1].reg.value);
        const auto old=live.bytes[src];
        if (!(old&15u)) {
            live.set(dst,old);
            return false;
        }
    }
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        if (!(mentions&(1u<<i)) || constant) continue;
        const auto x=xmm_id(v[i].reg.value);
        // Implicit upper-lane preservation is not itself a consumption.
        const auto read=effect.known ? effect.inputs[i] :
            (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_READ) ? xmm_use_lanes(ins,v,x) : 0u;
        if (live.bytes[x]&dword_bytes(read)) return true;
    }
    if ((mentions&1) && vector_dest && !effect.masked &&
        !(v[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
        const auto kill=constant ? 15u : effect.known ? effect.affected :
            v[0].actions==ZYDIS_OPERAND_ACTION_WRITE && v[0].size>=128 ? 15u : 0u;
        const auto dst=xmm_id(v[0].reg.value);
        live.set(dst,live.bytes[dst]&~dword_bytes(kill));
    }
    return false;
}

unsigned xmm_packed_float_bits(const ZydisDecodedInstruction &ins) {
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    if (spec.form!=Packed || !spec.low || masked(ins)) return 0;
    return spec.low==1 ? 32u : 64u;
}
bool xmm_integer_conversion(const ZydisDecodedInstruction &ins) {
    if (masked(ins)) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SS:
    case ZYDIS_MNEMONIC_CVTSI2SD: case ZYDIS_MNEMONIC_VCVTSI2SD:
    case ZYDIS_MNEMONIC_VCVTUSI2SS: case ZYDIS_MNEMONIC_VCVTUSI2SD:
        return true;
    default:
        return ins.meta.category==ZYDIS_CATEGORY_CONVERT &&
               !xmm_scalar_result_bits(ins) && xmm_numeric_source_bits(ins)!=0;
    }
}
unsigned xmm_numeric_source_bits(const ZydisDecodedInstruction &ins) {
    if (masked(ins)) return 0;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SS:
    case ZYDIS_MNEMONIC_CVTSI2SD: case ZYDIS_MNEMONIC_VCVTSI2SD:
    case ZYDIS_MNEMONIC_VCVTUSI2SS: case ZYDIS_MNEMONIC_VCVTUSI2SD: return 0;
    case ZYDIS_MNEMONIC_VCVTSS2USI: case ZYDIS_MNEMONIC_VCVTTSS2USI:
    case ZYDIS_MNEMONIC_CVTSS2SI: case ZYDIS_MNEMONIC_VCVTSS2SI:
    case ZYDIS_MNEMONIC_CVTTSS2SI: case ZYDIS_MNEMONIC_VCVTTSS2SI: return 32;
    case ZYDIS_MNEMONIC_VCVTSD2USI: case ZYDIS_MNEMONIC_VCVTTSD2USI:
    case ZYDIS_MNEMONIC_CVTSD2SI: case ZYDIS_MNEMONIC_VCVTSD2SI:
    case ZYDIS_MNEMONIC_CVTTSD2SI: case ZYDIS_MNEMONIC_VCVTTSD2SI: return 64;
    default: break;
    }
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    switch (spec.form) {
    case Binary: case Fma: case Unary: case CompareMask: case Round: return spec.source==1 ? 32 : 64;
    default: return scalar_compare_width(ins.mnemonic);
    }
}
unsigned xmm_scalar_result_bits(const ZydisDecodedInstruction &ins) {
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    switch (spec.form) {
    case ScalarMove: case Binary: case Unary: case Fma: case Round: case Low:
        return spec.low==1 ? 32 : 64;
    default:return 0;
    }
}
bool xmm_argument_write(const ZydisDecodedInstruction &ins,const XmmWrite &effect,
                        unsigned bits,bool require_type) {
    const unsigned need=bits==32 ? 1u : 3u;
    if ((bits!=32 && bits!=64) || !effect.known || effect.masked || (effect.affected&need)!=need)
        return false;
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    switch (spec.form) {
    case Low:
        if (require_type) return false;
        [[fallthrough]];
    case ScalarMove: case Binary: case Unary: case Fma: case Round:
        return spec.low==need;
    default: break;
    }
    if (require_type) return false;
    if (spec.form==Copy || effect.zero==need) return true;
    // A known scalar consumer observes only the low element. A
    // packed producer cannot independently establish a scalar ABI.
    if (ins.avx.vector_length>128) return false;
    switch (spec.form) {
    case WidenFloat: return bits==64;
    case NarrowFloat: case IntToFloat: return bits==32;
    case ShufflePair: return spec.low==need;
    // Logical masks have no arithmetic element width. Their
    // floating suffix still distinguishes a sign change or select.
    case Packed: case Xor: return (spec.low ? spec.low : spec.source)==need;
    default: return false;
    }
}
static bool memory_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,unsigned memory) {
    if (ins.operand_count_visible!=2 || ops[memory].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        ops[1-memory].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(ops[1-memory].reg.value)<0 || masked(ins)) return false;
    const auto form=shape(ins.mnemonic,ins.meta.category).form;
    return form==ScalarMove || form==Low || form==Copy || form==LowHalf;
}
bool xmm_store_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    return memory_copy(ins,ops,0);
}
bool xmm_load_copy(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    return memory_copy(ins,ops,1);
}
bool xmm_full_copy(const ZydisDecodedInstruction &ins) {
    return shape(ins.mnemonic,ins.meta.category).form==Copy && !masked(ins);
}
std::optional<unsigned> xmm_lane_transfer(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,
                                          unsigned operand,unsigned sources) {
    if (masked(ins) || operand>=ins.operand_count_visible || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX ||
        ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || ops[0].size!=128 || xmm_id(ops[0].reg.value)<0) return {};
    const auto spec=shape(ins.mnemonic,ins.meta.category);
    if (spec.form==Copy || spec.form==Xor || (spec.form==Packed && !spec.low)) return sources;
    // MOVQ between XMM registers copies just the low pair. Leave the
    // scalar class pending until a later consumer actually uses it.
    if (spec.form==Low && spec.low==3 && operand==1 && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        xmm_id(ops[1].reg.value)>=0) return sources&0xffffu;
    if (spec.form!=UnpackLow && spec.form!=UnpackHigh && spec.form!=ShufflePair &&
        spec.form!=ShuffleDword && spec.form!=DuplicateDouble) return {};
    unsigned result=0;
    for (unsigned dest=0;dest<4;++dest) {
        const auto w=xmm_write(ins,ops,1u<<dest);
        if (!w.known) return {};
        const auto use=w.inputs[operand];
        if (!use) continue;
        const auto src=unsigned(std::countr_zero(use));
        const auto origin=(sources>>(src*8))&255;
        if (!origin) continue;
        unsigned lane=origin;
        if ((origin&128) || !(origin&15)) lane=128;
        else if (src<2 && (ins.mnemonic==ZYDIS_MNEMONIC_UNPCKLPD ||
                          ins.mnemonic==ZYDIS_MNEMONIC_VUNPCKLPD ||
                          (spec.form==ShufflePair && spec.low==3)))
            lane=(origin&15)|32|(src!=dest ? 128u : 0u);
        else if (!src && (ins.mnemonic==ZYDIS_MNEMONIC_UNPCKLPS ||
                          ins.mnemonic==ZYDIS_MNEMONIC_VUNPCKLPS ||
                          (spec.form==ShufflePair && spec.low==1)))
            lane=(origin&15)|16|(src!=dest ? 128u : 0u);
        else if (src!=dest) lane=128;
        result|=lane<<(dest*8);
    }
    return result;
}
bool xmm_accumulates(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    const auto form=shape(ins.mnemonic,ins.meta.category).form;
    if ((form!=Binary && form!=Fma && form!=Packed) || masked(ins) || ins.operand_count_visible<2) return false;
    for (unsigned i=0;i<ins.operand_count_visible;++i)
        if (ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(ops[i].reg.value)<0) return false;
    return ins.operand_count_visible==2 || (ins.operand_count_visible==3 && (form==Fma || ops[1].reg.value==ops[0].reg.value));
}
}
