#include "native_apx.hpp"
#include "native_conditions.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include <charconv>

namespace dfa::native {
namespace {
// Intel APX Architecture Specification 355828-007, sections 3.1.2-3.1.5.
// Decode the common instruction body with Zydis. Only the forms below have
// a verified equivalent for the ModRM, SIB, displacement and immediate.
// Keep the extra register bits separate until each operand has its role.
// The intermediate instruction is never returned as a semantic substitute.
using Bytes=std::span<const std::uint8_t>;
constexpr bool alu(unsigned op) { return op<0x40 && (op&7)<4; }
constexpr bool group1(unsigned op) { return op==0x80 || op==0x81 || op==0x83; }
constexpr bool shifts(unsigned op) { return op==0xc0 || op==0xc1 || (op&0xfc)==0xd0; }
constexpr bool vector_move(unsigned op) {
    return op==0x10 || op==0x11 || op==0x28 || op==0x29 ||
           op==0x6e || op==0x6f || op==0x7e || op==0x7f || op==0xd6;
}
constexpr bool scalar_to_int(unsigned op) { return op==0x2c || op==0x2d || op==0x78 || op==0x79; }
constexpr bool vector_body(unsigned map,unsigned op) {
    if ((map==1 || map==5) && (op==0x51 || op==0x58 || op==0x59 || (op>=0x5c && op<=0x5f))) return true;
    switch (map) {
    case 1: return vector_move(op) || op==0xc4 || op==0xc5 || op==0x2e || op==0x2f ||
                   scalar_to_int(op) || op==0x2a || op==0x7b || op==0x7a || op==0x5b || op==0xe6 ||
                   op==0xda || op==0xde || op==0xea || op==0xee;
    case 2: return (op>=0x20 && op<=0x25) || (op>=0x30 && op<=0x35) || (op>=0x38 && op<=0x3f) ||
                   (op>=0x7a && op<=0x7c) || op==0x58 || op==0x59 || op==0x7e ||
                   (op>=0x96 && op<=0xbf && (op&15)>=6);
    case 3: return (op>=0x14 && op<=0x16) || op==0x20 || op==0x22;
    case 5: return op==0x6e || op==0x7e || op==0x2e || op==0x2f;
    default: return false;
    }
}

struct Form {
    std::array<std::uint8_t,15> body;
    unsigned pos=0,extra=0;
    unsigned r=0,b=0,x=0,v=0;
    bool ndd=false,nf=false,ppx=false,pair=false,zu=false,cf=false,reverse=false;
    bool enhanced=false,sae=false,movbe=false,broadcast=false;
    unsigned mask=0;
    bool zero_mask=false;
    int scc=-1;
    unsigned dfv=0;

    void put(unsigned byte) { body[pos++]=static_cast<std::uint8_t>(byte); }
    bool rex2(Bytes code,unsigned mandatory,bool count16) {
        const unsigned p=code[1],op=code[2];
        const bool escape=p&128;
        const bool count=escape && mandatory==0xf3 && (op==0xb8 || op==0xbc || op==0xbd);
        const bool scalar=escape && (mandatory==0xf2 || mandatory==0xf3) &&
            (op==0x2a || op==0x2c || op==0x2d);
        if (count16 && !count) return false;
        if ((mandatory==0xf2 || mandatory==0xf3) && !count && !scalar && (!escape || !vector_move(op))) return false;
        if (escape) {
            if ((op&0xf0)!=0x40 && (op&0xf0)!=0x90 && op!=0xaf && op!=0xb6 && op!=0xb7 &&
                op!=0xbe && op!=0xbf && !vector_move(op) && op!=0x18 && !count && !scalar &&
                !((op&0xf8)==0xc8 && !mandatory))
                return false;
            if (op==0x18 && (code.size()<4 || code[3]>=0xc0 || (code[3]&0x20))) return false;
        } else if ((op&0xf0)==0x50) ppx=p&8;
        else if ((op&0xf0)!=0xb0) {
            if (code.size()<4) return false;
            const unsigned group=(code[3]>>3)&7;
            const bool near_transfer=op==0xff && !mandatory && (group==2 || group==4);
            if (!alu(op) && !group1(op) && !shifts(op) && op!=0x63 && op!=0x69 && op!=0x6b &&
                op!=0x84 && op!=0x85 && (op&0xfc)!=0x88 && op!=0x8d &&
                !((op==0xc6 || op==0xc7) && !group) && !((op==0xfe || op==0xff) && group<2) &&
                op!=0xf6 && op!=0xf7 && !near_transfer) return false;
        }
        r=(p>>2)&16;
        x=(p>>1)&16;
        b=p&16;
        if (count16) put(0x66);
        if (mandatory) put(mandatory);
        put(0x40|(p&15));
        if (escape) put(0x0f);
        put(op);
        return true;
    }

    bool evex(Bytes code) {
        const unsigned p0=code[1],p1=code[2],p2=code[3],op=code[4],mr=code[5];
        const unsigned map=p0&7,pp=p1&3,group=(mr>>3)&7;
        r=(~p0)&16;
        b=(p0&8)<<1;
        x=(~p1&4)<<2;
        v=((~p1>>3)&15)|((~p2&8)<<1);
        if (mr>=0xc0 && x) return false;
        if (map==1 && (op&0xfc)==0x90) {
            // APX-promoted KMOV (Intel 355828-007, table 4.16) uses
            // the original VEX disp8, not a scaled vector displacement.
            if (p2!=8 || v) return false;
            put(0xc4); put((p0&0xe0)|1); put(p1&~4u); put(op);
            return true;
        }
        if (vector_body(map,op)) {
            if (map==2 && pp!=1) return false;
            // Original EVEX memory forms keep their compressed disp8*N.
            // Table 3.3 distinguishes X3 on a vector r/m operand from
            // B4 on a GPR. Scalar conversions may have a GPR on either side.
            const bool reg_gpr=map==1 && (op==0xc5 || scalar_to_int(op));
            if (map==1 && (scalar_to_int(op) || op==0x2a || op==0x7a || op==0x7b) && pp<2) return false;
            // Intel AVX10.2 361050-004, 8.1-8.6. V(U)COMX and V(U)COMI
            // have matching operands and different EFLAGS truth tables.
            enhanced=(op==0x2e || op==0x2f) && pp>=2;
            if (enhanced) {
                sae=(p2==0x18 && mr>=0xc0);
                if (v || (!sae && p2!=8) || (map==5 && pp!=2) || (pp==3)!=bool(p1&128)) return false;
            } else {
                if (!b && !x && !(r && reg_gpr)) return false;
                mask=p2&7;
                zero_mask=p2&0x80;
                if ((zero_mask && !mask) || (mask && (mr>=0xc0 || reg_gpr))) return false;
                broadcast=p2&0x10;
                if (broadcast && mr>=0xc0) return false;
            }
            put(0x62); put((p0&~8u)|(reg_gpr ? 16u : 0)); put((p1|4)^(enhanced ? 2u : 0)); put(p2); put(op);
            return true;
        }
        nf=p2&4;
        if (map==3 && op==0xf0 && pp==3 && p2==8 && !v) {
            put(0xc4); put((p0&0xe0)|3); put(p1&~4u); put(op); // RORX
            return true;
        }
        if (map==2) {
            // VEX-promoted BMI. V names a register (not a new destination).
            if ((p2&0xf3) || (nf && pp) ||
                !(op==0xf7 || (op==0xf5 && pp!=1) || (op==0xf2 && !pp) ||
                  (op==0xf3 && !pp && group>=1 && group<=3))) return false;
            put(0xc4); put((p0&0xe0)|2); put(p1&~4u); put(op);
            return true;
        }
        if (map!=4 || (p2&0xe0)) return false;
        ndd=p2&16;
        // Intel 355828-007, 3.1.2.3.1. The old count instructions
        // may need both a size override and a mandatory F3 prefix.
        const bool count=op==0x88 || op==0xf4 || op==0xf5;
        movbe=op==0x60 || op==0x61;
        if (count || movbe) {
            if (pp>1 || ndd || v || (p2&3) || (movbe && nf)) return false;
            if (pp) put(0x66);
            if (count) put(0xf3);
            put(0x40|((p1>>4)&8)|((~p0>>5)&7));
            if (count) {
                put(0x0f);
                put(op==0x88 ? 0xb8 : op==0xf4 ? 0xbc : 0xbd);
            } else {
                // APX MOVBE also accepts register pairs. Reuse MOV
                // operand layout but never treat it as a value copy.
                put(op==0x60 ? 0x8b : 0x89);
            }
            return true;
        }
        const bool select=(op&0xf0)==0x40;
        const bool set=select && pp==3;
        const bool test=op==0x84 || op==0x85 || ((op==0xf6 || op==0xf7) && group<2);
        const bool compare=(op&0xfc)==0x38 || (group1(op) && group==7);
        if ((pp>1 && !set) || (pp==1 && !select && !(op&1))) return false;
        if (test || compare) {
            // The four low bits mean SCC, not V4/NF. DFV is not inverted.
            if (ndd) return false;
            scc=p2&15;
            dfv=(p1>>3)&15;
            nf=false;
        } else {
            if ((p2&3) || (!ndd && v)) return false;
            if ((op==0xff && group==6) || (op==0x8f && group==0)) {
                const auto second=b|((~p0>>2)&8)|(mr&7);
                if (pp || !ndd || nf || mr<0xc0 || second==4 || v==4 || (op==0x8f && second==v))
                    return false;
                pair=true;
                ppx=p1&128;
            } else if (select) {
                if (set) {
                    if (nf || v) return false;
                    zu=ndd;
                    ndd=false;
                } else {
                    // For two operands NF reverses the direction.
                    cf=!ndd || nf;
                    reverse=!ndd && nf;
                    nf=false;
                }
            } else if (op==0x69 || op==0x6b) {
                if (v) return false;
                zu=ndd;
                ndd=false;
            } else if (alu(op) || group1(op)) {
                const auto operation=alu(op) ? op>>3 : group;
                if (nf && (operation==2 || operation==3)) return false; // ADC/SBB
            } else if (shifts(op)) {
                if (nf && (group==2 || group==3)) return false; // RCL/RCR
            } else if (op==0xf6 || op==0xf7) {
                if (group>3 || (nf && group==2)) return false;
            } else if (op!=0xaf && ((op!=0xfe && op!=0xff) || group>1)) return false;
        }
        if (pp==1) put(0x66);
        put(0x40|((p1>>4)&8)|((~p0>>5)&7));
        if (select || op==0xaf) put(0x0f);
        put(set ? op+0x50 : op);
        return true;
    }

    bool build(Bytes bytes) {
        unsigned prefix=0,mandatory=0;
        bool count16=false;
        while (prefix<bytes.size()) {
            const auto byte=bytes[prefix];
            if ((byte==0x66 || byte==0xf2 || byte==0xf3) && !mandatory) mandatory=byte;
            else if (mandatory==0x66 && byte==0xf3) { mandatory=byte; count16=true; }
            else if (byte==0x67 && !pos) put(0x67);
            else break;
            ++prefix;
        }
        const auto code=bytes.subspan(prefix);
        if (code.size()<3) return false;
        unsigned first;
        if (code[0]==0xd5) {
            if (!rex2(code,mandatory,count16)) return false;
            first=3;
        } else if (code[0]==0x62 && code.size()>=6 && !mandatory) {
            if (!evex(code)) return false;
            first=5;
        } else return false;
        if (pos>prefix+first) return false;
        extra=prefix+first-pos;
        for (auto byte:code.subspan(first)) put(byte);
        return true;
    }

    int id(const ZydisDecodedOperand &op) const {
        const int base=gpr_number(op.reg.value);
        if (base<0) return -1;
        switch (op.encoding) {
        case ZYDIS_OPERAND_ENCODING_MODRM_REG: return base|r;
        case ZYDIS_OPERAND_ENCODING_MODRM_RM:
        case ZYDIS_OPERAND_ENCODING_OPCODE: return base|b;
        case ZYDIS_OPERAND_ENCODING_NDSNDD: return base|(v&16);
        default: return base; // implicit CL
        }
    }

    int index(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &op) const {
        const int base=gpr_number(op.mem.index);
        if (!x || !(ins.attributes&ZYDIS_ATTRIB_HAS_SIB)) return base;
        // X4=1 makes an otherwise missing index 4 denote R20.
        return (base<0 ? 4 : base)|16;
    }

    bool equal_gprs(const ZydisDecodedOperand *ops) const {
        return ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
               id(ops[0])>=0 && id(ops[0])==id(ops[1]);
    }

    void vector_effect(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops,ApxVector &q) const {
        // Vector numbers are already exact. Only use the legacy instruction
        // for the lane layout, then recover full GPR numbers by operand role.
        if (mask) return;
        if (!q.lanes) {q.lanes=xmm_use_lanes(ins,ops,q.id);return;}
        if (ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(ops[0].reg.value)!=int(q.id)) return;
        const auto write=xmm_write(ins,ops,q.lanes);
        if (!write.known || write.masked) return;
        q.affected=write.affected;
        q.zero=write.zero;
        unsigned n=0;
        using Role=ApxVector::Role;
        const auto add=[&](Role role,unsigned reg,unsigned width) {
            if (n==q.inputs.size() || reg>=32) return false;
            q.inputs[n++]={role,reg,width};
            return true;
        };
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            if (!write.inputs[i]) continue;
            const auto &op=ops[i];
            if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int vec=xmm_id(op.reg.value);
                if (vec>=0) {if (!add(Role::Vector,vec,write.inputs[i])) return;}
                else if (!add(Role::Integer,id(op),op.size)) return;
            } else if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const int base=gpr_number(op.mem.base),idx=index(ins,op);
                if (base<0 && idx<0) return;
                if (base>=0 && !add(Role::Base,base|b,ins.address_width)) return;
                if (idx>=0 && !add(Role::Index,idx,ins.address_width)) return;
                q.memory_lanes=write.inputs[i];
                switch (ins.mnemonic) {
                case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_CVTSI2SD:
                case ZYDIS_MNEMONIC_VCVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SD:
                case ZYDIS_MNEMONIC_VCVTUSI2SS: case ZYDIS_MNEMONIC_VCVTUSI2SD:
                    q.memory_lanes=op.size==64 ? 3 : 1;
                    break;
                default: break;
                }
                if (broadcast) q.memory_lanes=op.size==64 ? 3 : 1;
                q.memory_lanes&=op.size>=128 ? 15u : (1u<<(op.size/32))-1;
            } else return;
        }
        q.known=true;
    }

    // Intel APX 3.1.2.4, 3.1.3. The legacy body describes operand locations.
    // Its read/write actions alone do not describe a promoted instruction.
    ApxWrites effects(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) const {
        ApxWrites out;
        if (ins.operand_count_visible==1 && (ins.mnemonic==ZYDIS_MNEMONIC_DIV ||
            ins.mnemonic==ZYDIS_MNEMONIC_IDIV || ins.mnemonic==ZYDIS_MNEMONIC_MUL ||
            ins.mnemonic==ZYDIS_MNEMONIC_IMUL)) {
            // Byte forms write AX including AH. Wider forms write
            // equal-width slices of RDX and RAX, never their r/m input.
            out.gprs=ops[0].size==8 ? 1u : (1u|4u);
            out.bits=ops[0].size==8 ? 16 : ops[0].size;
            return out;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH || ins.mnemonic==ZYDIS_MNEMONIC_POP) {
            out.gprs=1u<<4;
            out.bits=ops[0].size;
            const int size=pair ? 16 : out.bits/8;
            const auto reg=id(ops[0]);
            // APX 355828-007, 9.1.3 and 9.3.3. PUSH2 saves V then B.
            // POP2 reads V then B, starting from the lower address.
            if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
                out.memory=true;
                out.memory_bytes=size;
                out.stack_top=reg;
                if (pair) out.stack_next=v;
                out.stack_adjust=-size;
            } else {
                out.stack_top=pair ? v : reg;
                if (pair) out.stack_next=reg;
                out.gprs|=1u<<reg;
                if (pair) out.gprs|=1u<<v;
                if (reg!=4) out.stack_adjust=size; // POP RSP replaces the pointer
            }
            return out;
        }
        out.zero_upper=ndd || zu || cf;
        if (ins.operand_count_visible==2) {
            out.zero_result=((ins.mnemonic==ZYDIS_MNEMONIC_SUB || ins.mnemonic==ZYDIS_MNEMONIC_XOR) &&
                             equal_gprs(ops)) ||
                            (ins.mnemonic==ZYDIS_MNEMONIC_AND && ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                             !ops[1].imm.value.u);
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
                   ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) out.zero_result=!ops[2].imm.value.u;
        if (ndd) {
            out.bits=ops[0].size;
            out.gprs=1u<<v;
        }
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &op=ops[i];
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 &&
                (op.mem.type==ZYDIS_MEMOP_TYPE_MEM || op.mem.type==ZYDIS_MEMOP_TYPE_AGEN) &&
                gpr_number(op.mem.base)>=0) {
                auto &address=out.address;
                address.base=gpr_number(op.mem.base)|b;
                if (const auto idx=index(ins,op);idx>=0) {
                    address.index=idx;
                    address.scale=1u<<ins.raw.sib.scale;
                }
                address.displacement=op.mem.disp.value;
                address.lea64=ins.mnemonic==ZYDIS_MNEMONIC_LEA && ops[0].size==64;
            }
            // NDD turns the legacy destination into a source. Retain the
            // effective address but never apply its old write actions.
            if (ndd) continue;
            if (reverse ? i!=1 : !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                out.memory=true;
                // Every explicit store in this subset is bounded by the
                // decoded memory width. A mask can only reduce that region.
                if (op.mem.type==ZYDIS_MEMOP_TYPE_MEM && !(op.size%8)) out.memory_bytes=op.size/8;
            }
            if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            if (const auto dest=id(op);dest>=0) {
                out.bits=op.size;
                out.gprs|=1u<<dest;
                out.conditional=(!cf && (op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) ||
                    (ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && shifts(ins.opcode));
            } else if (op.reg.value>=ZYDIS_REGISTER_XMM0 && op.reg.value<=ZYDIS_REGISTER_ZMM31)
                out.vectors|=1u<<ZydisRegisterGetId(op.reg.value);
        }
        // An unknown K1-K7 mask can suppress any memory update or
        // select an old lane. Keep the clobber, never a proven copy.
        if (ndd || mask) return out;
        if (!movbe && ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2) {
            auto &move=out.move;
            move.bits=ops[0].size;
            if (ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && id(ops[1])>=0)
                move.source=id(ops[1]);
            if (ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                move.immediate=ops[1].imm.value.u&(UINT64_MAX>>(64-move.bits));
        } else if (ins.operand_count_visible>=2) {
            // EVEX may include an unmasked opmask operand between the
            // destination and its source. No arithmetic or conversion.
            const auto &src=ops[ins.operand_count_visible-1];
            const auto m=ins.mnemonic;
            const bool transfer=m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_VMOVD ||
                                m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ;
            const bool scalar=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                              m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD;
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                auto &move=out.move;
                if (transfer && out.vectors && id(src)>=0 && (src.size==32 || src.size==64)) {
                    move.bits=src.size;
                    move.source=id(src);
                } else if (((transfer && out.gprs) || ((transfer || scalar) && out.memory)) &&
                           (ops[0].size==32 || ops[0].size==64) && xmm_id(src.reg.value)>=0) {
                    move.bits=ops[0].size;
                    move.vector=xmm_id(src.reg.value);
                }
            }
        }
        return out;
    }
};

} // namespace

std::string_view apx_gpr_name(unsigned id,unsigned width) {
    if (id>=32 || (width!=8 && width!=16 && width!=32 && width!=64)) return {};
    if (id<16) {
        const auto reg=width==64 ? ZYDIS_REGISTER_RAX+id : width==32 ? ZYDIS_REGISTER_EAX+id :
                       width==16 ? ZYDIS_REGISTER_AX+id : id<4 ? ZYDIS_REGISTER_AL+id : ZYDIS_REGISTER_SPL+id-4;
        return ZydisRegisterGetString(ZydisRegister(reg));
    }
    static const auto names=[] {
        std::array<std::array<std::string,4>,16> table;
        for (unsigned n=0;n<table.size();++n) {
            const auto name="r"+std::to_string(n+16);
            table[n]={name,name+"d",name+"w",name+"b"};
        }
        return table;
    }();
    return names[id-16][width==64 ? 0 : width==32 ? 1 : width==16 ? 2 : 3];
}

namespace {
std::string hexadecimal(std::uint64_t value) {
    char digits[16];
    auto end=std::to_chars(digits,digits+sizeof(digits),value,16).ptr;
    return "0x"+std::string(digits,end);
}

std::string memory(const Form &form,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &op,
                   std::optional<std::uint64_t> absolute) {
    std::string result;
    if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && !address_hint(ins)) {
        switch (op.size) {
        case 8: result="byte ptr "; break;
        case 16: result="word ptr "; break;
        case 32: result="dword ptr "; break;
        case 64: result="qword ptr "; break;
        case 128: result="xmmword ptr "; break;
        case 256: result="ymmword ptr "; break;
        case 512: result="zmmword ptr "; break;
        }
    }
    if (absolute) return result+'['+hexadecimal(*absolute)+']';
    std::string address;
    const int base=gpr_number(op.mem.base);
    if (base>=0) address=apx_gpr_name(base|form.b,ins.address_width);
    // With X4=1, an otherwise absent SIB index 4 denotes r20. Use the
    // encoded index and scale even if the old decoder found no index.
    if (form.x && (ins.attributes&ZYDIS_ATTRIB_HAS_SIB)) {
        if (!address.empty()) address+='+';
        address+=apx_gpr_name(form.index(ins,op),ins.address_width);
        if (ins.raw.sib.scale) address+="*"+std::to_string(1u<<ins.raw.sib.scale);
    } else if (op.mem.index!=ZYDIS_REGISTER_NONE) {
        if (!address.empty()) address+='+';
        address+=ZydisRegisterGetString(op.mem.index);
        if (op.mem.scale>1) address+="*"+std::to_string(op.mem.scale);
    }
    const auto disp=op.mem.disp.value;
    if (disp<0) address+="-"+hexadecimal(0-std::uint64_t(disp));
    else if (disp || address.empty()) {
        if (!address.empty()) address+='+';
        address+=hexadecimal(disp);
    }
    return result+'['+address+']';
}

std::string mnemonic(const Form &form,const ZydisDecodedInstruction &ins) {
    if (form.movbe) return "movbe";
    if (form.scc>=0) {
        constexpr std::string_view conditions[]={"o","no","b","ae","e","ne","be","a",
                                                 "s","ns","t","f","l","ge","le","g"};
        std::string name=ins.mnemonic==ZYDIS_MNEMONIC_CMP ? "ccmp" : "ctest";
        name+=conditions[form.scc];
        name+=" {dfv=";
        for (const auto &[bit,flag]:{std::pair{8u,"of"},{4u,"sf"},{2u,"zf"},{1u,"cf"}})
            if (form.dfv&bit) {
                if (name.back()!='=') name+=',';
                name+=flag;
            }
        name+='}';
        return name;
    }
    std::string name=ZydisMnemonicGetString(ins.mnemonic);
    if (form.enhanced) name[name.size()-3]='x';
    if (form.pair) name+='2';
    if (form.ppx) name+='p';
    if (form.cf) name.insert(0,"cf");
    if (form.zu) name.insert(ins.mnemonic==ZYDIS_MNEMONIC_IMUL ? 4 : 3,"zu");
    if (form.nf) name.insert(0,"{nf} ");
    return name;
}

std::uint32_t possible_flags(const Form &form,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    using namespace xref::conditions;
    if (form.enhanced) {
        // CF, PF, ZF, SF, OF in increasing bit order. A self comparison
        // can still be unordered because a floating operand can be NaN.
        const bool same=ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[0].reg.value==ops[1].reg.value;
        constexpr auto unordered=1u<<0b11011,equal=1u<<0b11100,less=1u<<0b10001,greater=1u;
        return unordered|equal|(same ? 0 : less|greater);
    }
    const auto &flags=*ins.cpu_flags;
    auto computed=matching(flags.set_0|flags.set_1,flags.set_1);
    if (ins.mnemonic==ZYDIS_MNEMONIC_NEG) computed&=cf^zf;
    if (ins.mnemonic==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
        ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[2].imm.value.u<=1) computed&=~(of|cf);
    if (ins.operand_count_visible==2)
        computed=binary_states(computed,ins.mnemonic,ops[0].size,ops[1],form.equal_gprs(ops));
    if (form.scc<0 || form.scc==10) return computed;
    // CCMP/CTEST copy default CF to PF. Keep both outcomes when the
    // source condition is unknown, including any correlations.
    const auto fallback=1u<<((form.dfv<<1)|(form.dfv&1));
    return form.scc==11 ? fallback : fallback|computed;
}
} // namespace

ApxInstruction decode_apx(Bytes bytes,std::uint64_t va,std::string *text,ApxWrites *writes,ApxVector *vector) {
    ApxInstruction result;
    if (bytes.size()>=11 && bytes[0]==0xd5 && !bytes[1] && bytes[2]==0xa1) {
        // Intel 355828-007, 3.1.3.3. This is a VA, not a relative
        // immediate and not a memory reference. No 66/67, W or REX2
        // extension bits are legal on this encoding.
        result.length=11;
        result.transfer=ApxInstruction::Transfer::AbsoluteJump;
        for (unsigned i=0;i<8;++i) result.absolute_target|=std::uint64_t(bytes[3+i])<<(i*8);
        if (text) *text="jmpabs "+hexadecimal(result.absolute_target);
        if (writes) *writes={};
        return result;
    }
    Form form;
    if (!form.build(bytes.first(std::min<std::size_t>(bytes.size(),15)))) return {};
    const auto &decoder=intel_decoder();
    ZydisDecodedInstruction ins;
    ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
    if (!decoder.read(std::span(form.body).first(form.pos),ins,ops) || !ins.operand_count_visible ||
        (form.reverse && ins.operand_count_visible!=2) || ins.length+form.extra>15) return {};
    if (form.broadcast && (ins.avx.broadcast.mode<ZYDIS_BROADCAST_MODE_1_TO_2 ||
                           ins.avx.broadcast.mode>ZYDIS_BROADCAST_MODE_1_TO_64)) return {};
    if (form.mask && (ins.operand_count_visible<3 || ops[1].encoding!=ZYDIS_OPERAND_ENCODING_MASK ||
                      ins.avx.mask.reg!=ZYDIS_REGISTER_K0+form.mask ||
                      ins.avx.mask.mode!=(form.zero_mask ? ZYDIS_MASK_MODE_ZEROING : ZYDIS_MASK_MODE_MERGING)))
        return {};
    ins.length=static_cast<std::uint8_t>(ins.length+form.extra);
    result.length=ins.length;
    if (vector) form.vector_effect(ins,ops,*vector);
    if (ins.mnemonic==ZYDIS_MNEMONIC_CALL || ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible!=1 || ops[0].size!=64) return {};
        result.transfer=ins.mnemonic==ZYDIS_MNEMONIC_CALL ?
            ApxInstruction::Transfer::Call : ApxInstruction::Transfer::Jump;
        if (ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto reg=form.id(ops[0]);
            if (reg<0 || reg>=32) return {};
            result.transfer_register=static_cast<std::uint8_t>(reg);
        }
    } else if (writes) *writes=form.effects(ins,ops);
    if (ins.cpu_flags && !form.nf) {
        const auto &flags=*ins.cpu_flags;
        result.flags_defined=flags.modified|flags.set_0|flags.set_1;
        result.flags_written=result.flags_defined|flags.undefined;
        result.enhanced_compare=form.enhanced;
        result.possible_flags=possible_flags(form,ins,ops);
        // Variable shift counts and rotations may leave flags unchanged.
        if (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT &&
            shifts(ins.opcode)) result.flags_defined=0;
    }
    if (text) {
        *text=mnemonic(form,ins);
        if (form.ndd) {
            *text+=' ';
            *text+=apx_gpr_name(form.v,ops[0].size);
        }
    }
    bool first=!form.ndd;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &op=ops[form.reverse ? 1-i : i];
        if (op.encoding==ZYDIS_OPERAND_ENCODING_MASK) {
            if (text && form.mask) {
                *text+=" {";
                *text+=ZydisRegisterGetString(ins.avx.mask.reg);
                *text+=form.zero_mask ? "} {z}" : "}";
            }
            continue;
        }
        if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const bool extended_index=form.x && (ins.attributes&ZYDIS_ATTRIB_HAS_SIB);
            ZyanU64 absolute;
            if (!extended_index && ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&ins,&op,va,&absolute))) {
                result.reference=absolute;
                result.address=ins.mnemonic==ZYDIS_MNEMONIC_LEA;
            }
        }
        if (!text) continue;
        *text+=first ? " " : ", ";
        first=false;
        if (op.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            *text+=memory(form,ins,op,result.reference);
            if (form.broadcast) *text+="{1to"+std::to_string(2u<<(ins.avx.broadcast.mode-ZYDIS_BROADCAST_MODE_1_TO_2))+"}";
        } else if (op.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const int id=form.id(op);
            if (id>=0) *text+=apx_gpr_name(id,op.size);
            else *text+=ZydisRegisterGetString(op.reg.value);
        } else if (op.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if (op.imm.is_signed && op.imm.value.s<0) *text+="-"+hexadecimal(0-op.imm.value.u);
            else *text+=hexadecimal(op.imm.value.u);
        } else return {};
    }
    if (text && form.sae) *text+=", {sae}";
    return result;
}
} // namespace dfa::native
