#include "native_local.hpp"
#include "native_decode.hpp"
#include "native_flow.hpp"
#include "native_function.hpp"
#include "native_xref_decode.hpp"
extern "C" {
#include "Zydis.h"
}
#include <array>
#include <bit>


namespace dfa::native {
// Enumerate the leaves of a short, forward-only decision tree. Shared
// instruction bytes must decode at the same boundaries on every path.
struct ReturnPaths {
    static constexpr unsigned depth=3;
    std::array<std::uint16_t,256> owner{};
    std::array<NativeLine,depth> branches;
    unsigned mask=0,count=0;
    bool defined=false,zero_extend_al=false;
    enum class Stop { Other, OpaqueSibling };
    Stop stop=Stop::Other;
    bool taken(unsigned step) const { return mask & (1u<<(depth-1-step)); }
    bool next() {
        mask+=1u<<(depth-count);
        count=0;
        defined=zero_extend_al=false;
        stop=Stop::Other;
        return mask<(1u<<depth);
    }
};
struct OriginCache::Data {
    struct Instruction {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand op[ZYDIS_MAX_OPERAND_COUNT];
    };
    struct LiteralWrite {
        // Symbolic entry register + offset in a FrameEffect. An exact
        // path-entry coordinate once materialized in StackHistory.
        std::uint64_t value=0;
        std::int64_t offset=0;
        std::uint32_t writer=0;
        ZydisRegister base=ZYDIS_REGISTER_NONE;
        unsigned char bytes=0;
    };
    struct FrameEffect {
        enum Kind { Reset, Convention, Private, DropBase } kind=Reset;
        std::int64_t start=0,bytes=-1;
    };
    struct Call {
        std::uint32_t ip=UINT32_MAX;
        bool has_bp=false;
        FrameEffect effect;
    };
    static constexpr unsigned call_bits=6,bits=8;
    static unsigned index(std::uint32_t ip,unsigned width) {return (ip*2654435769u)>>(32-width);}
    std::array<Call,1u<<call_bits> calls;
    struct LiteralMemo {
        std::uint32_t ip=UINT32_MAX;
        bool has_bp=false;
        LiteralWrite literal{};
    };
    // An explicit origin query pays for its first proof, not ordinary
    // frame lookups. A cached empty receipt is a checked negative.
    std::unique_ptr<std::array<LiteralMemo,1u<<call_bits>> literals;
    // Keep tags together so a first query only touches the instructions
    // it really decodes. Zero is empty, a valid tag is its RVA plus one.
    std::array<std::uint32_t,1u<<bits> tags{};
    std::array<Instruction,1u<<bits> decoded;
};
OriginCache::OriginCache()=default;
OriginCache::~OriginCache()=default;

namespace {
using Instruction=OriginCache::Data::Instruction;
using LiteralWrite=OriginCache::Data::LiteralWrite;
struct Decoder {
    OriginCache::Data *cache=nullptr;
    Decoder()=default;
    explicit Decoder(OriginCache *owner) {
        if (!owner) return;
        if (!owner->data) owner->data=std::make_unique_for_overwrite<OriginCache::Data>();
        cache=owner->data.get();
    }
    bool read(const Image &image, std::uint32_t ip, Instruction &out) const {
        const auto index=OriginCache::Data::index(ip,OriginCache::Data::bits);
        if (cache && ip!=UINT32_MAX && cache->tags[index]==ip+1) {
            out=cache->decoded[index];
            return true;
        }
        // Hidden operands matter to provenance, including implicit writes.
        const auto bytes=image.at(ip,true);
        if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),
                                                                 &out.ins,out.op))) return false;
        if (cache) {
            cache->decoded[index]=out;
            cache->tags[index]=ip+1;
        }
        return true;
    }
    std::string format(const Instruction &i, std::uint64_t va) const {
        std::array<char, 256> buf{};
        if (!ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&intel_decoder().formatter, &i.ins, i.op, i.ins.operand_count_visible,
                                                          buf.data(), buf.size(), va, nullptr)))
            return "(unformatted)";
        return buf.data();
    }
};
ZydisRegister gpr(std::string_view name) {
    static const auto names=[] {
        std::array<std::pair<std::string_view,ZydisRegister>,ZYDIS_REGISTER_R15-ZYDIS_REGISTER_AL+1> table;
        for (unsigned i=0;i<table.size();++i) {
            const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_AL+i);
            table[i]={ZydisRegisterGetString(reg),reg};
        }
        std::sort(table.begin(),table.end());
        return table;
    }();
    const auto it=std::lower_bound(names.begin(),names.end(),name,[](const auto &v,std::string_view key) {
        return v.first<key;
    });
    return it!=names.end() && it->first==name ? it->second : ZYDIS_REGISTER_NONE;
}
std::string_view predicate(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_JZ:
        return "ZF = 1";
    case ZYDIS_MNEMONIC_JNZ:
        return "ZF = 0";
    case ZYDIS_MNEMONIC_JS:
        return "SF = 1";
    case ZYDIS_MNEMONIC_JNS:
        return "SF = 0";
    case ZYDIS_MNEMONIC_JB:
        return "CF = 1";
    case ZYDIS_MNEMONIC_JNB:
        return "CF = 0";
    case ZYDIS_MNEMONIC_JBE:
        return "CF = 1 or ZF = 1";
    case ZYDIS_MNEMONIC_JNBE:
        return "CF = 0 and ZF = 0";
    case ZYDIS_MNEMONIC_JL:
        return "SF != OF";
    case ZYDIS_MNEMONIC_JNL:
        return "SF = OF";
    case ZYDIS_MNEMONIC_JLE:
        return "ZF = 1 or SF != OF";
    case ZYDIS_MNEMONIC_JNLE:
        return "ZF = 0 and SF = OF";
    case ZYDIS_MNEMONIC_JO:
        return "OF = 1";
    case ZYDIS_MNEMONIC_JNO:
        return "OF = 0";
    case ZYDIS_MNEMONIC_JP:
        return "PF = 1";
    case ZYDIS_MNEMONIC_JNP:
        return "PF = 0";
    default:
        return {};
    }
}

ZydisRegister parent(ZydisRegister reg) {
    return enclosing64(reg);
}
bool writes(const ZydisDecodedOperand &op,ZydisRegister root) {
    return op.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(op.reg.value)==root &&
           (op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE);
}
// One bit per byte of RAX. A write to EAX also zeroes the upper four bytes.
unsigned accumulator_bytes(ZydisRegister r) {
    switch (r) {
    case ZYDIS_REGISTER_AL: return 1;
    case ZYDIS_REGISTER_AH: return 2;
    case ZYDIS_REGISTER_AX: return 3;
    case ZYDIS_REGISTER_EAX: return 15;
    case ZYDIS_REGISTER_RAX: return 255;
    default: return 0;
    }
}
bool binary_update(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_IMUL:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: return true;
    default: return false;
    }
}
bool shift_or_rotate(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR ||
           m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR;
}
bool carry_rotate(ZydisMnemonic m) { return m == ZYDIS_MNEMONIC_RCL || m == ZYDIS_MNEMONIC_RCR; }
bool funnel_shift(ZydisMnemonic m) { return m == ZYDIS_MNEMONIC_SHLD || m == ZYDIS_MNEMONIC_SHRD; }
struct ShiftCount {
    unsigned masked = 0, effective = 0;
    bool immediate = false;
};
ShiftCount shift_count(const Instruction &op) {
    const auto &count = op.op[op.ins.operand_count_visible - 1];
    if (count.type != ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto width = op.op[0].size;
    const auto masked = static_cast<unsigned>(count.imm.value.u) & (width == 64 ? 63u : 31u);
    unsigned effective = masked;
    if (carry_rotate(op.ins.mnemonic)) effective %= width + 1;
    else if (op.ins.mnemonic == ZYDIS_MNEMONIC_ROL || op.ins.mnemonic == ZYDIS_MNEMONIC_ROR) effective %= width;
    return {masked, effective, true};
}
enum class ShiftWrite { Written, Possible, Unchanged };
// The destination bits of the legacy in-place shifts depend on the effective
// count. A 32-bit destination also zeroes the upper half on a zero count.
ShiftWrite shift_write(const Instruction &op) {
    const auto m=op.ins.mnemonic;
    if (!shift_or_rotate(m) && !carry_rotate(m) && !funnel_shift(m)) return ShiftWrite::Written;
    const auto count=shift_count(op);
    if (!count.immediate) return ShiftWrite::Possible;
    if (!count.effective) return ShiftWrite::Unchanged;
    return funnel_shift(m) && count.effective>op.op[0].size ? ShiftWrite::Possible : ShiftWrite::Written;
}
bool opaque(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_SYSCALL: case ZYDIS_CATEGORY_SYSRET: case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSTEM: case ZYDIS_CATEGORY_UINTR: case ZYDIS_CATEGORY_VTX: case ZYDIS_CATEGORY_SGX:
        return true;
    default: return ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                    ins.mnemonic==ZYDIS_MNEMONIC_XABORT;
    }
}

// Identify the portion copied by a MOV, including the zero extension of
// a 32-bit destination. Some high bytes have no standalone x86 register.
ZydisRegister register_part(ZydisRegister source,unsigned bits,unsigned byte_offset=0) {
    const auto root=parent(source);
    if (root<ZYDIS_REGISTER_RAX || root>ZYDIS_REGISTER_R15 ||
        byte_offset*8+bits>ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,source)) return ZYDIS_REGISTER_NONE;
    const unsigned id=root-ZYDIS_REGISTER_RAX;
    if (byte_offset) return byte_offset==1 && bits==8 && id<4 ?
        static_cast<ZydisRegister>(ZYDIS_REGISTER_AH+id) : ZYDIS_REGISTER_NONE;
    if (bits==8 && source>=ZYDIS_REGISTER_AH && source<=ZYDIS_REGISTER_BH) return source;
    if (bits==8) return static_cast<ZydisRegister>(id<4 ? ZYDIS_REGISTER_AL+id : ZYDIS_REGISTER_SPL+id-4);
    if (bits==16) return static_cast<ZydisRegister>(ZYDIS_REGISTER_AX+id);
    if (bits==32) return static_cast<ZydisRegister>(ZYDIS_REGISTER_EAX+id);
    return bits==64 ? root : ZYDIS_REGISTER_NONE;
}

struct Frame {
    static constexpr auto unknown=INT64_MIN;
    std::int64_t sp=0, bp=unknown;
    bool entry_coordinates=true;
    bool assumes_call_frame=false;
    // The queried load and its forward pass refer to the same instruction.
    // Keep its effective address, without retaining every GPR at every IP.
    std::int64_t memory=unknown;
    std::int64_t value(ZydisRegister r) const {
        return r==ZYDIS_REGISTER_RSP ? sp : r==ZYDIS_REGISTER_RBP ? bp : unknown;
    }
};
bool stack_address_operand(const Instruction &op,const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.address_width==64 &&
           (v.mem.type==ZYDIS_MEMOP_TYPE_MEM || v.mem.type==ZYDIS_MEMOP_TYPE_AGEN) &&
           v.mem.segment!=ZYDIS_REGISTER_FS && v.mem.segment!=ZYDIS_REGISTER_GS &&
           v.mem.base>=ZYDIS_REGISTER_RAX && v.mem.base<=ZYDIS_REGISTER_R15;
}
struct StackValue {
    enum Kind { Unknown, Offset, Number } kind=Unknown;
    std::int64_t low=0,high=0;
    unsigned stride_shift=0;
    bool operator==(const StackValue &) const = default;
    std::int64_t slot() const { return kind==Offset && low==high ? low : Frame::unknown; }
    StackValue shifted(std::int64_t delta) const { return {kind,low+delta,high+delta,stride_shift}; }
};
struct StackRegisters {
    std::array<StackValue,16> values{};
    StackValue get(const Frame &frame,ZydisRegister reg) const {
        const auto root=parent(reg);
        if (root<ZYDIS_REGISTER_RAX || root>ZYDIS_REGISTER_R15) return {};
        if (root==ZYDIS_REGISTER_RSP || root==ZYDIS_REGISTER_RBP) {
            const auto at=frame.value(root);
            return reg==root && at!=Frame::unknown ? StackValue{StackValue::Offset,at,at} : StackValue{};
        }
        const auto value=values[root-ZYDIS_REGISTER_RAX];
        if (reg==root || (value.kind==StackValue::Number && ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,reg)==32))
            return value;
        return {};
    }
    StackValue address(const Frame &frame,const Instruction &op,const ZydisDecodedOperand &v) const {
        if (!stack_address_operand(op,v)) return {};
        auto base=get(frame,v.mem.base);
        if (base.kind==StackValue::Unknown) return {};
        if (v.mem.index!=ZYDIS_REGISTER_NONE) {
            const auto index=get(frame,v.mem.index);
            if (index.kind!=StackValue::Number || !v.mem.scale) return {};
            if (index.low!=index.high) {
                const auto shift=index.stride_shift+std::countr_zero(unsigned(v.mem.scale));
                base.stride_shift=base.low==base.high ? shift : std::min(base.stride_shift,shift);
            }
            base.low+=index.low*v.mem.scale;
            base.high+=index.high*v.mem.scale;
        }
        return base.shifted(v.mem.disp.value);
    }
    StackValue assignment(const Frame &frame,const Instruction &op,StackValue memory) const {
        const auto &dst=op.op[0];
        if (!op.ins.operand_count_visible || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (dst.size!=32 && dst.size!=64) || !(dst.actions&ZYDIS_OPERAND_ACTION_WRITE) ||
            (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
        const auto &src=op.op[1];
        StackValue next;
        switch (op.ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV:
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) next=get(frame,src.reg.value);
            else if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto n=dst.size==32 ? std::uint32_t(src.imm.value.u) : src.imm.value.u;
                if (n<=UINT32_MAX) next={StackValue::Number,std::int64_t(n),std::int64_t(n)};
            }
            break;
        case ZYDIS_MNEMONIC_LEA: next=memory; break;
        case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
            next=get(frame,dst.reg.value).shifted(op.ins.mnemonic==ZYDIS_MNEMONIC_INC ? 1 : -1);
            break;
        case ZYDIS_MNEMONIC_MOVZX:
            if (src.size==8 || src.size==16) next={StackValue::Number,0,(1<<src.size)-1};
            break;
        case ZYDIS_MNEMONIC_AND:
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto mask=dst.size==32 ? std::uint32_t(src.imm.value.u) : src.imm.value.u;
                if (mask<=UINT32_MAX)
                    next={StackValue::Number,0,std::int64_t(mask),mask ? unsigned(std::countr_zero(mask)) : 0u};
            }
            break;
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB:
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto delta=std::int64_t(static_cast<std::int32_t>(src.imm.value.u));
                next=get(frame,dst.reg.value).shifted(op.ins.mnemonic==ZYDIS_MNEMONIC_ADD ? delta : -delta);
                break;
            }
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_ADD) break;
            [[fallthrough]];
        case ZYDIS_MNEMONIC_XOR:
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) next={StackValue::Number,0,0};
            break;
        default: break;
        }
        // A partial pointer or a wrapped index cannot prove a stack location.
        if ((next.kind==StackValue::Offset && dst.size!=64) ||
            (next.kind==StackValue::Number && (next.low<0 || next.high>UINT32_MAX))) return {};
        return next;
    }
};
bool call_to_next(const ZydisDecodedInstruction &ins) {
    return ins.meta.category==ZYDIS_CATEGORY_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
           ins.operand_width==64 && ins.raw.imm[0].is_relative && ins.raw.imm[0].value.s==0;
}
enum class CallEffect { Preserved, Convention, DefinedReturn, Unproved };
struct CallWalk {
    std::array<std::uint32_t,4> entries;
    unsigned remaining=128;
};
// A small, query-local witness recorded from the original decoded operations.
// It records physical read definitions that feed the result, not their values.
struct LeafReads {
    enum class Transfer : std::uint8_t { Load, Mov, Or, Multiply, ShiftLeft };
    struct Step {
        std::uint32_t ip;
        std::int32_t displacement;
        ZydisMnemonic mnemonic;
        ZydisRegister reg;
        Transfer transfer;
        std::uint8_t dst,src,width,operand;
    };
    std::array<Step,12> trace;
    unsigned touched=0,count=0,steps=0;
    ZydisRegister base=ZYDIS_REGISTER_NONE;
    bool valid=true;
    static constexpr unsigned invalid=16;
    static unsigned index(ZydisRegister reg) {
        const auto root=parent(reg);
        return root>=ZYDIS_REGISTER_RAX && root<=ZYDIS_REGISTER_R15 && root!=ZYDIS_REGISTER_RSP
            ? unsigned(root-ZYDIS_REGISTER_RAX) : invalid;
    }
    static std::uint64_t low(unsigned bits) {
        return bits==64 ? UINT64_MAX : (std::uint64_t{1}<<bits)-1;
    }
    bool add(std::uint32_t ip,const Instruction &op) {
        if (++steps>12) return false;
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_RET || m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) return true;
        if (op.ins.operand_count_visible!=2) return false;
        const auto &to=op.op[0], &from=op.op[1];
        if (to.type!=ZYDIS_OPERAND_TYPE_REGISTER || (to.size!=32 && to.size!=64) ||
            !(to.actions&ZYDIS_OPERAND_ACTION_WRITE) || (to.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return false;
        const auto dst=index(to.reg.value);
        if (dst==invalid) return false;
        for (unsigned i=2;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.reg.value!=ZYDIS_REGISTER_RFLAGS ||
                (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) return false;
        }
        auto step=Step{ip,0,m,to.reg.value,Transfer::Load,static_cast<std::uint8_t>(dst),0,
                       static_cast<std::uint8_t>(to.size),static_cast<std::uint8_t>(from.size)};
        if (from.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto reg=from.mem.base;
            const auto slot=index(reg);
            const auto offset=from.mem.disp.value;
            if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX &&
                 m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSXD) ||
                slot==invalid || (touched&(1u<<slot)) || op.ins.address_width!=64 || reg!=parent(reg) ||
                from.mem.segment!=ZYDIS_REGISTER_DS || from.mem.index!=ZYDIS_REGISTER_NONE ||
                (base!=ZYDIS_REGISTER_NONE && base!=reg) ||
                !(from.actions&ZYDIS_OPERAND_ACTION_READ) || (from.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                (from.size!=8 && from.size!=16 && from.size!=32 && from.size!=64) ||
                from.size>to.size || (m==ZYDIS_MNEMONIC_MOV && from.size!=to.size) ||
                offset<0 || offset>INT32_MAX) return false;
            base=reg;
            step.displacement=static_cast<std::int32_t>(offset);
        } else if (from.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto src=index(from.reg.value);
            if (src==invalid || from.size!=to.size || !(from.actions&ZYDIS_OPERAND_ACTION_READ)) return false;
            switch (m) {
            case ZYDIS_MNEMONIC_MOV: step.transfer=Transfer::Mov; break;
            case ZYDIS_MNEMONIC_OR: step.transfer=Transfer::Or; break;
            case ZYDIS_MNEMONIC_IMUL: step.transfer=Transfer::Multiply; break;
            default: return false;
            }
            step.src=static_cast<std::uint8_t>(src);
        } else if (from.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && m==ZYDIS_MNEMONIC_SHL) {
            const auto shift=shift_count(op).masked;
            if (!shift || shift>=to.size) return false;
            step.transfer=Transfer::ShiftLeft;
            step.operand=static_cast<std::uint8_t>(shift);
        } else return false;
        trace[count++]=step;
        touched|=1u<<dst;
        return true;
    }
    // A single full physical definition, rooted in an unchanged callee
    // entry value. No result ABI or signedness is inferred here.
    const Step *full_entry_copy(ZydisRegister reg) const {
        if (!valid) return nullptr;
        const Step *writer=nullptr;
        unsigned prior=0;
        const auto target=index(reg);
        for (unsigned n=0;n<count;++n) {
            const auto &s=trace[n];
            if (s.dst==target) {
                const auto src=s.transfer==Transfer::Load ? index(base) : s.src;
                if (writer || s.width!=64 || s.operand!=64 || s.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                    (s.transfer!=Transfer::Mov && s.transfer!=Transfer::Load) ||
                    src==invalid || src==target || (prior&(1u<<src))) return nullptr;
                writer=&s;
            }
            prior|=1u<<s.dst;
        }
        return writer;
    }

    unsigned live_reads(unsigned result_width) const {
        std::array<std::uint64_t,16> demand{};
        demand[0]=low(result_width);
        unsigned reads=0;
        for (unsigned i=count;i;) {
            const auto &s=trace[--i];
            // A full 32-bit write clears high RAX-family bits. Only the bits
            // demanded below its true write width can propagate to inputs.
            const auto bits=demand[s.dst]&low(s.width);
            demand[s.dst]=0;
            if (!bits) continue;
            switch (s.transfer) {
            case Transfer::Load:
                if ((bits&low(s.operand)) || s.mnemonic==ZYDIS_MNEMONIC_MOVSX ||
                    s.mnemonic==ZYDIS_MNEMONIC_MOVSXD) reads|=1u<<i;
                break;
            case Transfer::Mov: demand[s.src]|=bits; break;
            case Transfer::Or: demand[s.dst]|=bits; demand[s.src]|=bits; break;
            case Transfer::Multiply: {
                // Demand up to the most significant bit of the requested
                // modulo-width product; higher factors cannot feed lower bits.
                const auto prefix=low(std::bit_width(bits));
                demand[s.dst]|=prefix;
                demand[s.src]|=prefix;
                break;
            }
            case Transfer::ShiftLeft: demand[s.dst]|=bits>>s.operand; break;
            }
        }
        return reads;
    }
    void append(NativeAnswer &out,unsigned limit,std::uint32_t entry,unsigned result_width,
                std::span<const OriginScan::OperandInput> inputs) const {
        if (!valid || out.lines.size()>24) return;
        const auto used=live_reads(result_width);
        if (std::popcount(used)<2 ||
            std::none_of(inputs.begin(),inputs.end(),[&](const auto &input) {return input.reg==base;})) return;
        unsigned existing=0,missing=0;
        for (unsigned n=0;n<count;++n) if (used&(1u<<n)) {
            if (std::any_of(out.lines.begin(),out.lines.end(),[&](const auto &row) {return row.rva==trace[n].ip;}))
                ++existing;
            else
                missing|=1u<<n;
        }
        if (!existing || out.lines.size()+std::popcount(missing)>limit) return;
        for (unsigned n=0;n<count;++n) if (missing&(1u<<n)) {
            const auto &r=trace[n];
            auto text=std::string("callee operand: ")+ZydisMnemonicGetString(r.mnemonic)+" "+
                ZydisRegisterGetString(r.reg)+", mem"+std::to_string(r.operand)+"["+ZydisRegisterGetString(base);
            if (r.displacement) text+="+0x"+hex_rva(static_cast<std::uint32_t>(r.displacement));
            out.lines.push_back({r.ip,std::move(text)+"]",entry});
        }
    }
};
struct CallSite {
    std::span<const std::uint32_t> caller;
    std::uint32_t ip;
    bool reaches_entry, frame_entry;
    bool needs_caller_path=false, assumes_frame=false, unwind_frame=false;
    std::array<std::uint32_t,48> path;
    std::array<std::uint32_t,3> tails;
    unsigned ret=0,tail_count=0,changed=0,defined=0;
    std::int64_t low_sp=0;
    bool returned=false,conditional=false;
    bool want_linear_eax=false,zero_extend_al=false;
    // Explicit RSP coordinate only, not a general call or memory summary.
    bool balance_frame=false;
    ReturnPaths *route=nullptr;
    LeafReads *leaf_reads=nullptr;
    bool want_physical_rdx=false;
    CallSite(std::span<const std::uint32_t> prefix,std::uint32_t call,bool from_entry,bool known_frame=false)
        : caller(prefix),ip(call),reaches_entry(from_entry),frame_entry(from_entry || known_frame) {}
};
CallEffect call_effect(const Decoder &,const Image &,std::uint32_t,const ZydisDecodedInstruction &,ZydisRegister,
                       unsigned result_bytes=0,CallSite *site=nullptr,CallWalk *walk=nullptr,unsigned depth=0,
                       bool check_save=false,LiteralWrite *literal=nullptr);
bool fixed_data_write(const Image &,std::uint32_t,const Instruction &,const ZydisDecodedOperand &);
struct LeafWrites {
    // Relative to RSP on callee entry. Include the pushed return address.
    std::int64_t low=0,high=8;
    bool prove(const Decoder &,const Image &,std::uint32_t,const ZydisDecodedInstruction &);
};

bool fixed_memory_update(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_SBB:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_NOT:
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG:
    case ZYDIS_MNEMONIC_XCHG: case ZYDIS_MNEMONIC_XADD: case ZYDIS_MNEMONIC_CMPXCHG: return true;
    default: return false;
    }
}

struct StackCallBase {
    unsigned index=0;
    ZydisRegister base=ZYDIS_REGISTER_NONE;
    std::int64_t offset=Frame::unknown;
    std::int64_t secondary=Frame::unknown;
    std::int64_t tertiary=Frame::unknown;
};

struct StackHistory {
    struct Write {
        // A negative length is an unknown write, zero is no write.
        std::int64_t address=0, bytes=0;
        int source=-1;
        std::uint16_t element_bytes=0;
        std::uint8_t stride_shift=0;
        bool overlaps(std::int64_t start,std::int64_t end) const {
            if (!bytes || end<=address || start>=address+bytes) return false;
            if (!stride_shift || start<=address) return true;
            // The possible writes start at address + k * stride. A query
            // in a gap only overlaps if it reaches into the next element.
            const auto stride=INT64_C(1)<<stride_shift;
            const auto phase=(start-address)&(stride-1);
            return phase<element_bytes || end-start>stride-phase;
        }
    };
    std::array<Frame,128> before;
    bool sysv;
    std::array<Write,128> writes;
    struct CallLiteral {
        unsigned index=0;
        LiteralWrite proof{};
    };
    static constexpr unsigned literal_limit=8;
    std::unique_ptr<std::array<CallLiteral,literal_limit>> literals;
    unsigned literal_count=0;
    std::unique_ptr<std::array<StackCallBase,literal_limit>> call_bases, dual_bases;
    unsigned dual_count=0;
    unsigned base_count=0;
    struct State {
        Frame frame;
        StackRegisters regs;
    };
    using FrameEffect=OriginCache::Data::FrameEffect;
    // Supply no caller history. The footprint includes nested return
    // addresses and is relative to RSP immediately before CALL.
    static FrameEffect inspect_call(const Decoder &decoder,const Image &image,std::uint32_t ip,
                                    const ZydisDecodedInstruction &ins,bool has_sp,bool has_bp,
                                    LiteralWrite *literal=nullptr) {
        CallWalk walk;
        CallSite site({},ip,false);
        if (call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_NONE,0,&site,&walk)==CallEffect::Preserved) {
            const bool drop=has_bp && call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_RBP)!=CallEffect::Preserved;
            return {drop ? FrameEffect::DropBase : FrameEffect::Private,site.low_sp-8,8-site.low_sp};
        }
        LeafWrites leaf;
        if (has_sp && leaf.prove(decoder,image,ip,ins))
            return {FrameEffect::Private,leaf.low-8,leaf.high-leaf.low};
        if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_RBP,0,nullptr,nullptr,0,false,literal)!=CallEffect::Unproved)
            return {FrameEffect::Convention};
        return {};
    }
    static FrameEffect frame_effect(const Decoder &decoder,const Image &image,std::uint32_t ip,
                                    const ZydisDecodedInstruction &ins,const Frame &frame,
                                    LiteralWrite *literal=nullptr) {
        const bool has_sp=frame.sp!=Frame::unknown,has_bp=frame.bp!=Frame::unknown;
        if (!has_sp || !decoder.cache || ip==UINT32_MAX)
            return inspect_call(decoder,image,ip,ins,has_sp,has_bp,literal);
        const auto index=OriginCache::Data::index(ip,OriginCache::Data::call_bits);
        auto &slot=decoder.cache->calls[index];
        const bool miss=slot.ip!=ip || slot.has_bp!=has_bp;
        if (!literal) {
            if (miss) slot={ip,has_bp,inspect_call(decoder,image,ip,ins,true,has_bp)};
            return slot.effect;
        }
        if (!decoder.cache->literals) decoder.cache->literals=std::make_unique<
            std::array<OriginCache::Data::LiteralMemo,1u<<OriginCache::Data::call_bits>>();
        auto &memo=(*decoder.cache->literals)[index];
        const bool checked=memo.ip==ip && memo.has_bp==has_bp;
        if (miss) {
            LiteralWrite found{};
            slot={ip,has_bp,inspect_call(decoder,image,ip,ins,true,has_bp,checked ? nullptr : &found)};
            if (!checked) memo={ip,has_bp,found};
        } else if (!checked) {
            LiteralWrite found{};
            // A legacy cache hit may predate the first explicit Origin.
            // Only replay the old bounded convention walk, never the
            // two footprint attempts or an already checked receipt.
            if (slot.effect.kind==FrameEffect::Convention && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_RBP,0,nullptr,nullptr,0,false,&found);
            memo={ip,has_bp,found};
        }
        *literal=memo.literal;
        return slot.effect;
    }
    // Advance one instruction in path-entry coordinates. The same transfer
    // handles caller arguments, frame aliases and the ordinary store history.
    static Write advance(const Decoder &decoder,const Image &image,std::uint32_t ip,State &state,
                         bool allow_abi,bool vector_stores,std::int64_t *operand_slot=nullptr,bool verified_calls=false,
                         LiteralWrite *literal=nullptr,StackCallBase *call_base=nullptr) {
        auto &[frame,regs]=state;
        Write w;
        Instruction op;
        if (!decoder.read(image,ip,op) || opaque(op.ins)) {
            frame={Frame::unknown,Frame::unknown,false}; regs={}; w.bytes=-1; return w;
        }
        return apply(decoder,image,ip,op,state,allow_abi,vector_stores,operand_slot,verified_calls,literal,call_base);
    }
    static Write apply(const Decoder &decoder,const Image &image,std::uint32_t ip,const Instruction &op,State &state,
                       bool allow_abi,bool vector_stores,std::int64_t *operand_slot,bool verified_calls,
                       LiteralWrite *literal=nullptr,StackCallBase *call_base=nullptr) {
        auto &[frame,regs]=state;
        Write w;
        const auto m=op.ins.mnemonic;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (call_to_next(op.ins)) {
                if (frame.sp==Frame::unknown) w.bytes=-1;
                else {frame.sp-=8; w={frame.sp,8,-1};}
                return w;
            }
            if (verified_calls) {regs={}; frame.bp=Frame::unknown; return w;}
            if (call_base && frame.entry_coordinates && frame.sp!=Frame::unknown &&
                op.ins.mnemonic==ZYDIS_MNEMONIC_CALL && op.ins.length==5 &&
                op.ins.operand_width==64 && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                op.ins.raw.imm[0].is_relative) {
                const auto di=regs.get(frame,ZYDIS_REGISTER_RDI).slot();
                const auto si=regs.get(frame,ZYDIS_REGISTER_RSI).slot();
                if ((di==Frame::unknown)!=(si==Frame::unknown)) {
                    const auto base=di!=Frame::unknown ? di : si;
                    if (base>=frame.sp && base<=-2) {
                        call_base->base=di!=Frame::unknown ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RSI;
                        call_base->offset=base;
                    }
                } else if (di!=Frame::unknown && di>=frame.sp && si>=frame.sp && di<=-4 && si<=-4) {
                    call_base->base=ZYDIS_REGISTER_RDI;
                    call_base->offset=di;
                    call_base->secondary=si;
                    const auto dx=regs.get(frame,ZYDIS_REGISTER_RDX).slot();
                    if (dx!=Frame::unknown && dx>=frame.sp && dx<=-4) call_base->tertiary=dx;
                }
            }
            LiteralWrite symbolic;
            const auto effect=allow_abi ? frame_effect(decoder,image,ip,op.ins,frame,
                literal && frame.entry_coordinates && frame.sp!=Frame::unknown ? &symbolic : nullptr) : FrameEffect{};
            if (symbolic.bytes) {
                const auto base=regs.get(frame,symbolic.base).slot();
                const auto delta=symbolic.offset;
                if (base!=Frame::unknown && (delta>=0 ? base<=INT64_MAX-delta : base>=INT64_MIN-delta)) {
                    const auto start=base+delta;
                    if (start>=frame.sp && start<=-static_cast<int>(symbolic.bytes)) {
                        *literal=symbolic;
                        literal->offset=start;
                    }
                }
            }
            regs={};
            if (effect.bytes>0) {
                if (frame.sp!=Frame::unknown) w={frame.sp+effect.start,effect.bytes,-1};
                else w.bytes=-1;
                if (effect.kind==FrameEffect::DropBase) frame.bp=Frame::unknown;
            } else if (effect.kind==FrameEffect::Convention && frame.entry_coordinates) {
                // A conforming call preserves the frame coordinates.
                // The callee may still have written any incoming stack value.
                frame.assumes_call_frame=true;
                w.bytes=-1;
            } else {
                // An unknown return may pop arguments or change the frame.
                // Start a fresh RSP coordinate system for subsequent spills.
                frame={0,Frame::unknown,false};
                w.bytes=-1;
            }
            return w;
        }
        if (m==ZYDIS_MNEMONIC_PUSH && op.ins.operand_count_visible==1) {
            const auto size=op.ins.operand_width/8;
            if (frame.sp!=Frame::unknown && (size==8 || size==2)) {
                frame.sp-=size;
                w={frame.sp,size,0};
            } else { frame.sp=Frame::unknown; w.bytes=-1; }
            return w;
        }
        const auto old=frame;
        unsigned mem=op.ins.operand_count_visible;
        StackValue address;
        for (unsigned n=0;n<op.ins.operand_count_visible;++n) {
            if (op.op[n].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                mem=n;
                address=regs.address(old,op,op.op[n]);
                break;
            }
        }
        if (operand_slot) *operand_slot=address.slot();
        const auto assignment=regs.assignment(old,op,address);
        for (unsigned n=0;n<op.ins.operand_count;++n) {
            const auto &v=op.op[n];
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const bool copy=m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(op.ins,op.op);
                // A register-indexed bit string or scatter can write
                // beyond the nominal operand. Keep the full alias barrier.
                if ((!copy && !fixed_memory_update(m)) || n!=mem || !v.size || v.size%8 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM)
                    w.bytes=-1;
                else if (address.kind!=StackValue::Offset) {
                    if (!fixed_data_write(image,ip,op,v)) w.bytes=-1;
                } else if (w.bytes) w.bytes=-1;
                else {
                    const bool source=copy && (m==ZYDIS_MNEMONIC_MOV || vector_stores) && address.low==address.high &&
                        n==0 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) && op.ins.operand_count_visible==2;
                    w={address.low,address.high-address.low+v.size/8,source ? 1 : -1};
                    if (address.low!=address.high && (UINT64_C(1)<<address.stride_shift)>unsigned(v.size/8)) {
                        w.element_bytes=v.size/8;
                        w.stride_shift=static_cast<std::uint8_t>(address.stride_shift);
                    }
                }
            } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto root=parent(v.reg.value);
                if (root<ZYDIS_REGISTER_RAX || root>ZYDIS_REGISTER_R15) continue;
                const auto value=n==0 ? assignment : StackValue{};
                if (root!=ZYDIS_REGISTER_RSP && root!=ZYDIS_REGISTER_RBP) {
                    regs.values[root-ZYDIS_REGISTER_RAX]=value;
                    continue;
                }
                auto next=value.slot();
                if (n && root==ZYDIS_REGISTER_RSP && m==ZYDIS_MNEMONIC_POP && v.reg.value==root &&
                    op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && parent(op.op[0].reg.value)!=root &&
                    old.sp!=Frame::unknown) next=old.sp+op.ins.operand_width/8;
                (root==ZYDIS_REGISTER_RSP ? frame.sp : frame.bp)=next;
            }
        }
        if (old.sp!=frame.sp) {
            if (old.sp==Frame::unknown || frame.sp==Frame::unknown) w.bytes=-1;
            else if (frame.sp<old.sp) {
                if (w.bytes) w.bytes=-1;
                else w={frame.sp,old.sp-frame.sp,-1};
            }
        }
        return w;
    }
    StackHistory(const Decoder &decoder,const Image &image,std::span<const std::uint32_t> path,bool allow_abi=false,
                 bool vector_stores=false,bool literal_origin=false,bool dynamic_origin=false,
                 bool dual_origin=false) : sysv(image.sysv_abi()) {
        State state;
        for (std::size_t i=0;i<path.size();++i) {
            before[i]=state.frame;
            LiteralWrite found;
            StackCallBase base;
            writes[i]=advance(decoder,image,path[i],state,allow_abi,vector_stores,&before[i].memory,false,
                              literal_origin && literal_count<=literal_limit ? &found : nullptr,
                              (dynamic_origin && base_count<=literal_limit) ||
                              (dual_origin && dual_count<=literal_limit) ? &base : nullptr);
            if (base.secondary!=Frame::unknown) {
                if (dual_origin && dual_count<literal_limit) {
                    if (!dual_bases) dual_bases=std::make_unique<std::array<StackCallBase,literal_limit>>();
                    base.index=static_cast<unsigned>(i);
                    (*dual_bases)[dual_count++]=base;
                } else if (dual_origin && dual_count==literal_limit) {
                    ++dual_count; dual_bases.reset();
                }
            } else if (base.base!=ZYDIS_REGISTER_NONE && base_count<=literal_limit) {
                if (base_count==literal_limit) {
                    ++base_count;call_bases.reset();
                } else {
                    if (!call_bases) call_bases=std::make_unique<std::array<StackCallBase,literal_limit>>();
                    base.index=static_cast<unsigned>(i);
                    (*call_bases)[base_count++]=base;
                }
            }
            if (!found.bytes) continue;
            if (literal_count==literal_limit) { ++literal_count; literals.reset(); continue; }
            if (!literals) literals=std::make_unique<std::array<CallLiteral,literal_limit>>();
            (*literals)[literal_count++]={static_cast<unsigned>(i),found};
        }
    }
    struct Definition {
        int index=-1;
        std::int64_t argument=0;
        bool reached_start=false;
        LiteralWrite literal{};
        int untyped_cover=-1;
        // The first unresolved write for this byte range, not a writer.
        int unknown_write=-1;
        const StackCallBase *dynamic_call=nullptr,*dual_call=nullptr;
    };
    // Win64 home space has an address but no implicit argument value. A
    // callee can pass the coordinate outwards to look for an actual store.
    static bool incoming_slot(std::int64_t start,unsigned bits) {
        return start>=8 && bits && bits<=64 && !(bits%8) && (start%8)*8+bits<=64;
    }
    static std::int64_t argument_slot(std::int64_t start,unsigned bits,bool sysv) {
        return (sysv || start>=40) && incoming_slot(start,bits) ? start/8 : 0;
    }
    std::int64_t argument_slot(std::int64_t start,unsigned bits) const {return argument_slot(start,bits,sysv);}
    static std::string argument_text(const Image &image,std::uint32_t entry,std::int64_t arg,std::int64_t address,bool value_known) {
        // SysV integer and vector arguments use separate sets of registers.
        // The stack address alone cannot determine a source argument number.
        if (image.sysv_abi() || image.go_code(entry) || image.vectorcall_entry(entry))
            return std::string(value_known ? " ; entry " : " ; at entry ")+"[rsp+0x"+hex_rva(address)+"]";
        auto text=std::string(value_known ? " ; Win64 arg" : " ; at Win64 arg")+std::to_string(arg)+" slot";
        if (address%8) text+="+"+std::to_string(address%8);
        return text;
    }
    // Resolve a split word only when its last two writes are adjacent
    // immediate stores in the same proven frame. Use the existing write
    // footprints; this never searches beyond those two instructions.
    std::optional<std::uint16_t> split_word(const Decoder &decoder,const Image &image,
            std::span<const std::uint32_t> path,unsigned pos,std::int64_t start,
            std::array<Instruction,2> &stores) const {
        if (pos<2 || !before[pos].entry_coordinates || before[pos].assumes_call_frame ||
            before[pos].sp==Frame::unknown || start>-2 ||
            (start<before[pos].sp && !(sysv && before[pos].sp==0 && start>=-128))) return {};
        unsigned covered=0;
        std::uint16_t word=0;
        for (unsigned i=0;i<2;++i) {
            const auto at=pos-1-i;
            const auto &w=writes[at];
            if (!before[at].entry_coordinates || before[at].assumes_call_frame ||
                before[at].sp!=before[pos].sp ||
                w.source!=1 || (w.bytes!=1 && w.bytes!=2) || w.stride_shift ||
                !w.overlaps(start,start+2)) return {};
            auto &store=stores[i];
            if (!decoder.read(image,path[at],store) ||
                std::uint64_t(path[at])+store.ins.length!=path[at+1] ||
                store.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                store.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                store.ins.address_width!=64 || store.ins.operand_count!=2 ||
                store.ins.operand_count_visible!=2 || opaque(store.ins)) return {};
            const auto &mem=store.op[0],&source=store.op[1];
            if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                mem.actions!=ZYDIS_OPERAND_ACTION_WRITE || mem.mem.base!=ZYDIS_REGISTER_RSP ||
                mem.mem.index!=ZYDIS_REGISTER_NONE || mem.mem.segment!=ZYDIS_REGISTER_SS ||
                mem.size!=8*w.bytes || source.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
            const unsigned old=covered;
            for (unsigned b=0;b<2;++b) {
                const auto delta=start+b-w.address;
                if (!(covered&(1u<<b)) && delta>=0 && delta<w.bytes) {
                    covered|=1u<<b;
                    word|=static_cast<std::uint16_t>(((source.imm.value.u>>(8*delta))&255)<<(8*b));
                }
            }
            if (covered==old || (!i && covered==3)) return {};
        }
        return covered==3 ? std::optional{word} : std::nullopt;
    }
    Definition find(unsigned pos,std::int64_t start,unsigned bits,bool reaches_entry,
                    bool literal_calls=false,bool untyped_cover=false,bool xmm_cover=false) const {
        const auto end=start+bits/8;
        const auto sp=(literal_calls || untyped_cover || xmm_cover) ? before[pos].sp : Frame::unknown;
        while (pos) {
            const auto &w=writes[--pos];
            if (literal_calls) literal_calls=before[pos].sp==sp && before[pos].entry_coordinates;
            if (untyped_cover) untyped_cover=before[pos].sp==sp;
            if (xmm_cover) xmm_cover=before[pos].sp==sp && before[pos].entry_coordinates &&
                                     !before[pos].assumes_call_frame;
            if (w.bytes<0) {
                // Retain the unknown-write barrier for every other byte.
                if (literal_calls && literals) for (unsigned i=0;i<literal_count;++i) {
                    const auto &item=(*literals)[i];
                    if (item.index==pos && item.proof.bytes*8u==bits && item.proof.offset==start)
                        return {-1,0,false,item.proof};
                }
                Definition unknown;
                unknown.unknown_write=static_cast<int>(pos);
                if (literal_calls && call_bases) for (unsigned i=0;i<base_count;++i) {
                    const auto &item=(*call_bases)[i];
                    if (item.index==pos) {
                        unknown.dynamic_call=&item;
                        break;
                    }
                }
                if (literal_calls && bits==32 && dual_bases) for (unsigned i=0;i<dual_count;++i) {
                    const auto &item=(*dual_bases)[i];
                    if (item.index==pos) {
                        unknown.dual_call=&item;
                        break;
                    }
                }
                return unknown;
            }
            if (!w.overlaps(start,end)) continue;
            if (start>=w.address && end<=w.address+w.bytes) {
                if (w.source>=0) return {static_cast<int>(pos),0};
                // Do not look behind a partial, unbounded, or overlapping store.
                if (((untyped_cover && w.bytes==32) || (xmm_cover && w.bytes==16)) &&
                    !w.stride_shift && before[pos].memory==w.address)
                    return {-1,0,false,{},static_cast<int>(pos)};
            }
            return {};
        }
        if (reaches_entry) return {-1,argument_slot(start,bits),true};
        return {-1,0,true};
    }
};
// Only the flags read by this consumer have to survive. Keep the original
// producer address when an intervening MOV has since changed its operands.
std::optional<NativeLine> flag_producer(const Image &image,const ZydisDecodedInstruction &consumer,
                                        std::span<const std::uint32_t> history,BranchFlags::ZeroResult *zero=nullptr) {
    BranchFlags flags(consumer);
    auto pending=flags.required;
    for (auto it=history.rbegin();pending && it!=history.rend();++it)
        pending=flags.scan(image,*it,pending,zero);
    if (!pending && !flags.unresolved && flags.writers.size()==1)
        return flags.describe(image,flags.writers.front());
    return {};
}

bool restores_input(const Decoder &decoder,const Image &image,std::span<const std::uint32_t> path,
                    unsigned first_write,unsigned last_write,ZydisRegister root) {
    Instruction restore;
    if (!decoder.read(image,path[last_write],restore) || restore.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        restore.op[0].reg.value!=root) return false;
    const auto m=restore.ins.mnemonic;
    const bool vector=xmm_id(root)>=0;
    if (vector) {
        if (!xmm_full_copy(restore.ins) || restore.op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return false;
    } else if (m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_MOV) return false;
    const StackHistory slots(decoder,image,path.first(last_write+1),false,vector);
    const auto &frame=slots.before[last_write];
    const auto at=m==ZYDIS_MNEMONIC_POP ? frame.sp : frame.memory;
    if (at==Frame::unknown) return false;
    const auto def=slots.find(last_write,at,vector ? 128 : 64,false);
    if (def.index<0 || static_cast<unsigned>(def.index)>=first_write) return false;
    Instruction save;
    if (!decoder.read(image,path[def.index],save)) return false;
    const auto &src=save.op[slots.writes[def.index].source];
    return src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==root;
}

// A fixed write wholly inside writable image data cannot alias the caller's
// stack, the return address or the instructions on the inspected path.
bool fixed_data_write(const Image &image,std::uint32_t ip,const Instruction &op,const ZydisDecodedOperand &v) {
    // A register-selected bit can address another word outside the operand.
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_BTC: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTS:
        if (op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER) return false;
        break;
    default: break;
    }
    const auto at=xref::static_address(image,ip,op.ins,v);
    if (!at || !v.size || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return false;
    const auto end=std::uint64_t(*at)+(v.size+7)/8;
    if (end>image.pe.image_size) return false;
    bool found=false;
    for (const auto &section:image.pe.sections) {
        const auto stop=std::uint64_t(section.rva)+(section.vsize ? section.vsize : section.raw_size);
        if (*at>=stop || end<=section.rva) continue;
        if (found || *at<section.rva || end>stop || (section.characteristics&0xa0000000u)!=0x80000000u)
            return false;
        found=true;
    }
    return found;
}

// Permit a side effect when the complete store lies inside this caller's
// allocated frame. Exclude both return addresses, and evaluate each callee
// address after preceding instructions have updated its base and index.
bool writes_caller_locals(const Decoder &decoder,const Image &image,CallSite &site,
                         std::span<const std::uint32_t> leaf) {
    StackHistory::State state;
    if (site.frame_entry)
        for (auto ip:site.caller) StackHistory::advance(decoder,image,ip,state,true,false);
    const bool use_unwind=!site.frame_entry || !state.frame.entry_coordinates || state.frame.sp==Frame::unknown;
    if (use_unwind) {
        if (image.sysv_abi()) return false;
        site.needs_caller_path=!site.reaches_entry;
        const auto allocation=image.fixed_stack_allocation(site.ip);
        if (!allocation) return false;
        state={};
        state.frame.sp=-std::int64_t(allocation->bytes);
        bool in_body=false;
        for (auto ip:site.caller) {
            if (ip<allocation->begin || ip>=allocation->end) return false;
            if (ip<allocation->body) {
                if (in_body) return false;
                continue;
            }
            in_body=true;
            const auto before=state.frame.sp;
            StackHistory::advance(decoder,image,ip,state,true,false);
            if (!state.frame.entry_coordinates || state.frame.sp!=before) return false;
        }
    }
    const auto low=state.frame.sp;
    if (!state.frame.entry_coordinates || low==Frame::unknown || low>=0) return false;
    const auto entry=low-8;
    state.frame.sp=entry;
    bool writes_base=false;
    for (auto ip:leaf) {
        const auto before=state.frame.sp;
        const auto write=StackHistory::advance(decoder,image,ip,state,false,site.balance_frame,nullptr,true);
        if (write.bytes<0 || state.frame.sp==Frame::unknown || state.frame.sp>entry) return false;
        if (!write.bytes) continue;
        const auto end=write.address+write.bytes;
        const bool own=write.address>=std::min(before,state.frame.sp) && end<=entry;
        if (!own && (write.address<low || end>0)) return false;
        if (site.balance_frame) writes_base|=write.address==low && write.source>=0 && !write.stride_shift;
    }
    if (site.balance_frame && (!writes_base || use_unwind || state.frame.assumes_call_frame)) return false;
    site.assumes_frame|=state.frame.assumes_call_frame;
    site.unwind_frame|=use_unwind;
    site.needs_caller_path=false;
    return true;
}

struct DirectBody {std::uint32_t start; std::size_t size;};
std::optional<DirectBody> direct_body(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &op) {
    if (!op.raw.imm[0].is_relative) return {};
    const auto target=std::int64_t(ip)+op.length+op.raw.imm[0].value.s;
    if (target<0 || target>=image.pe.image_size) return {};
    const auto start=static_cast<std::uint32_t>(target);
    const auto fn=image.function_range(start);
    if (fn && fn->first!=start) return {};
    const auto length=std::min<std::size_t>(image.at(start,true).size(),256);
    const auto bound=fn ? std::min<std::size_t>(length,fn->second-start) : image.inferred_length(start,length);
    if (!bound || !image.contiguous_code(start,bound)) return {};
    return DirectBody{start,bound};
}

// Demand-first, explicit Origin only. The loaded bytes are named at their
// actual callee instruction, not at function entry or by re-reading memory.
struct ClosedStackValue {
    std::uint32_t read,write;
    ZydisRegister input;
    unsigned offset;
    bool swapped;
};

std::optional<ClosedStackValue> closed_stack_value(const Decoder &decoder,const Image &image,
    std::uint32_t call_ip,const StackCallBase &base,const Instruction &reload,std::int64_t slot) {
    if (!image.is_elf() || !image.sysv_abi() || slot<base.offset || slot>-2 ||
        reload.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        reload.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || reload.ins.operand_count_visible!=2 ||
        reload.op[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || reload.op[1].size!=16 ||
        reload.op[1].mem.base!=ZYDIS_REGISTER_RSP || reload.op[1].mem.index!=ZYDIS_REGISTER_NONE ||
        !stack_address_operand(reload,reload.op[1])) return {};
    if (base.offset>INT64_MAX-63 || slot>base.offset+63) return {};
    const auto disp=slot-base.offset;
    Instruction call;
    if (!decoder.read(image,call_ip,call) || opaque(call.ins) ||
        call.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || call.ins.length!=5 ||
        call.ins.operand_width!=64 || call.ins.operand_count_visible!=1 ||
        call.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !call.ins.raw.imm[0].is_relative ||
        call_to_next(call.ins)) return {};
    const auto output=base.base;
    const auto input=output==ZYDIS_REGISTER_RDI ? ZYDIS_REGISTER_RSI : ZYDIS_REGISTER_RDI;
    const auto body=direct_body(image,call_ip,call.ins);
    if (!body || body->size>96) return {};
    const auto piece=image.runtime_piece(body->start);
    if (!piece || piece->entry!=body->start || piece->begin!=body->start ||
        piece->end-body->start!=body->size) return {};

    std::optional<ClosedStackValue> answer;
    std::uint64_t covered=0;
    std::uint32_t read=0;
    unsigned live=0, offset=0;
    bool swapped=false;
    for (unsigned off=0,n=0;off<body->size && n<24;++n) {
        Instruction op;
        const auto ip=body->start+off;
        if (!decoder.read(image,ip,op) || op.ins.length>body->size-off || opaque(op.ins) ||
            op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins.address_width!=64) return {};
        const auto mn=op.ins.mnemonic;
        off+=op.ins.length;
        if (mn==ZYDIS_MNEMONIC_RET)
            return off==body->size && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                !op.ins.operand_count_visible && op.ins.operand_width==64 ? answer : std::nullopt;
        if (mn==ZYDIS_MNEMONIC_NOP || (n==0 && mn==ZYDIS_MNEMONIC_ENDBR64)) continue;
        const auto &a=op.op[0], &b=op.op[1];
        if (op.ins.operand_count_visible!=2) {
            if (mn==ZYDIS_MNEMONIC_BSWAP && op.ins.operand_count_visible==1 &&
                a.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(a.reg.value)==ZYDIS_REGISTER_RAX &&
                a.size==live && (live==32 || live==64)) {swapped=!swapped;continue;}
            return {};
        }
        if (mn==ZYDIS_MNEMONIC_ROL && a.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==ZYDIS_REGISTER_AX &&
            b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && live==16) {
            const auto count=shift_count(op);
            if (!count.immediate || count.effective!=8) return {};
            swapped=!swapped;continue;
        }
        if ((mn==ZYDIS_MNEMONIC_MOV || mn==ZYDIS_MNEMONIC_MOVZX) &&
            a.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(a.reg.value)==ZYDIS_REGISTER_RAX &&
            b.type==ZYDIS_OPERAND_TYPE_MEMORY && b.mem.base==input && b.mem.index==ZYDIS_REGISTER_NONE &&
            stack_address_operand(op,b) && b.actions==ZYDIS_OPERAND_ACTION_READ &&
            (b.size==16 || b.size==32 || b.size==64) &&
            (mn==ZYDIS_MNEMONIC_MOV ? a.size==b.size : a.size>b.size)) {
            if (b.mem.disp.value<0 || b.mem.disp.value>=128) return {};
            read=ip;live=b.size;offset=static_cast<unsigned>(b.mem.disp.value);swapped=false;continue;
        }
        if (mn!=ZYDIS_MNEMONIC_MOV || a.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            a.actions!=ZYDIS_OPERAND_ACTION_WRITE || a.mem.base!=output ||
            a.mem.index!=ZYDIS_REGISTER_NONE || !stack_address_operand(op,a) ||
            b.type!=ZYDIS_OPERAND_TYPE_REGISTER || parent(b.reg.value)!=ZYDIS_REGISTER_RAX ||
            !live || a.size!=live || b.size!=live) return {};
        const auto at=a.mem.disp.value;
        const auto bytes=live/8;
        if (at<0 || at>64-bytes || base.offset>-at-bytes) return {};
        const auto mask=((UINT64_C(1)<<bytes)-1)<<at;
        if (covered&mask) return {};
        covered|=mask;
        if (at==disp && live==16) answer=ClosedStackValue{read,ip,input,offset,swapped};
    }
    return {};
}

// Explicit Origin only: the two distinct outgoing slots have exact caller
// coordinates. Inspect one short local body and retain the input read's
// physical time, never the mutable image datum or a source ABI result.
struct ClosedStackRead {std::uint32_t read,source,write;};
std::optional<ClosedStackRead> closed_dual_stack_read(const Decoder &decoder,const Image &image,
    std::uint32_t call_ip,const StackCallBase &base,const Instruction &reload,std::int64_t slot) {
    if (reload.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        reload.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || reload.ins.operand_count!=2 ||
        reload.ins.operand_count_visible!=2 || reload.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        reload.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE || reload.op[0].size!=32 ||
        reload.op[1].size!=32 || reload.op[1].actions!=ZYDIS_OPERAND_ACTION_READ ||
        reload.op[1].mem.base!=ZYDIS_REGISTER_RSP || reload.op[1].mem.index!=ZYDIS_REGISTER_NONE ||
        !stack_address_operand(reload,reload.op[1])) return {};
    Instruction call;
    if (!decoder.read(image,call_ip,call) || opaque(call.ins) ||
        call.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || call.ins.length!=5 ||
        call.ins.operand_width!=64 || call.ins.operand_count_visible!=1 ||
        call.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call_to_next(call.ins)) return {};
    const auto body=direct_body(image,call_ip,call.ins);
    if (!body || body->size>64) return {};
    const auto piece=image.runtime_piece(body->start);
    if (!piece || piece->entry!=body->start || piece->begin!=body->start ||
        piece->end-body->start!=body->size) return {};
    std::optional<ClosedStackRead> result;
    std::array<unsigned,2> stores{};
    std::uint32_t read=0,source=0;
    unsigned live=0;
    for (unsigned off=0,n=0;off<body->size && n<12;++n) {
        Instruction op;
        const auto ip=body->start+off;
        if (!decoder.read(image,ip,op) || op.ins.length>body->size-off || opaque(op.ins) ||
            op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins.address_width!=64) return {};
        const auto mn=op.ins.mnemonic;
        off+=op.ins.length;
        if (mn==ZYDIS_MNEMONIC_RET)
            return off==body->size && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                !op.ins.operand_count_visible && op.ins.operand_width==64 && stores[0] && stores[1] ?
                result : std::nullopt;
        if (mn==ZYDIS_MNEMONIC_NOP || (n==0 && mn==ZYDIS_MNEMONIC_ENDBR64)) continue;
        if (mn!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count!=2 || op.ins.operand_count_visible!=2) return {};
        const auto &a=op.op[0],&b=op.op[1];
        if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.reg.value==ZYDIS_REGISTER_EAX || a.reg.value==ZYDIS_REGISTER_RAX) &&
            a.actions==ZYDIS_OPERAND_ACTION_WRITE && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            b.actions==ZYDIS_OPERAND_ACTION_READ && b.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
            b.mem.base==ZYDIS_REGISTER_RIP && b.mem.index==ZYDIS_REGISTER_NONE &&
            b.mem.segment==ZYDIS_REGISTER_DS && a.size==b.size && (b.size==32 || b.size==64)) {
            const auto addr=xref::static_address(image,ip,op.ins,b);
            if (!addr || std::uint64_t(*addr)+b.size/8>image.pe.image_size) return {};
            read=ip; source=*addr; live=b.size;
            continue;
        }
        if (!live || a.type!=ZYDIS_OPERAND_TYPE_MEMORY || a.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            a.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !stack_address_operand(op,a) ||
            a.mem.index!=ZYDIS_REGISTER_NONE || a.mem.disp.value || b.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            b.actions!=ZYDIS_OPERAND_ACTION_READ || a.size!=live || b.size!=live ||
            b.reg.value!=(live==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX)) return {};
        const unsigned index=a.mem.base==ZYDIS_REGISTER_RDI ? 0 : a.mem.base==ZYDIS_REGISTER_RSI ? 1 : 2;
        if (index>1 || stores[index]) return {};
        const auto address=index ? base.secondary : base.offset;
        const auto other=index ? base.offset : base.secondary;
        const auto bytes=live/8;
        if (address>-static_cast<int>(bytes) ||
            (stores[1-index] && address<other+stores[1-index] && other<address+bytes)) return {};
        stores[index]=bytes;
        if (live==32 && address==slot) result=ClosedStackRead{read,source,ip};
        live=0;
    }
    return {};
}

// Query-local integer values at the exact prior CALL. No signature,
// runtime value, or source-level argument order is inferred.
struct FrameWord {
    struct Step {bool shift; unsigned value;};
    std::array<Step,3> steps{};
    ZydisRegister input=ZYDIS_REGISTER_NONE;
    unsigned count=0;
    bool append(bool shift,unsigned n) {
        if (input==ZYDIS_REGISTER_NONE || count>=steps.size()) return false;
        steps[count++]={shift,n};
        return true;
    }
};

struct FrameWordWrite {FrameWord word; std::uint32_t writer;};
std::optional<FrameWordWrite> closed_frame_word(const Decoder &decoder,const Image &image,
    std::uint32_t call_ip,const StackCallBase &base,const Instruction &reload,std::int64_t slot) {
    if (base.tertiary==Frame::unknown || reload.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        reload.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || reload.ins.operand_count!=2 ||
        reload.ins.operand_count_visible!=2 || reload.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        reload.op[0].size!=32 || reload.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE ||
        reload.op[1].size!=32 || reload.op[1].actions!=ZYDIS_OPERAND_ACTION_READ ||
        !stack_address_operand(reload,reload.op[1]) || reload.op[1].mem.base!=ZYDIS_REGISTER_RSP ||
        reload.op[1].mem.index!=ZYDIS_REGISTER_NONE) return {};
    const std::array slots{base.offset,base.secondary,base.tertiary};
    for (unsigned i=0;i<slots.size();++i) for (unsigned j=0;j<i;++j)
        if (slots[i]<slots[j]+4 && slots[j]<slots[i]+4) return {};
    Instruction call;
    if (!decoder.read(image,call_ip,call) || opaque(call.ins) ||
        call.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || call.ins.length!=5 ||
        call.ins.operand_width!=64 || call.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call_to_next(call.ins)) return {};
    const auto body=direct_body(image,call_ip,call.ins);
    if (!body || body->size>64) return {};
    const auto piece=image.runtime_piece(body->start);
    if (!piece || piece->entry!=body->start || piece->begin!=body->start ||
        piece->end-body->start!=body->size) return {};
    // Only three temporary/input registers and three exact m32 slots.
    // The separate current-use lookup is never treated as callee input proof.
    const auto reg=[](ZydisRegister r) -> unsigned {
        return r==ZYDIS_REGISTER_EAX ? 0 : r==ZYDIS_REGISTER_ECX ? 1 :
               r==ZYDIS_REGISTER_R8D ? 2 : 3;
    };
    const auto mem=[](const Instruction &op,const ZydisDecodedOperand &v) -> unsigned {
        if (!stack_address_operand(op,v) || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.size!=32 ||
            v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.disp.value) return 3;
        return v.mem.base==ZYDIS_REGISTER_RDI ? 0 : v.mem.base==ZYDIS_REGISTER_RSI ? 1 :
               v.mem.base==ZYDIS_REGISTER_RDX ? 2 : 3;
    };
    std::array<FrameWord,3> regs{};
    regs[1].input=ZYDIS_REGISTER_ECX;
    regs[2].input=ZYDIS_REGISTER_R8D;
    std::array<std::optional<FrameWordWrite>,3> stores{};
    for (unsigned off=0,n=0;off<body->size && n<12;++n) {
        Instruction op;
        const auto ip=body->start+off;
        if (!decoder.read(image,ip,op) || op.ins.length>body->size-off || opaque(op.ins) ||
            op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins.address_width!=64) return {};
        off+=op.ins.length;
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_RET) {
            if (off!=body->size || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                op.ins.operand_count_visible || op.ins.operand_width!=64 || !stores[0] || !stores[1] || !stores[2]) return {};
            for (unsigned i=0;i<slots.size();++i)
                if (slots[i]==slot && stores[i]->word.count) return stores[i];
            return {};
        }
        if (m==ZYDIS_MNEMONIC_NOP || (n==0 && m==ZYDIS_MNEMONIC_ENDBR64)) continue;
        if (op.ins.operand_count_visible!=2) return {};
        const auto &a=op.op[0],&b=op.op[1];
        const auto to=a.type==ZYDIS_OPERAND_TYPE_REGISTER ? reg(a.reg.value) : 3u;
        const auto from=b.type==ZYDIS_OPERAND_TYPE_REGISTER ? reg(b.reg.value) : 3u;
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SAR) && to<3 &&
            a.size==32 && a.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
            b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const bool shift=m==ZYDIS_MNEMONIC_SAR;
            const auto count=shift_count(op);
            if (shift && (!count.immediate || !count.effective || count.effective>=32)) return {};
            if (!regs[to].append(shift,shift ? count.effective : static_cast<std::uint32_t>(b.imm.value.u))) return {};
            continue;
        }
        if (m!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count!=2) return {};
        if (to<3 && a.size==32 && a.actions==ZYDIS_OPERAND_ACTION_WRITE && b.actions==ZYDIS_OPERAND_ACTION_READ) {
            const auto source=mem(op,b);
            if (source>=3 || !stores[source]) return {};
            regs[to]=stores[source]->word; // already written by this exact call
            continue;
        }
        const auto dest=mem(op,a);
        if (dest>=3 || stores[dest] || from>=3 || b.size!=32 ||
            a.actions!=ZYDIS_OPERAND_ACTION_WRITE || b.actions!=ZYDIS_OPERAND_ACTION_READ ||
            regs[from].input==ZYDIS_REGISTER_NONE) return {};
        stores[dest]=FrameWordWrite{regs[from],ip};
    }
    return {};
}

std::string frame_word_text(const FrameWord &word,std::uint32_t call) {
    std::string text=std::string(ZydisRegisterGetString(word.input))+"@before+0x"+hex_rva(call);
    for (unsigned i=0;i<word.count;++i) {
        const auto [shift,n]=word.steps[i];
        text=std::string(shift ? "sar32(" : "add32(")+text+","+std::to_string(n)+")";
    }
    return text;
}

std::optional<std::int64_t> fixed_sp_change(const Instruction &op,ZydisRegister result) {
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
        if (op.ins.operand_width==64 && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.op[0].reg.value>=ZYDIS_REGISTER_RAX && op.op[0].reg.value<=ZYDIS_REGISTER_R15 &&
            op.op[0].reg.value!=ZYDIS_REGISTER_RSP && (m!=ZYDIS_MNEMONIC_POP || op.op[0].reg.value!=result))
            return m==ZYDIS_MNEMONIC_PUSH ? -8 : 8;
        return {};
    }
    if (op.ins.operand_count_visible!=2 || op.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        op.op[0].reg.value!=ZYDIS_REGISTER_RSP) return {};
    const auto &src=op.op[1];
    if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
        const auto delta=std::int64_t(static_cast<std::int32_t>(src.imm.value.u));
        return m==ZYDIS_MNEMONIC_ADD ? delta : -delta;
    }
    if (m==ZYDIS_MNEMONIC_LEA && stack_address_operand(op,src) && src.mem.base==ZYDIS_REGISTER_RSP &&
        src.mem.index==ZYDIS_REGISTER_NONE) return src.mem.disp.value;
    return {};
}

bool local_frame_write(const Instruction &op,const ZydisDecodedOperand &v,std::int64_t sp) {
    return sp<0 && frame_slot(v,op.ins.address_width) && v.mem.base==ZYDIS_REGISTER_RSP &&
        v.size && !(v.size%8) && v.mem.disp.value>=0 && v.mem.disp.value+v.size/8<=-sp &&
        (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || fixed_memory_update(op.ins.mnemonic) || xmm_store_copy(op.ins,op.op));
}

// A small leaf may branch around a register write, or use two distinct
// epilogues. Prove the copy on every return. Shadow slots refer only to
// eight-byte cells allocated by this callee, never to the caller's frame.
static CallEffect branch_preservation(const Decoder &decoder,const Image &image,const DirectBody &body,
                                      ZydisRegister root,CallEffect fallback) {
    struct Path {
        unsigned off=0,depth=0;
        std::uint64_t copies=0;
        unsigned regs=0;
    };
    auto bit=[](ZydisRegister r) {
        return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 && r!=ZYDIS_REGISTER_RSP ?
               1u<<(r-ZYDIS_REGISTER_RAX) : 0u;
    };
    const auto wanted=bit(root);
    if (!wanted || body.size>256) return fallback;
    std::array<std::uint16_t,256> owner{};
    std::array<Path,12> paths;
    paths[0].regs=wanted;
    unsigned count=1,fuel=96;
    for (unsigned cursor=0;cursor<count;++cursor) {
        auto p=paths[cursor];
        while (true) {
            Instruction op;
            const auto off=p.off;
            if (!fuel-- || off>=body.size || !decoder.read(image,body.start+off,op) ||
                op.ins.length>body.size-off || opaque(op.ins)) return fallback;
            p.off+=op.ins.length;
            for (auto i=off;i<p.off;++i) {
                if (owner[i] && owner[i]!=off+1) return CallEffect::Unproved;
                owner[i]=static_cast<std::uint16_t>(off+1);
            }
            const auto m=op.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_RET) {
                if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_count_visible ||
                    op.ins.operand_width!=64 || p.depth || !(p.regs&wanted)) return CallEffect::Unproved;
                break;
            }
            const bool branch=op.ins.meta.category==ZYDIS_CATEGORY_COND_BR;
            if (branch || m==ZYDIS_MNEMONIC_JMP) {
                const auto &rel=op.ins.raw.imm[0];
                if (!rel.is_relative || rel.value.s<0 || rel.value.s>=std::int64_t(body.size-p.off) ||
                    (branch && predicate(m).empty())) return fallback;
                if (branch) {
                    if (count==paths.size()) return fallback;
                    paths[count++]=p;
                }
                p.off+=static_cast<unsigned>(rel.value.s);
                continue;
            }
            const auto &a=op.op[0],&b=op.op[1];
            if (const auto change=fixed_sp_change(op,ZYDIS_REGISTER_NONE)) {
                const auto bytes=std::int64_t(p.depth)*8-*change;
                if (bytes<0 || bytes>512 || (bytes&7)) return fallback;
                const auto depth=static_cast<unsigned>(bytes/8);
                if (m==ZYDIS_MNEMONIC_PUSH && (bit(a.reg.value)&p.regs))
                    p.copies|=UINT64_C(1)<<p.depth;
                if (m==ZYDIS_MNEMONIC_POP) {
                    const auto dest=bit(a.reg.value);
                    p.regs=(p.regs&~dest)|((p.copies>>depth)&1 ? dest : 0);
                }
                if (depth<64) p.copies&=(UINT64_C(1)<<depth)-1;
                p.depth=depth;
                continue;
            }
            switch (op.ins.meta.category) {
            case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_LOGICAL: case ZYDIS_CATEGORY_BINARY:
            case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_SETCC:
            case ZYDIS_CATEGORY_CMOV: case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_WIDENOP: break;
            default: if (m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_ENDBR64) return fallback;
            }
            auto slot=[&](const ZydisDecodedOperand &v) -> std::uint64_t {
                if (!frame_slot(v,op.ins.address_width) || v.size!=64 || v.mem.base!=ZYDIS_REGISTER_RSP ||
                    v.mem.disp.value<0 || v.mem.disp.value>=p.depth*8 || (v.mem.disp.value&7)) return 0;
                return UINT64_C(1)<<(p.depth-1-static_cast<unsigned>(v.mem.disp.value)/8);
            };
            const bool move=m==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 && a.size==64;
            const bool copy=move && (b.type==ZYDIS_OPERAND_TYPE_REGISTER ?
                                     (p.regs&bit(b.reg.value))!=0 : (p.copies&slot(b))!=0);
            for (unsigned i=0;i<op.ins.operand_count;++i) {
                const auto &v=op.op[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto reg=parent(v.reg.value);
                    if (reg==ZYDIS_REGISTER_RSP) return fallback;
                    const auto dest=bit(reg);
                    p.regs=(p.regs&~dest)|(!i && copy ? dest : 0);
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto dest=slot(v);
                    if (i || !move || !dest) return fallback;
                    p.copies=(p.copies&~dest)|(copy ? dest : 0);
                }
            }
        }
    }
    return CallEffect::Preserved;
}

// Summarize at most one exact literal store through an unchanged entry
// register. This follows the already-decoded fallback walk, not a second
// callee search. Reject implicit/conditional writes and all competing stores.
bool note_literal_write(const Instruction &op,std::uint32_t ip,unsigned &changed,LiteralWrite &result) {
    unsigned writes=0;
    for (unsigned i=0;i<op.ins.operand_count;++i) {
        const auto &v=op.op[i];
        if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto dst=parent(v.reg.value);
            if (dst==ZYDIS_REGISTER_RSP || dst==ZYDIS_REGISTER_RBP) return false;
            if (dst>=ZYDIS_REGISTER_RAX && dst<=ZYDIS_REGISTER_R15)
                writes|=1u<<(dst-ZYDIS_REGISTER_RAX);
            continue;
        }
        if (result.bytes || i || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
            op.ins.operand_count_visible!=2 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            !stack_address_operand(op,v) || v.mem.index!=ZYDIS_REGISTER_NONE ||
            v.mem.base==ZYDIS_REGISTER_RSP || v.mem.base==ZYDIS_REGISTER_RBP ||
            (changed&(1u<<(v.mem.base-ZYDIS_REGISTER_RAX))) ||
            (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) ||
            op.op[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
        const auto encoded=op.ins.raw.imm[0].size;
        if (encoded!=v.size && !(encoded==32 && v.size==64)) return false;
        const auto mask=v.size==64 ? UINT64_MAX : (UINT64_C(1)<<v.size)-1;
        const auto raw=op.op[1].imm.value.u;
        const auto value=encoded==32 && v.size==64 ? std::uint64_t(std::int64_t(std::int32_t(raw))) : raw&mask;
        result={value,v.mem.disp.value,ip,v.mem.base,static_cast<unsigned char>(v.size/8)};
    }
    changed|=writes;
    return true;
}

CallEffect call_effect(const Decoder &decoder,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                       ZydisRegister root,unsigned result_bytes,CallSite *site,CallWalk *walk,unsigned depth,
                       bool check_save,LiteralWrite *literal) {
    if (site) {
        site->returned=false; site->tail_count=0; site->ret=0;
        site->zero_extend_al=false;
        site->low_sp=0;
        site->needs_caller_path=false; site->assumes_frame=false; site->unwind_frame=false;
    }
    const int vector=root<ZYDIS_REGISTER_XMM0 ? -1 : xmm_id(root);
    const bool saved=nonvolatile_gpr(root,image.sysv_abi()) || (!image.sysv_abi() && vector>=6 && vector<=15);
    const auto fallback=saved ? CallEffect::Convention : CallEffect::Unproved;
    const bool balance=site && site->balance_frame;
    if (opaque(call) || (root==ZYDIS_REGISTER_RSP && !balance) || image.go_code(ip))
        return CallEffect::Unproved;
    if (balance && (root!=ZYDIS_REGISTER_RSP || !walk || depth || !site->reaches_entry ||
        !image.is_elf() || !image.sysv_abi() || call.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        call.length!=5 || call.raw.prefix_count || call.operand_count_visible!=1 ||
        !call.raw.imm[0].is_relative || call_to_next(call))) return CallEffect::Unproved;
    if ((site || root==ZYDIS_REGISTER_NONE) && (call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64))
        return CallEffect::Unproved;
    auto body=direct_body(image,ip,call);
    if (!body) return check_save ? CallEffect::Unproved : fallback;
    auto exact_body=[&](const DirectBody &body) {
        const auto piece=image.runtime_piece(body.start);
        return piece && piece->entry==body.start && piece->begin==body.start &&
               piece->end>body.start && piece->end-body.start==body.size;
    };
    if (image.go_code(body->start) || (balance && !exact_body(*body))) return CallEffect::Unproved;
    CallWalk first;
    if (!walk && site && result_bytes && (root==ZYDIS_REGISTER_RAX || root==ZYDIS_REGISTER_XMM0)) walk=&first;
    auto enter=[&](std::uint32_t start,unsigned level) {
        if (level>=walk->entries.size() || std::find(walk->entries.begin(),walk->entries.begin()+level,start)!=walk->entries.begin()+level)
            return false;
        walk->entries[level]=start;
        return true;
    };
    if (walk && !enter(body->start,depth)) return fallback;
    bool trace_rdx=site && site->want_physical_rdx && site->leaf_reads && root==ZYDIS_REGISTER_RDX &&
        !result_bytes && !walk && !depth && call.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        call.opcode==0xe8 && call.length==5 && call.raw.imm[0].is_relative && !call_to_next(call) &&
        body->size<=64;
    if (trace_rdx) {
        const auto piece=image.runtime_piece(body->start);
        trace_rdx=piece && piece->entry==body->start && piece->begin==body->start &&
            piece->end-body->start==body->size;
    }
    if (site && site->want_physical_rdx && !trace_rdx) site->leaf_reads=nullptr;
    // Whole-program optimization sometimes keeps a volatile argument live
    // across a private leaf. Prove its returning path and every register write.
    std::array<std::uint32_t,48> local_path;
    auto &path=site ? site->path : local_path;
    unsigned first_write=48,last_write=0;
    unsigned defined_bytes=0,changed_bytes=0;
    // Route-local EAX proof, separate from ordinary call effects.
    enum class ZeroTail { Unknown, ZeroEax, SetAl };
    auto zero_tail=ZeroTail::Unknown;
    bool trace_eax=site && (site->route || (site->want_linear_eax && !depth)) &&
                   root==ZYDIS_REGISTER_RAX && result_bytes==15;
    if (trace_eax && site->route) site->route->zero_extend_al=false;
    unsigned literal_writes=0;
    LiteralWrite candidate;
    if (literal) {
        const auto piece=image.runtime_piece(body->start);
        if (!image.sysv_abi() || call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.operand_width!=64 ||
            call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_count_visible!=1 ||
            !call.raw.imm[0].is_relative || !piece || piece->entry!=body->start || piece->begin!=body->start ||
            piece->end-body->start!=body->size) literal=nullptr;
    }
    std::int64_t sp=0;
    bool check_frame=false,needs_save=check_save;
    for (unsigned off=0, n=0;off<body->size && n<path.size();++n) {
        if (walk) {
            if (!walk->remaining) return fallback;
            --walk->remaining;
        }
        Instruction op;
        path[n]=body->start+off;
        if (!decoder.read(image,path[n],op) || op.ins.length>body->size-off || opaque(op.ins))
            return check_save ? CallEffect::Unproved : fallback;
        if (site && site->leaf_reads && site->leaf_reads->valid)
            site->leaf_reads->valid=site->leaf_reads->add(path[n],op);
        if (trace_rdx && !site->leaf_reads->valid) {
            if (first_write!=48) return fallback;
            trace_rdx=false;
        }
        // Before a branch or nested call can fall back to the ABI, reject
        // any write observed before a full-width save, including aliases.
        if (needs_save) {
            for (unsigned i=0;i<op.ins.operand_count;++i)
                if (writes(op.op[i],root)) return CallEffect::Unproved;
            const bool push=op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH;
            if (push || (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && frame_slot(op.op[0],op.ins.address_width))) {
                const auto &src=op.op[push ? 0 : 1];
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==root) needs_save=false;
            }
        }
        if (!site && !walk && saved && vector<0 &&
            (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.mnemonic==ZYDIS_MNEMONIC_JMP))
            return branch_preservation(decoder,image,*body,root,fallback);
        if (site && site->route) {
            auto &route=*site->route;
            if (off+op.ins.length>route.owner.size()) return fallback;
            for (unsigned i=off;i<off+op.ins.length;++i) {
                if (route.owner[i] && route.owner[i]!=off+1) return fallback;
                route.owner[i]=static_cast<std::uint16_t>(off+1);
            }
            const bool conditional=op.ins.meta.category==ZYDIS_CATEGORY_COND_BR;
            if (conditional || op.ins.mnemonic==ZYDIS_MNEMONIC_JMP) {
                const auto &rel=op.ins.raw.imm[0];
                if (!rel.is_relative || rel.value.s<=0 || off+op.ins.length+rel.value.s>=std::int64_t(body->size)) {
                    const auto dest=rel.is_relative ? std::int64_t(path[n])+op.ins.length+rel.value.s : -1;
                    if (!conditional && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                        rel.is_relative && dest>=0 && dest<image.pe.image_size &&
                        (dest<body->start || dest>=std::int64_t(body->start)+body->size))
                        route.stop=ReturnPaths::Stop::OpaqueSibling;
                    return fallback;
                }
                off+=op.ins.length;
                const auto dest=off+static_cast<unsigned>(rel.value.s);
                if (conditional) {
                    if (route.count==route.depth || predicate(op.ins.mnemonic).empty()) return fallback;
                    auto flags=flag_producer(image,op.ins,std::span(path).first(n));
                    if (!flags) return fallback;
                    auto text=std::string(ZydisMnemonicGetString(op.ins.mnemonic))+" +0x"+hex_rva(body->start+dest)
                        +" ; +0x"+hex_rva(flags->rva)+" "+flags->text;
                    route.branches[route.count]={path[n],std::move(text),body->start};
                    if (!route.taken(route.count++)) continue;
                }
                off=dest;
                continue;
            }
            // A conditional helper must have no calls or stores. The
            // ordinary single-path tracer handles larger stack frames.
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return fallback;
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_RET) for (unsigned i=0;i<op.ins.operand_count;++i) {
                const auto &v=op.op[i];
                if (writes(v,ZYDIS_REGISTER_RSP) ||
                    (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))) {
                    if (!opaque(op.ins) && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NONE)
                        route.stop=ReturnPaths::Stop::OpaqueSibling;
                    return fallback;
                }
            }
        } else if (site && !depth && !saved && vector<0 && root!=ZYDIS_REGISTER_NONE &&
                   op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
            site->conditional=true;
            return fallback;
        }
        if (balance && op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) return CallEffect::Unproved;
        if (walk && op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (balance) return CallEffect::Unproved;
            if (trace_eax && !site->route) trace_eax=false;
            if (call_to_next(op.ins) || depth+1>=walk->entries.size()) return fallback;
            CallSite child{std::span(path).first(n),path[n],true};
            call_effect(decoder,image,path[n],op.ins,root,result_bytes,&child,walk,depth+1);
            if (!child.returned) return fallback;
            site->low_sp=std::min(site->low_sp,sp-8+child.low_sp);
            if (child.changed) {first_write=std::min(first_write,n); last_write=n;}
            changed_bytes|=child.changed;
            defined_bytes|=child.defined;
            site->assumes_frame|=child.assumes_frame;
            site->unwind_frame|=child.unwind_frame;
            off+=op.ins.length;
            continue;
        }
        if (walk && op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR) {
            if (trace_eax && !site->route) trace_eax=false;
            if (sp || site->tail_count==site->tails.size()) return fallback;
            if (balance && (site->tail_count || op.ins.length!=5 || op.ins.raw.prefix_count ||
                op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || off+op.ins.length!=body->size))
                return CallEffect::Unproved;
            body=direct_body(image,path[n],op.ins);
            if (!body || !enter(body->start,++depth) || (balance && !exact_body(*body))) return fallback;
            site->tails[site->tail_count++]=path[n];
            off=0;
            continue;
        }
        if (walk) {
            if (const auto delta=fixed_sp_change(op,root)) {
                if (balance) return CallEffect::Unproved;
                if (trace_eax && !site->route) trace_eax=false;
                sp+=*delta;
                if (sp>0) return fallback;
                site->low_sp=std::min(site->low_sp,sp);
                off+=op.ins.length;
                continue;
            }
        }
        if (vector>=0 && op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) {off+=op.ins.length;continue;}
        if (vector>=0 && op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) {
            if (vector<16) {first_write=std::min(first_write,n); last_write=n; defined_bytes|=15; changed_bytes|=15;}
            off+=op.ins.length;
            continue;
        }
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_count_visible) return CallEffect::Unproved;
            if ((site || root==ZYDIS_REGISTER_NONE) && (op.ins.operand_width!=64 || sp)) return CallEffect::Unproved;
            if (balance && (!check_frame || op.ins.length!=1 || op.ins.raw.prefix_count ||
                off+op.ins.length!=body->size)) return CallEffect::Unproved;
            const auto leaf=std::span(path).first(n);
            if (check_frame && !writes_caller_locals(decoder,image,*site,leaf)) return fallback;
            if (site) {
                site->returned=true; site->ret=n;
                site->changed=changed_bytes&result_bytes; site->defined=defined_bytes&result_bytes;
                const bool defined=site->defined==result_bytes;
                site->zero_extend_al=trace_eax && defined && zero_tail==ZeroTail::SetAl;
                if (site->route) {
                    site->route->defined=defined;
                    site->route->zero_extend_al=site->zero_extend_al;
                }
            }
            if (trace_rdx && site->leaf_reads->full_entry_copy(ZYDIS_REGISTER_RDX))
                return CallEffect::DefinedReturn;
            if (first_write==48 || (saved && restores_input(decoder,image,leaf,first_write,last_write,root))) {
                if (literal && op.ins.operand_width==64) *literal=candidate;
                return CallEffect::Preserved;
            }

            return result_bytes && (defined_bytes&result_bytes)==result_bytes ? CallEffect::DefinedReturn : CallEffect::Unproved;
        }
        switch (op.ins.meta.category) {
        case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_LOGICAL:
        case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_CMOV:
        case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_WIDENOP: break;
        case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX: case ZYDIS_CATEGORY_AVX2:
        case ZYDIS_CATEGORY_LOGICAL_FP: case ZYDIS_CATEGORY_CONVERT:
        case ZYDIS_CATEGORY_VFMA: case ZYDIS_CATEGORY_FMA4: break;
        case ZYDIS_CATEGORY_PUSH: case ZYDIS_CATEGORY_POP:
            if (!saved) return fallback;
            break;
        default:
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA && op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64) return fallback;
        }
        if (literal && !note_literal_write(op,path[n],literal_writes,candidate)) literal=nullptr;
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (trace_eax && !site->route &&
                ((v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) ||
                 (writes(v,ZYDIS_REGISTER_RAX) && (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))))
                if (trace_eax && !site->route) trace_eax=false;
            if (vector>=0 && v.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v.reg.value)==vector &&
                (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                if (i) return CallEffect::Unproved;
                const auto write=xmm_write(op.ins,op.op,result_bytes);
                if (write.affected) {
                    if (!write.known || write.masked) return CallEffect::Unproved;
                    first_write=std::min(first_write,n); last_write=n;
                    changed_bytes|=write.affected;
                    defined_bytes|=write.affected;
                }
            } else if (vector<0 && root!=ZYDIS_REGISTER_NONE && writes(v,root)) {
                if (trace_eax) {
                    const bool plain=i==0 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                                     !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE);
                    if (plain && v.reg.value==ZYDIS_REGISTER_EAX &&
                        op.ins.mnemonic==ZYDIS_MNEMONIC_XOR && op.ins.operand_count_visible==2 &&
                        op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.op[1].reg.value==v.reg.value)
                        zero_tail=ZeroTail::ZeroEax;
                    else if (plain && v.reg.value==ZYDIS_REGISTER_AL &&
                             op.ins.meta.category==ZYDIS_CATEGORY_SETCC && zero_tail!=ZeroTail::Unknown)
                        zero_tail=ZeroTail::SetAl;
                    else
                        zero_tail=ZeroTail::Unknown;
                }
                if (!saved && !result_bytes && (!trace_rdx || v.reg.value!=ZYDIS_REGISTER_RDX ||
                    !site->leaf_reads->full_entry_copy(ZYDIS_REGISTER_RDX))) return CallEffect::Unproved;
                if (result_bytes) {
                    const unsigned zeroed=v.reg.value==ZYDIS_REGISTER_EAX ? 0xf0 : 0;
                    auto bytes=accumulator_bytes(v.reg.value);
                    const auto effect=shift_write(op);
                    if (effect==ShiftWrite::Unchanged) bytes=0;
                    if (!((bytes|zeroed)&result_bytes)) continue;
                    changed_bytes|=bytes|zeroed;
                    if (v.actions&ZYDIS_OPERAND_ACTION_WRITE)
                        defined_bytes|=zeroed|(effect==ShiftWrite::Written ? bytes : 0);
                }
                first_write=std::min(first_write,n);
                last_write=n;
            }
            if (!saved && writes(v,ZYDIS_REGISTER_RSP)) return fallback;
            if (!saved && v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                !(walk && local_frame_write(op,v,sp)) && !fixed_data_write(image,path[n],op,v)) {
                if (!site || root==ZYDIS_REGISTER_NONE) return fallback;
                check_frame=true;
            }
        }
        off+=op.ins.length;
    }
    return fallback;
}

void append_input(NativeAnswer &out,NativeLine row,unsigned limit) {
    if (out.lines.size()<limit) out.lines.push_back(std::move(row));
    else out.limited=true;
}
void record_assumptions(const Image &image,NativeAnswer &out,OriginScan *scan,OriginAssumptions evidence) {
    if (scan) scan->assumptions.merge(evidence);
    evidence.note(out,image);
}
void note_call_effect(const Image &image,NativeAnswer &out,OriginScan *scan,const CallSite &site,CallEffect effect) {
    if (scan && site.needs_caller_path) scan->needs_operand_paths=true;
    record_assumptions(image,out,scan,{effect==CallEffect::Convention,site.assumes_frame,site.unwind_frame});
}

bool reads_incoming_pointer(const Decoder &decoder,const Image &image,std::span<const std::uint32_t> prefix,ZydisRegister base) {
    for (auto ip:prefix) {
        Instruction op;
        if (!decoder.read(image,ip,op) || op.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (writes(v,base) || (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))) return false;
        }
    }
    return true;
}
void partial_input(NativeAnswer &out,OriginScan *scan,bool comparison=true) {
    if (scan) {
        if (comparison) scan->partial_comparison=true;
        if (!comparison || !scan->operand_inputs) scan->uncertain=true;
    }
    const std::string_view tag=comparison ? "; comparison inputs partial" : "; partial callee inputs";
    if (out.scope.find(tag)==out.scope.npos) out.scope+=tag;
}

// A missing input has no separate producer. Keep its role on the
// consuming instruction if present, including both sides of a selection.
void missing_input(NativeAnswer &out,std::uint32_t use,std::string text,unsigned limit,const OriginScan *scan) {
    if (!scan || !scan->context.separate_inputs) {
        for (auto &row:out.lines) if (row.rva==use && !row.text.empty()) {
            row.text+=" ; "+text;
            return;
        }
    }
    append_input(out,{use,std::move(text)},limit);
}

bool trace_input(NativeAnswer &out,const Image &image,std::uint32_t entry,std::uint32_t ip,
                 std::span<const std::uint32_t> prior,bool reaches_entry,unsigned limit,
                 std::string_view label,ZydisRegister r,OriginScan arm,OriginScan *parent_scan,
                 OriginScan::OperandJoin *join=nullptr) {
    if (parent_scan) {
        arm.context=parent_scan->context;
        arm.join_call_inputs=parent_scan->join_call_inputs;
        arm.allow_compare_call_origin=parent_scan->allow_compare_call_origin;
        arm.callee_entry=parent_scan->callee_entry;
        arm.expand_comparison=parent_scan->expand_comparison;
    }
    const bool capture=parent_scan && parent_scan->operand_inputs && parent_scan->callee_entry;
    std::vector<OriginScan::OperandInput> nested;
    std::vector<OriginScan::StackInput> slots;
    if (capture) {arm.operand_inputs=&nested; arm.stack_operands=&slots;}
    const auto name=ZydisRegisterGetString(r);
    auto value=local_query(image,NativeMode::Origin,entry,ip,name,limit,prior,reaches_entry,&arm);
    const auto pending=arm.pending.empty() ? ZYDIS_REGISTER_NONE : gpr(arm.pending);
    const bool forward=capture && pending!=ZYDIS_REGISTER_NONE && parent(pending)!=ZYDIS_REGISTER_RSP;
    if (capture) {
        const std::string role(label.substr(0,label.ends_with(": ") ? label.size()-2 : label.size()));
        for (auto &input:nested) {
            input.role=role+" "+input.role;
            parent_scan->operand_inputs->push_back(std::move(input));
        }
        if (forward) parent_scan->operand_inputs->push_back({arm.pending_base ? role+" base" : role,ip,pending,{},false});
        for (auto slot:slots) parent_scan->operand_inputs->push_back({role+" stack input",ip,ZYDIS_REGISTER_NONE,slot,false});
        if (arm.entry_stack) parent_scan->operand_inputs->push_back({role,ip,ZYDIS_REGISTER_NONE,*arm.entry_stack,false});
    }
    if (parent_scan && !reaches_entry && ((!arm.pending.empty() && !forward) || arm.needs_stack_path || arm.needs_operand_paths))
        parent_scan->needs_operand_paths = true;
    record_assumptions(image,out,parent_scan,arm.assumptions);
    if (arm.partial_comparison) partial_input(out,parent_scan);
    const bool unresolved=arm.uncertain || (!arm.pending.empty() && !forward) || !value.error.empty();
    if (join && unresolved) {
        if (!reaches_entry && !forward && !arm.uncertain && !arm.pending_base && !arm.entry_stack &&
            !arm.needs_stack_path && !arm.needs_operand_paths && !arm.partial_comparison &&
            !value.limited && value.error.empty() && value.lines.empty() && pending==r &&
            !prior.empty() && (label=="lhs: " || label=="rhs: ")) {
            if (++join->missing==1) {
                join->operation=ip;
                join->first=prior.front();
                join->reg=arm.pending;
                join->role=label;
            }
        } else join->other_unresolved=true;
    }
    if (value.lines.empty() && !forward && !arm.entry_stack)
        missing_input(out,ip,std::string(label)+name+" (source unresolved)",limit,parent_scan);
    for (auto &row : value.lines) {
        row.text.insert(0,label);
        append_input(out,std::move(row),limit);
    }
    out.limited|=value.limited;
    return unresolved;
}

void operand_entry(NativeAnswer &out,const OriginScan::OperandInput &input,NativeLine row,unsigned limit) {
    auto anchor=std::find_if(out.lines.rbegin(),out.lines.rend(),[&](const NativeLine &line) {
        return line.rva==input.evidence && !line.text.empty();
    });
    if (anchor!=out.lines.rend()) anchor->text+=" ; "+input.role+": "+row.text;
    else append_input(out,{row.rva,input.role+": "+row.text},limit);
}

// Resolve the register at its actual use, before any later reassignment.
// Forward an unmodified callee input to the instruction that called it.
void register_input(NativeAnswer &out,const Image &image,std::uint32_t entry,std::uint32_t use,
                      std::span<const std::uint32_t> prior,bool reaches_entry,unsigned limit,
                      OriginScan::OperandInput input,OriginScan *scan) {
    OriginScan arm(scan);
    arm.expand_select=false; arm.expand_operands=false; arm.expand_comparison=false;
    arm.join_call_inputs=false;
    arm.callee_entry=scan && scan->callee_entry;
    const bool capture=scan && scan->operand_inputs;
    std::vector<OriginScan::StackInput> slots;
    if (capture) arm.stack_operands=&slots;
    auto value=local_query(image,NativeMode::Origin,entry,use,ZydisRegisterGetString(input.reg),limit,prior,reaches_entry,&arm);
    record_assumptions(image,out,scan,arm.assumptions);
    const auto root=arm.pending.empty() ? ZYDIS_REGISTER_NONE : gpr(arm.pending);
    const bool deferred=capture && root!=ZYDIS_REGISTER_NONE && parent(root)!=ZYDIS_REGISTER_RSP;
    const bool missing=arm.uncertain || !value.error.empty() || (!deferred && !arm.pending.empty());
    if (value.lines.size()==1 && value.lines.front().rva==entry && value.lines.front().text.starts_with("entry ") && !missing)
        operand_entry(out,input,std::move(value.lines.front()),limit);
    else if (missing && value.lines.empty())
        missing_input(out,use,input.role+": "+ZydisRegisterGetString(input.reg)+" (source unresolved)",limit,scan);
    else {
        if (missing && value.lines.back().text.find("unresolved")==std::string::npos) value.lines.back().text+=" (source unresolved)";
        if (!value.lines.empty()) value.lines.front().text.insert(0,input.role+": ");
        for (auto &row:value.lines) append_input(out,std::move(row),limit);
    }
    if (capture) {
        for (auto slot:slots) scan->operand_inputs->push_back({input.role+" stack input",input.evidence,ZYDIS_REGISTER_NONE,slot,input.comparison});
        if (arm.entry_stack) scan->operand_inputs->push_back({input.role,input.evidence,ZYDIS_REGISTER_NONE,*arm.entry_stack,input.comparison});
        if (deferred) {
            if (arm.pending_base && !input.role.ends_with(" base")) input.role+=" base";
            input.reg=root;
            scan->operand_inputs->push_back(std::move(input));
        }
    }
    out.limited|=value.limited;
    if (missing) {
        if (scan && !reaches_entry && !capture) scan->needs_operand_paths|=!arm.pending.empty() || arm.needs_operand_paths || arm.needs_stack_path;
        partial_input(out,scan,input.comparison);
    }
}

void append_tail_sites(std::vector<NativeLine> &rows,const Decoder &decoder,const Image &image,const CallSite &site) {
    for (auto ip:std::span(site.tails).first(site.tail_count)) {
        Instruction op;
        if (decoder.read(image,ip,op)) rows.push_back({ip,"tail: "+decoder.format(op,image.pe.image_base+ip)});
    }
}

void stack_operand_input(NativeAnswer &out,const Decoder &decoder,const Image &image,std::uint32_t entry,
                         std::span<const std::uint32_t> path,unsigned pos,bool reaches_entry,unsigned limit,
                         const StackHistory &stack,OriginScan::OperandInput input,std::int64_t start,
                         const StackHistory::Definition &def,OriginScan *scan) {
    if (def.index>=0) {
        const auto &write=stack.writes[def.index];
        const auto ip=path[def.index];
        Instruction op;
        if (decoder.read(image,ip,op)) {
            append_input(out,{ip,input.role+": stack store: "+decoder.format(op,image.pe.image_base+ip)},limit);
            const auto &src=op.op[write.source];
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return;
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                input.reg=register_part(src.reg.value,input.slot.bits,static_cast<unsigned>(start-write.address));
                if (input.reg!=ZYDIS_REGISTER_NONE) {
                    register_input(out,image,entry,ip,path.first(def.index),reaches_entry,limit,std::move(input),scan);
                    return;
                }
            }
        }
    } else if (def.argument) {
        auto text=StackHistory::argument_text(image,entry,def.argument,start,true);
        operand_entry(out,input,{entry,text.substr(3)},limit);
        return;
    } else if (def.reached_start && scan && scan->operand_inputs && scan->callee_entry && stack.before[pos].entry_coordinates &&
               StackHistory::incoming_slot(start,input.slot.bits)) {
        input.slot.offset=start;
        scan->operand_inputs->push_back(std::move(input));
        return;
    }
    missing_input(out,path[pos],input.role+": stack value unresolved",limit,scan);
    if (scan && !reaches_entry && def.reached_start && !scan->callee_entry) scan->needs_stack_path=true;
    partial_input(out,scan,input.comparison);
}

// Near CALL/RET leave these instructions' inputs unchanged. Replaying the
// two bounded spans together lets the existing operand and condition tracer
// pair several callee inputs with their actual caller definitions.
std::optional<NativeAnswer> register_call_inputs(const Decoder &decoder,const Image &image,const CallSite &site,
                                                std::uint32_t entry,ZydisRegister wanted,unsigned limit,OriginScan &scan) {
    std::array<std::uint32_t,128> history;
    if (site.caller.size()+site.ret>history.size()) return {};
    for (auto ip:std::span(site.path).first(site.ret)) {
        Instruction ins;
        if (!decoder.read(image,ip,ins)) return {};
        for (unsigned i=0;i<ins.ins.operand_count;++i) {
            const auto &op=ins.op[i];
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY ||
                (op.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(op.reg.value)==ZYDIS_REGISTER_RSP)) return {};
        }
    }
    auto split=std::copy(site.caller.begin(),site.caller.end(),history.begin());
    auto end=std::copy_n(site.path.begin(),site.ret,split);
    OriginScan joined(&scan);
    joined.join_call_inputs=false;
    joined.expand_comparison=scan.expand_comparison;
    joined.callee_entry=scan.callee_entry;
    std::vector<OriginScan::OperandInput> inputs;
    if (scan.operand_inputs) joined.operand_inputs=&inputs;
    auto result=local_query(image,NativeMode::Origin,entry,site.path[site.ret],ZydisRegisterGetString(wanted),
                            limit,std::span(history.begin(),end),site.reaches_entry,&joined);
    if (result.lines.empty() || !result.error.empty() || result.limited || !joined.pending.empty() ||
        ((joined.uncertain || joined.needs_operand_paths || joined.needs_stack_path) && !joined.partial_comparison)) return {};
    scan.assumptions.merge(joined.assumptions);
    for (auto &input:inputs) scan.operand_inputs->push_back(std::move(input));
    if (joined.partial_comparison) partial_input(result,&scan);
    return result;
}
void operand_sources(NativeAnswer &out,const Image &image,std::uint32_t entry,std::uint32_t ip,
                     std::span<const std::uint32_t> prior,bool reaches_entry,unsigned limit,OriginScan *origin,
                     ZydisRegister first,std::string_view first_label,ZydisRegister second,std::string_view second_label,
                     OriginScan::OperandJoin *join=nullptr) {
    OriginScan arm;
    arm.expand_operands=false;
    arm.expand_select=!origin || origin->expand_select;
    bool unresolved=false;
    const auto input=[&](ZydisRegister r,std::string_view label) {
        if (r>=ZYDIS_REGISTER_AL && r<=ZYDIS_REGISTER_R15)
            unresolved|=trace_input(out,image,entry,ip,prior,reaches_entry,limit,label,r,arm,origin,join);
    };
    const auto start=out.lines.size();
    input(first,first_label);
    const auto split=out.lines.size();
    input(second,second_label);
    // Two operands can share a chain of definitions, e.g. two loads
    // through one base. Require the exact same instructions, each used
    // just once on this path. Keep the first occurrence so a shared
    // source cannot move to a later page.
    if (!out.limited && (!origin || (!origin->callee_entry && !origin->context.separate_inputs))) {
        std::size_t n=0;
        while (n<split-start && n<out.lines.size()-split) {
            auto &a=out.lines[split-n-1];
            const auto &b=out.lines[out.lines.size()-n-1];
            if (a.rva!=b.rva || a.reader_entry!=b.reader_entry || !a.text.starts_with(first_label) ||
                !b.text.starts_with(second_label) ||
                std::string_view(a.text).substr(first_label.size())!=std::string_view(b.text).substr(second_label.size()) ||
                std::count(prior.begin(),prior.end(),a.rva)!=1) break;
            a.text.replace(first_label.size()-2,2,"/"+std::string(second_label));
            ++n;
        }
        if (n) out.lines.resize(out.lines.size()-n);
    }
    if (unresolved) {
        if (origin) origin->uncertain=true;
        out.scope+="; additional operand sources unresolved";
    }
}

struct RegisterInputs {
    std::array<std::pair<ZydisRegister, std::string>, 4> items{};
    unsigned count = 0;
    auto used() { return std::span(items).first(count); }
    void add(ZydisRegister r, std::string_view label) {
        if (r < ZYDIS_REGISTER_AL || r > ZYDIS_REGISTER_R15) return;
        for (auto &[reg, name] : used()) if (reg == r) {
            name.append("/").append(label);
            return;
        }
        items[count++] = {r, std::string(label)};
    }
};

// DIV and one-operand MUL name just one input in assembly. Keep the two
// halves of a dividend distinct even when a compiler normally sign-extends it.
void implicit_math_sources(NativeAnswer &out, const Decoder &decoder, const Image &image, const Instruction &ins,
                           unsigned output, ZydisRegister wanted, std::uint32_t entry,
                           std::span<const std::uint32_t> path, bool reaches_entry, unsigned limit, OriginScan *scan) {
    const auto m = ins.ins.mnemonic;
    const bool division = m == ZYDIS_MNEMONIC_IDIV || m == ZYDIS_MNEMONIC_DIV;
    const bool mulx = m == ZYDIS_MNEMONIC_MULX;
    const auto &src = ins.op[mulx ? 2 : 0];
    const auto bits = src.size;
    const bool byte_pair = bits == 8 && wanted == ZYDIS_REGISTER_AX;
    const bool high = mulx ? output == 0 || ins.op[0].reg.value == ins.op[1].reg.value :
                      bits == 8 ? wanted == ZYDIS_REGISTER_AH : parent(wanted) == ZYDIS_REGISTER_RDX;
    const char *role;
    if (byte_pair) role = division ? "AH=remainder, AL=quotient" : "product";
    else if (division) role = high ? "remainder" : "quotient";
    else role = high ? "high product" : "low product";
    const auto writer = out.lines.size() - 1;
    out.lines[writer].text += std::string(" (") + role + ")";
    if (scan && !scan->expand_operands) { scan->uncertain = true; return; }

    const auto pos = static_cast<unsigned>(path.size() - 1);
    bool incomplete = false;
    const auto dividend_low=register_part(ZYDIS_REGISTER_RAX,bits);
    const bool inspect_low=m==ZYDIS_MNEMONIC_DIV && (bits==32 || bits==64) &&
        src.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(src.reg.value)!=ZYDIS_REGISTER_RAX &&
        parent(src.reg.value)!=ZYDIS_REGISTER_RDX && scan && scan->allow_unambiguous_local_sources &&
        scan->expand_returns && !scan->callee_entry && !scan->operand_inputs &&
        pos && pos<=24;
    std::optional<std::uint32_t> low_writer;
    std::pair<std::size_t,std::size_t> divisor_rows{};
    auto trace = [&](ZydisRegister r, std::string label, unsigned use) {
        OriginScan arm;
        arm.expand_operands = false;
        arm.expand_select = !scan || scan->expand_select;
        const auto first=out.lines.size();
        incomplete |= trace_input(out, image, entry, path[use], path.first(use), reaches_entry, limit,
                                  label + ": ", r, arm, scan);
        if (inspect_low && use==pos && r==dividend_low && out.lines.size()==first+1 &&
            out.lines[first].rva<path[pos])
            low_writer=out.lines[first].rva;
        if (inspect_low && use==pos && r==src.reg.value) divisor_rows={first,out.lines.size()};
    };
    // The explicit operand can reuse an implicit register. Trace its value
    // once and retain both roles. A memory operand can contribute two GPRs.
    RegisterInputs inputs;
    if (division && bits == 8) inputs.add(ZYDIS_REGISTER_AX, "dividend");
    else {
        const auto low = register_part(mulx ? ZYDIS_REGISTER_RDX : ZYDIS_REGISTER_RAX, bits);
        inputs.add(low, division ? "dividend low" : "lhs");
        if (division) {
            const auto extend = bits == 64 ? ZYDIS_MNEMONIC_CQO : bits == 32 ? ZYDIS_MNEMONIC_CDQ : ZYDIS_MNEMONIC_CWD;
            Instruction previous;
            if (pos && decoder.read(image, path[pos - 1], previous) && previous.ins.mnemonic == extend)
                append_input(out, {path[pos - 1], "dividend high: " + std::string(ZydisMnemonicGetString(extend)) +
                    " (sign of " + ZydisRegisterGetString(low) + ")"}, limit);
            else inputs.add(register_part(ZYDIS_REGISTER_RDX, bits), "dividend high");
        }
    }
    const std::string operand = division ? "divisor" : "rhs";
    if (src.type == ZYDIS_OPERAND_TYPE_REGISTER) inputs.add(src.reg.value, operand);
    else if (src.type == ZYDIS_OPERAND_TYPE_MEMORY) {
        bool stack_value = false;
        if (stack_address_operand(ins,src)) {
            const StackHistory stack(decoder, image, path, true);
            const auto &frame = stack.before[pos];
            const auto slot = frame.memory;
            if (slot != Frame::unknown) {
                stack_value = true;
                if (frame.assumes_call_frame) record_assumptions(image,out,scan,{.call_frame=true});
                const auto def = stack.find(pos, slot, bits, reaches_entry && frame.entry_coordinates);
                if (def.argument)
                    out.lines[writer].text += StackHistory::argument_text(image, entry, def.argument, slot, true);
                else if (def.index >= 0) {
                    const auto &write = stack.writes[def.index];
                    Instruction store;
                    if (decoder.read(image, path[def.index], store)) {
                        append_input(out, {path[def.index], operand + " store: " +
                            decoder.format(store, image.pe.image_base + path[def.index])}, limit);
                        const auto &value = store.op[write.source];
                        if (value.type == ZYDIS_OPERAND_TYPE_REGISTER) {
                            const auto r = register_part(value.reg.value, bits, static_cast<unsigned>(slot - write.address));
                            if (r != ZYDIS_REGISTER_NONE) trace(r, operand, def.index);
                            else incomplete = true;
                        }
                    } else incomplete = true;
                } else {
                    incomplete = true;
                    if (scan) scan->needs_stack_path |= def.reached_start && !reaches_entry;
                }
            }
        }
        if (!stack_value) {
            inputs.add(src.mem.base, operand + " base");
            inputs.add(src.mem.index, operand + " index");
            incomplete |= src.mem.segment == ZYDIS_REGISTER_FS || src.mem.segment == ZYDIS_REGISTER_GS;
        }
    }
    for (const auto &[reg, label] : inputs.used()) trace(reg, label, pos);
    if (low_writer && !out.limited && out.lines.size()<limit) {
        // Work only within the same ordered, already selected history.
        // No callee, frame lookup or predecessor expansion belongs to
        // the optional one-level inspection of the low dividend.
        const auto prior=path.first(pos);
        Instruction producer;
        unsigned at=pos;
        bool safe=true;
        for (unsigned i=0;i<pos && safe;++i) {
            const auto ip=prior[i];
            Instruction item;
            if ((i && prior[i-1]>=ip) || !decoder.read(image,ip,item) || opaque(item.ins) ||
                item.ins.meta.category==ZYDIS_CATEGORY_CALL ||
                item.ins.meta.category==ZYDIS_CATEGORY_RET ||
                item.ins.meta.category==ZYDIS_CATEGORY_POP ||
                item.ins.meta.category==ZYDIS_CATEGORY_PUSH) {safe=false;break;}
            for (unsigned k=0;k<item.ins.operand_count;++k) {
                const auto &o=item.op[k];
                if (o.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (o.mem.base==ZYDIS_REGISTER_RSP || o.mem.base==ZYDIS_REGISTER_RBP ||
                     o.mem.segment==ZYDIS_REGISTER_FS || o.mem.segment==ZYDIS_REGISTER_GS)) safe=false;
            }
            if (ip==*low_writer) {producer=item;at=i;}
        }
        if (safe && at<pos && producer.ins.operand_count_visible==2 &&
            producer.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && producer.op[0].reg.value==dividend_low) {
            const auto &right=producer.op[1];
            const bool binary=binary_update(producer.ins.mnemonic) &&
                producer.op[0].actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                right.type==ZYDIS_OPERAND_TYPE_REGISTER && right.size==bits &&
                right.actions==ZYDIS_OPERAND_ACTION_READ &&
                !(right.reg.value==dividend_low &&
                  (producer.ins.mnemonic==ZYDIS_MNEMONIC_XOR || producer.ins.mnemonic==ZYDIS_MNEMONIC_SUB));
            const bool affine=producer.ins.mnemonic==ZYDIS_MNEMONIC_LEA && producer.ins.address_width==64 &&
                producer.op[0].actions==ZYDIS_OPERAND_ACTION_WRITE &&
                right.type==ZYDIS_OPERAND_TYPE_MEMORY && right.mem.type==ZYDIS_MEMOP_TYPE_AGEN &&
                right.mem.base>=ZYDIS_REGISTER_RAX && right.mem.base<=ZYDIS_REGISTER_R15 &&
                right.mem.index>=ZYDIS_REGISTER_RAX && right.mem.index<=ZYDIS_REGISTER_R15;
            if (binary || affine) {
                RegisterInputs operands;
                operands.add(binary ? dividend_low : right.mem.base,binary ? "dividend lhs" : "dividend base");
                operands.add(binary ? right.reg.value : right.mem.index,binary ? "dividend rhs" : "dividend index");
                std::vector<NativeLine> additions;
                std::vector<std::pair<std::size_t,std::string>> shared;
                bool complete=true;
                for (const auto &[reg, role]:operands.used()) {
                    OriginScan part(scan);
                    part.expand_operands=false;
                    part.expand_select=false;
                    part.expand_comparison=false;
                    part.join_call_inputs=false;
                    NativeAnswer extra;
                    trace_input(extra,image,entry,*low_writer,prior.first(at),reaches_entry,limit,
                                role+": ",reg,part,&part);
                    if (extra.limited || part.needs_stack_path) {complete=false;break;}
                    std::optional<std::size_t> shared_anchor;
                    for (auto &row:extra.lines) {
                        if (row.rva>=*low_writer ||
                            !std::binary_search(prior.begin(),prior.begin()+at,row.rva)) {complete=false;break;}
                        // Same physical instruction, once in this ordered
                        // path. Do not identify it by a register or text.
                        if (row.rva!=entry) {
                            auto first=out.lines.begin()+divisor_rows.first;
                            auto last=out.lines.begin()+divisor_rows.second;
                            auto found=std::find_if(first,last,[&](const auto &old) {
                                return old.rva==row.rva && old.reader_entry==row.reader_entry;
                            });
                            if (found!=last) {
                                if (!shared_anchor) shared_anchor=found-out.lines.begin();
                                continue;
                            }
                        }
                        additions.push_back(std::move(row));
                    }
                    if (!complete) break;
                    if (shared_anchor) shared.emplace_back(*shared_anchor,role);
                }
                // Preserve the old roles, rows and uncertainty. An extra
                // dividend source is evidence, not another runtime read.
                if (complete && !additions.empty() && additions.size()<=limit-out.lines.size()) {
                    for (const auto &[index,role]:shared) out.lines[index].text+=" ; also feeds "+role;
                    for (auto &row:additions) append_input(out,std::move(row),limit);
                }
            }
        }
    }
    if (incomplete) {
        if (scan) scan->uncertain = true;
        out.scope += "; additional operand sources unresolved";
    }
}

void shifted_inputs(NativeAnswer &out, const Image &image, const Instruction &op, std::uint32_t entry,
                    std::uint32_t use, std::span<const std::uint32_t> prior, bool reaches_entry,
                    unsigned limit, OriginScan *origin) {
    const auto count = shift_count(op);
    const bool funnel = funnel_shift(op.ins.mnemonic);
    const auto width = op.op[0].size;
    if (funnel && count.immediate && count.masked > width) {
        out.scope += "; undefined shift result";
        if (origin) origin->uncertain = true;
        return;
    }
    if (origin && !origin->expand_operands) { origin->uncertain = true; return; }
    RegisterInputs inputs;
    if (!funnel || !count.immediate || count.masked != width) inputs.add(op.op[0].reg.value, "value");
    if (funnel) inputs.add(op.op[1].reg.value, "shifted in");
    if (!count.immediate) inputs.add(op.op[op.ins.operand_count_visible - 1].reg.value, "count");
    bool unresolved = false;
    if (carry_rotate(op.ins.mnemonic)) {
        if (auto flags = flag_producer(image, op.ins, prior)) {
            flags->text.insert(0, "carry: ");
            append_input(out, std::move(*flags), limit);
        } else {
            unresolved = true;
            if (origin && !reaches_entry) origin->needs_operand_paths = true;
        }
    }
    OriginScan arm;
    arm.expand_operands = false;
    arm.expand_select = !origin || origin->expand_select;
    for (const auto &[reg, label] : inputs.used())
        unresolved |= trace_input(out, image, entry, use, prior, reaches_entry, limit, label + ": ", reg, arm, origin);
    if (funnel && !count.immediate && width == 16) out.scope += "; result undefined for masked counts above 16";
    if (unresolved) {
        if (origin) origin->uncertain = true;
        out.scope += "; additional shift inputs unresolved";
    }
}

// CMOV consumes flags and data from different points. If a compared
// register was reused, show its definition at CMP, before the later write.
void comparison_inputs(const Decoder &decoder,const Image &image,std::uint32_t entry,
                       std::span<const std::uint32_t> prior,bool reaches_entry,NativeLine &flags,
                       bool capture_compare_call) {
    if (prior.empty() || prior.back()==flags.rva) return;
    const auto at=std::find(prior.rbegin(),prior.rend(),flags.rva);
    Instruction compare;
    if (at==prior.rend() || !decoder.read(image,flags.rva,compare) ||
        (compare.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && compare.ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return;
    for (unsigned i=0;i<compare.ins.operand_count_visible;++i) {
        const auto &operand=compare.op[i];
        if (operand.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto reg=operand.reg.value;
        if (reg<ZYDIS_REGISTER_AL || reg>ZYDIS_REGISTER_R15 ||
            (i && compare.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && compare.op[0].reg.value==reg)) continue;
        bool changed=false;
        for (auto it=at.base();it!=prior.end() && !changed;++it) {
            Instruction next;
            if (!decoder.read(image,*it,next)) return;
            for (unsigned j=0;j<next.ins.operand_count;++j) {
                const auto &write=next.op[j];
                if (writes(write,parent(reg)) && (operand.size!=8 || write.size!=8 || write.reg.value==reg)) changed=true;
            }
        }
        if (!changed) continue;
        const auto name=ZydisRegisterGetString(reg);
        OriginScan source;
        source.first_write_only=true;
        source.capture_compare_call=capture_compare_call && image.is_elf() && image.sysv_abi() &&
            (reg==ZYDIS_REGISTER_EAX || reg==ZYDIS_REGISTER_RAX);
        const auto path=prior.first(at.base()-prior.begin()-1);
        auto value=local_query(image,NativeMode::Origin,entry,flags.rva,name,1,path,reaches_entry,&source);
        if (value.lines.empty() || source.assumptions.callee_save) continue;
        const auto &row=value.lines.front();
        if (source.uncertain) {
            if (source.possible_return && source.compare_call_at==row.rva && row.rva!=UINT32_MAX &&
                value.lines.size()==1 && !value.limited && value.error.empty())
                flags.text+=" ; "+std::string(name)+" at compare: after call +0x"+hex_rva(row.rva)+
                            " (value unresolved)";
            continue;
        }
        flags.text+=" ; "+std::string(name)+" at compare: +0x"+hex_rva(row.rva)+" "+row.text;
    }
}

void select_sources(NativeAnswer &out,const Decoder &decoder,const Image &image,const Instruction &item,
                    std::uint32_t entry,std::uint32_t ip,std::span<const std::uint32_t> prior,
                    bool reaches_entry,unsigned limit,OriginScan *origin,ZydisRegister wanted) {
    const auto &src=item.op[1], &dst=item.op[0];
    bool incomplete=false;
    bool outer_flags=false;
    auto input=[&](std::string_view label,ZydisRegister r) {
        OriginScan arm;
        arm.expand_select=false;
        arm.expand_operands=!origin || origin->expand_operands;
        if (outer_flags && label=="if false: " && origin && origin->expand_returns && !origin->callee_entry &&
            !origin->operand_inputs && reaches_entry && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            dst.reg.value==ZYDIS_REGISTER_EAX && wanted==dst.reg.value)
            arm.select_literal_complement=true;
        incomplete|=trace_input(out,image,entry,ip,prior,reaches_entry,limit,label,r,arm,origin);
    };
    const auto bits=std::min<unsigned>(dst.size,ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted));
    const unsigned byte=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0;
    const auto old=register_part(dst.reg.value,bits,byte);
    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) {
        input("both: ",old);
    } else {
        BranchFlags::ZeroResult zero{parent(wanted),ip};
        const bool wanted_full=wanted==zero.root && wanted>=ZYDIS_REGISTER_RAX &&
            wanted<=ZYDIS_REGISTER_R15 && wanted!=ZYDIS_REGISTER_RSP &&
            wanted!=ZYDIS_REGISTER_RBP;
        const bool check_zero=origin && origin->allow_owned_stack_witness && !origin->callee_entry &&
            !origin->operand_inputs && wanted_full && (dst.size==32 || dst.size==64) &&
            item.ins.mnemonic==ZYDIS_MNEMONIC_CMOVNZ && item.ins.cpu_flags &&
            item.ins.cpu_flags->tested==ZYDIS_CPUFLAG_ZF && src.type==ZYDIS_OPERAND_TYPE_REGISTER;
        std::optional<std::uint32_t> zero_at;
        if (auto flags=flag_producer(image,item.ins,prior,check_zero ? &zero : nullptr)) {
            outer_flags=true;
            if (zero.proven) zero_at=flags->rva;
            comparison_inputs(decoder,image,entry,prior,reaches_entry,*flags,
                origin && origin->allow_compare_call_origin && !origin->callee_entry &&
                !origin->operand_inputs && origin->join_call_inputs);
            flags->text.insert(0,"flags: ");
            append_input(out,std::move(*flags),limit);
        }
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto part=register_part(src.reg.value,bits,byte);
            if (part!=ZYDIS_REGISTER_NONE) input("if true: ",part);
            else input("if true (bits 8..15): ",src.reg.value);
        }
        else {
            std::array<char,192> text{};
            if (ZYAN_SUCCESS(ZydisFormatterFormatOperand(&intel_decoder().formatter,&item.ins,&src,text.data(),text.size(),
                                                         image.pe.image_base+ip,nullptr)))
                append_input(out,{ip,std::string(byte ? "if true (bits 8..15): " : "if true: ")+text.data()},limit);
            else incomplete=true;
        }
        const auto false_rows=out.lines.size();
        input("if false: ",old);
        // The OR sources still explain when the condition holds. Keep them
        // and annotate only the already visible producer of the false value.
        if (zero_at && false_rows<out.lines.size() && out.lines[false_rows].rva==*zero_at)
            out.lines[false_rows].text+=" ; false result: "+std::string(ZydisRegisterGetString(wanted))+
                " = 0 (ZF = 1)";
    }
    if (incomplete) {
        if (origin) origin->uncertain=true;
        out.scope+="; additional sources unresolved";
    }
}

// The ELF process entry is not a call from an ordinary SysV function.
bool sysv_function(const Image &image,std::uint32_t entry) {
    return image.sysv_abi() && !image.go_code(entry) &&
           !(image.is_elf() && image.has_entry() && image.pe.entry_rva==entry);
}

// This does not classify the call itself, its result, or any GPR/XMM
// preservation. The only conclusion is no instruction writes to memory
// or SP/BP before any ordinary returning edge in this small exact body.
struct ReadonlySpillLeaf {
    std::array<std::uint16_t,256> owner{};
    std::array<std::uint8_t,256> mark{};
    unsigned paid=0;
    bool branched=false;
    bool claim(unsigned off,unsigned length) {
        if (owner[off] && owner[off]!=off+1) return false;
        for (unsigned i=off;i<off+length;++i) {
            if (owner[i] && owner[i]!=off+1) return false;
            owner[i]=static_cast<std::uint16_t>(off+1);
        }
        mark[off]=1;
        return true;
    }
    bool pure(const Instruction &op) {
        const auto &ins=op.ins;
        if (opaque(ins) || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_LOCK)))
            return false;
        switch (ins.meta.category) {
        case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_CMOV: case ZYDIS_CATEGORY_CONVERT:
        case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_LOGICAL: case ZYDIS_CATEGORY_LOGICAL_FP:
        case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_SHIFT:
        case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_WIDENOP: break;
        default:
            if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64)
                return false;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_LDMXCSR || ins.mnemonic==ZYDIS_MNEMONIC_STMXCSR)
            return false;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                 v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS)) return false;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto r=parent(v.reg.value);
                const bool gpr=r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15;
                const bool flags=r==ZYDIS_REGISTER_RFLAGS || r==ZYDIS_REGISTER_EFLAGS || r==ZYDIS_REGISTER_FLAGS;
                if (r==ZYDIS_REGISTER_RSP || r==ZYDIS_REGISTER_RBP || (!gpr && !flags && xmm_id(r)<0)) return false;
            }
        }
        return true;
    }
    struct Node {
        std::uint16_t off;
        std::array<std::uint16_t,2> edges{};
        std::uint8_t count=0,next=0;
    };
    bool decode_node(const Image &image,const DirectBody &body,unsigned off,Node &node) {
        Instruction op;
        if (!Decoder{}.read(image,body.start+off,op) ||
            !op.ins.length || op.ins.length>body.size-off || !claim(off,op.ins.length)) return false;
        const auto &ins=op.ins;
        const auto kind=ins.meta.category;
        if (opaque(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_REP|
            ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE))) return false;
        if (kind==ZYDIS_CATEGORY_RET)
            return ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                !ins.operand_count_visible && ins.operand_width==64;
        const auto add=[&](std::int64_t next) {
            if (next<0 || next>=static_cast<std::int64_t>(body.size)) return false;
            node.edges[node.count++]=static_cast<std::uint16_t>(next);
            return true;
        };
        const auto next=std::int64_t(off)+ins.length;
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            const auto &rel=ins.raw.imm[0];
            const bool conditional=kind==ZYDIS_CATEGORY_COND_BR;
            branched|=conditional;
            if (!rel.is_relative || (conditional && predicate(ins.mnemonic).empty()) ||
                (!conditional && ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return false;
            return (!conditional || add(next)) && add(next+rel.value.s);
        }
        return ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NONE && kind!=ZYDIS_CATEGORY_CALL &&
            !terminal_instruction(ins,image.pe.subsystem) && pure(op) && add(next);
    }
    bool run(const Image &image,const DirectBody &body) {
        std::array<Node,64> pending;
        unsigned depth=0;
        const auto add=[&](unsigned off) {
            if (mark[off]==1) return false;
            if (mark[off]==2) return true;
            if (owner[off] || paid==pending.size()) return false;
            ++paid;
            auto &node=pending[depth++];
            node=Node{static_cast<std::uint16_t>(off)};
            return decode_node(image,body,off,node);
        };
        if (!add(0)) return false;
        while (depth) {
            auto &node=pending[depth-1];
            if (node.next==node.count) {
                mark[node.off]=2;
                --depth;
            } else if (!add(node.edges[node.next++])) return false;
        }
        return branched;
    }
};

bool readonly_spill_leaf(const Image &image,std::uint32_t call_ip,const Instruction &call) {
    const auto &ins=call.ins;
    if (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ins.operand_width!=64 || !ins.raw.imm[0].is_relative || call_to_next(ins) ||
        !image.is_elf() || !image.sysv_abi() || image.go_code(call_ip)) return false;
    const auto body=direct_body(image,call_ip,ins);
    if (!body || image.go_code(body->start)) return false;
    const auto piece=image.runtime_piece(body->start);
    if (!piece || piece->begin!=body->start || piece->entry!=body->start ||
        piece->end-body->start!=body->size || body->size>256) return false;
    ReadonlySpillLeaf proof;
    return proof.run(image,*body);
}

// Small forward-only explicit f32 return proof. Branch enumeration and
// write validation use the same return walker as integer Origin. This
// does not specialize the target with caller memory or cache a result.
static std::vector<NativeLine> scalar_return_sources(const Decoder &decoder,const Image &image,
        std::uint32_t ip,const ZydisDecodedInstruction &call) {
    if (call.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || call.opcode!=0xe8 ||
        call.length!=5 || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.operand_width!=64 || !call.raw.imm[0].is_relative || call_to_next(call))
        return {};
    const auto body=direct_body(image,ip,call);
    if (!body || body->size>96) return {};
    const auto piece=image.runtime_piece(body->start);
    if (!piece || piece->entry!=body->start || piece->begin!=body->start ||
        piece->end-body->start!=body->size) return {};
    ReturnPaths route;
    CallWalk walk;
    walk.remaining=64;
    std::vector<NativeLine> guards,values;
    bool load=false,zero=false;
    do {
        if (values.size()==4) return {};
        CallSite site{{},ip,false};
        site.route=&route;
        if (call_effect(decoder,image,ip,call,ZYDIS_REGISTER_XMM0,1,&site,&walk)!=CallEffect::DefinedReturn ||
            !route.defined || !route.count || !site.returned || !site.ret || site.tail_count)
            return {};
        const auto writer=site.path[site.ret-1];
        Instruction def;
        if (!decoder.read(image,writer,def) || std::uint64_t(writer)+def.ins.length!=site.path[site.ret] ||
            def.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            def.ins.operand_count_visible!=2 || def.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            def.op[0].reg.value!=ZYDIS_REGISTER_XMM0) return {};
        const auto lane=xmm_write(def.ins,def.op,1);
        if (!lane.known || lane.masked || lane.affected!=1) return {};
        const auto &src=def.op[1];
        // Name the physical memory observation, not a caller-side reload
        // or a guessed value. A self-zeroing writer is exact at this lane.
        const bool mem=def.ins.mnemonic==ZYDIS_MNEMONIC_MOVSS && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            src.size==32 && def.ins.address_width==64 &&
            src.actions==ZYDIS_OPERAND_ACTION_READ && src.mem.segment!=ZYDIS_REGISTER_FS &&
            src.mem.segment!=ZYDIS_REGISTER_GS;
        const bool clear=(def.ins.mnemonic==ZYDIS_MNEMONIC_PXOR || def.ins.mnemonic==ZYDIS_MNEMONIC_XORPS) &&
            src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_XMM0;
        if (!mem && !clear) return {};
        load|=mem;
        zero|=clear;
        std::string label="return if ";
        for (unsigned i=0;i<route.count;++i) {
            const auto &branch=route.branches[i];
            if (i) label+=", ";
            label+="+0x"+hex_rva(branch.rva)+(route.taken(i) ? " taken" : " fall-through");
            const auto seen=std::find_if(guards.begin(),guards.end(),
                [&](const NativeLine &r){return r.rva==branch.rva;});
            if (seen==guards.end()) guards.push_back(branch);
            else if (seen->text!=branch.text) return {};
        }
        label+=": "+decoder.format(def,image.pe.image_base+writer);
        label+=mem ? " ; f32 load, memory value unresolved" : " ; xmm0.f32 bits = 0";
        values.push_back({writer,std::move(label),body->start});
    } while (route.next());
    if (!load || !zero) return {};
    for (auto &value:values) guards.push_back(std::move(value));
    return guards;
}

// Accumulate dependencies backwards in one pass. Each bit in active selects
// a register; live holds its requested lanes. A spill contributes its source
// at the store, after intervening register definitions have been passed.
class XmmTrace {
    const Decoder &decoder;
    const Image &image;
    std::uint32_t entry;
    std::span<const std::uint32_t> path;
    bool reaches_entry;
    unsigned limit;
    OriginScan &scan;
    NativeAnswer out;
    std::array<unsigned,32> live{};
    std::uint32_t active=0;
    struct Spill { unsigned pos,lanes; ZydisRegister source; };
    std::vector<Spill> spills;
    std::optional<StackHistory> stack;
    bool entry_copy_attempted=false,spill_leaf_attempted=false;

    // Verify only the short original entry prefix before the capture.
    // This does not run any nested Origin or call analysis.
    bool vector_entry_before(OriginScan::VectorCopy copy) const {
        if (copy.position>=path.size() || copy.position>16 || path.front()!=entry) return false;
        std::uint64_t next=entry;
        for (unsigned i=0;i<copy.position;++i) {
            Instruction op;
            if (path[i]!=next || !decoder.read(image,path[i],op) || opaque(op.ins)) return false;
            const auto kind=op.ins.meta.category;
            if (kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_COND_BR ||
                kind==ZYDIS_CATEGORY_UNCOND_BR || kind==ZYDIS_CATEGORY_RET) return false;
            switch (op.ins.mnemonic) {
            case ZYDIS_MNEMONIC_VZEROALL:
            case ZYDIS_MNEMONIC_FXRSTOR: case ZYDIS_MNEMONIC_FXRSTOR64:
            case ZYDIS_MNEMONIC_XRSTOR: case ZYDIS_MNEMONIC_XRSTOR64:
            case ZYDIS_MNEMONIC_XRSTORS: case ZYDIS_MNEMONIC_XRSTORS64: return false;
            default: break;
            }
            for (unsigned n=0;n<op.ins.operand_count;++n) {
                const auto &v=op.op[n];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    xmm_id(v.reg.value)==static_cast<int>(copy.id)) return false;
            }
            next+=op.ins.length;
        }
        return path[copy.position]==next;
    }

    void need(unsigned id,unsigned lanes) {
        live[id]|=lanes;
        if (live[id]) active|=std::uint32_t{1}<<id;
    }
    void consume(unsigned id,unsigned lanes) {
        live[id]&=~lanes;
        if (!live[id]) active&=~(std::uint32_t{1}<<id);
    }
    void note(std::string_view reason) {
        if (out.scope.find(reason)==out.scope.npos) {out.scope+="; "; out.scope+=reason;}
    }
    void unknown(std::string_view reason) {scan.uncertain=true; note(reason);}
    void emit(std::uint32_t ip,std::string text) {append_input(out,{ip,std::move(text)},limit);}
    void integer(unsigned pos,ZydisRegister reg,std::string_view label,unsigned physical_lanes=0) {
        OriginScan child;
        std::optional<OriginScan::VectorCopy> copy;
        if (physical_lanes && reaches_entry && scan.expand_returns && !scan.callee_entry &&
            !entry_copy_attempted && out.lines.size()+1<limit) {
            child.vector_copy=&copy;
            entry_copy_attempted=true;
        }
        const auto first=out.lines.size();
        if (trace_input(out,image,entry,path[pos],path.first(pos),reaches_entry,limit,label,reg,child,&scan)) {
            unknown("operand source unresolved");
            if (!reaches_entry) scan.needs_stack_path=true;
        } else if (copy && copy->lanes==physical_lanes && copy->position<pos && !out.limited && out.lines.size()==first+1 &&
                   out.lines.back().rva==path[copy->position] && vector_entry_before(*copy)) {
            if (copy->lanes==1)
                emit(entry,"value: entry xmm"+std::to_string(copy->id)+"[0..31]");
            else emit(entry,"value: entry "+xmm_part({copy->id,3}));
        }
    }
    static bool scalar_rsp_access(const Instruction &op,const ZydisDecodedOperand &mem,unsigned bits) {
        return (bits==64 ? op.ins.mnemonic==ZYDIS_MNEMONIC_MOVSD :
                bits==32 && op.ins.mnemonic==ZYDIS_MNEMONIC_MOVSS) &&
            op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && op.ins.operand_count_visible==2 &&
            op.ins.address_width==64 && mem.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            mem.mem.type==ZYDIS_MEMOP_TYPE_MEM && mem.size==bits && mem.mem.segment==ZYDIS_REGISTER_SS &&
            mem.mem.base==ZYDIS_REGISTER_RSP && mem.mem.index==ZYDIS_REGISTER_NONE;
    }

    // This is an alternate proof only for this one explicit scalar read.
    // The original frame result and writes remain untouched, including
    // those for any earlier or unrelated call in this same function.
    std::optional<Spill> readonly_spill(unsigned pos,std::int64_t start,unsigned bits,const Instruction &load) {
        if (spill_leaf_attempted || scan.scalar_spill_block==UINT32_MAX ||
            path[pos]<scan.scalar_spill_block || !scalar_rsp_access(load,load.op[1],bits) ||
            load.op[1].actions!=ZYDIS_OPERAND_ACTION_READ ||
            load.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(load.op[0].reg.value)<0 ||
            out.lines.size()+2>=limit) return {};
        const auto &frame=stack->before[pos];
        const auto sp=frame.sp;
        const auto bytes=bits/8;
        if (sp==Frame::unknown || !frame.entry_coordinates || start<sp || start>INT64_MAX-bytes) return {};
        const auto end=start+bytes;
        unsigned barrier=UINT32_MAX;
        for (unsigned n=0;pos && n<12;++n) {
            const auto ip=path[--pos];
            const auto &before=stack->before[pos];
            if (ip<scan.scalar_spill_block || before.sp!=sp || !before.entry_coordinates) return {};
            const auto &w=stack->writes[pos];
            if (w.bytes<0) {
                if (barrier!=UINT32_MAX) return {};
                barrier=pos;
                continue;
            }
            if (!w.overlaps(start,end)) continue;
            if (barrier==UINT32_MAX || w.address!=start || w.bytes!=bytes || w.stride_shift || w.source!=1)
                return {};
            Instruction store,call;
            const Decoder detached;
            if (!detached.read(image,ip,store) || !scalar_rsp_access(store,store.op[0],bits) ||
                store.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                store.op[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(store.op[1].reg.value)<0 ||
                !detached.read(image,path[barrier],call)) return {};
            spill_leaf_attempted=true;
            // Detached proof: at most 64 additional decoder requests after
            // failed normal lookup, independent of the old cache contents.
            // Caller above-SP bytes do not intersect CALL's push at SP-8.
            if (readonly_spill_leaf(image,path[barrier],call))
                return Spill{pos,bits==64 ? 3u : 1u,store.op[1].reg.value};
            return {};
        }
        return {};
    }

    bool stack_source(unsigned pos,std::int64_t coordinate,unsigned slice,std::string &text,
                      const Instruction *load=nullptr) {
        const unsigned begin=std::countr_zero(slice);
        const unsigned length=(std::bit_width(slice)-begin)*4;
        const auto at=coordinate+begin*4;
        const auto def=stack->find(pos,at,length*8,reaches_entry && stack->before[pos].entry_coordinates);
        if (def.index<0 && !def.argument && !def.reached_start && load && (slice==1 || slice==3)) {
            if (auto spill=readonly_spill(pos,at,length*8,*load)) {
                spills.push_back(*spill);
                return true;
            }
        }
        if (def.index>=0) {
            Instruction store;
            const auto &w=stack->writes[def.index];
            if (!decoder.read(image,path[def.index],store)) return false;
            const auto &src=store.op[w.source];
            const auto delta=static_cast<unsigned>(at-w.address);
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                emit(path[def.index],"stack store: "+decoder.format(store,image.pe.image_base+path[def.index]));
                return true;
            }
            if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || delta%4 || delta+length>16) return false;
            const auto reg=xmm_id(src.reg.value)>=0 ? src.reg.value : register_part(src.reg.value,length*8,delta);
            if (reg==ZYDIS_REGISTER_NONE) return false;
            spills.push_back({static_cast<unsigned>(def.index),(slice>>begin)<<(delta/4),reg});
            return true;
        }
        if (def.argument) {text+=StackHistory::argument_text(image,entry,def.argument,at,true); return true;}
        if (scan.xmm_stack_inputs && def.reached_start && stack->before[pos].entry_coordinates &&
            StackHistory::incoming_slot(at,length*8)) {
            scan.xmm_stack_inputs->push_back({at,length*8});
            return true;
        }
        if (!reaches_entry && def.reached_start) scan.needs_stack_path=true;
        return false;
    }
    void memory(unsigned pos,const Instruction &op,const ZydisDecodedOperand &v,unsigned lanes,std::string &text) {
        // Integer-to-float conversions consume their entire integer operand.
        switch (op.ins.mnemonic) {
        case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_CVTSI2SD:
        case ZYDIS_MNEMONIC_VCVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SD:
        case ZYDIS_MNEMONIC_VCVTUSI2SS: case ZYDIS_MNEMONIC_VCVTUSI2SD: lanes=v.size==64 ? 3 : 1; break;
        default: break;
        }
        if (op.ins.avx.broadcast.mode!=ZYDIS_BROADCAST_MODE_INVALID && (v.size==32 || v.size==64)) lanes=v.size==64 ? 3 : 1;
        lanes&=v.size>=128 ? 15u : (1u<<(v.size/32))-1;
        if (!lanes) {unknown("memory lanes unresolved"); return;}
        const unsigned first=std::countr_zero(lanes), last=std::bit_width(lanes);
        const auto bytes=(last-first)*4;
        if (const auto rva=xref::static_address(image,path[pos],op.ins,v)) {
            const auto at=std::uint64_t(*rva)+first*4;
            text+=" ; image+0x"+hex_rva(*rva);
            const bool single=v.element_type==ZYDIS_ELEMENT_TYPE_FLOAT32 || op.ins.mnemonic==ZYDIS_MNEMONIC_MOVSS ||
                              op.ins.mnemonic==ZYDIS_MNEMONIC_VMOVSS;
            const bool dbl=v.element_type==ZYDIS_ELEMENT_TYPE_FLOAT64 || op.ins.mnemonic==ZYDIS_MNEMONIC_MOVSD ||
                           op.ins.mnemonic==ZYDIS_MNEMONIC_VMOVSD;
            if (at<=UINT32_MAX && ((single && bytes==4) || (dbl && bytes==8 && !(first%2))))
                if (auto value=image.float_literal(static_cast<std::uint32_t>(at),bytes*8)) text+=" = "+*value;
            return;
        }
        const bool candidate=stack_address_operand(op,v);
        if (candidate && !stack) stack.emplace(decoder,image,path,true,true);
        const auto coordinate=candidate ? stack->before[pos].memory : Frame::unknown;
        if (coordinate!=Frame::unknown || frame_slot(v,op.ins.address_width)) {
            const auto &frame=stack->before[pos];
            if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
            if (coordinate!=Frame::unknown) {
                if (stack_source(pos,coordinate,lanes,text,&op)) return;
                if (lanes&(lanes-1)) {
                    bool complete=true;
                    for (unsigned i=first;i<last;++i)
                        if ((lanes&(1u<<i)) && !stack_source(pos,coordinate,1u<<i,text)) complete=false;
                    if (complete) return;
                }
                if (reaches_entry && frame.entry_coordinates)
                    if (auto arg=stack->argument_slot(coordinate+first*4,bytes*8))
                        text+=StackHistory::argument_text(image,entry,arg,coordinate+first*4,false);
            } else if (!reaches_entry) scan.needs_stack_path=true;
            unknown("stack value unresolved");
        } else if (v.mem.segment!=ZYDIS_REGISTER_FS && v.mem.segment!=ZYDIS_REGISTER_GS) {
            for (auto reg:{v.mem.base,v.mem.index})
                if (reg>=ZYDIS_REGISTER_RAX && reg<=ZYDIS_REGISTER_R15)
                    integer(pos,reg,reg==v.mem.base ? "base: " : "index: ");
        }
    }
    void call(unsigned pos,const Instruction &op) {
        if (call_to_next(op.ins)) return;
        std::string text;
        std::vector<NativeLine> leaf_rows;
        std::vector<XmmPart> inputs;
        std::vector<OriginScan::OperandInput> integer_inputs;
        std::vector<OriginScan::StackInput> vector_slots;
        for (auto pending=active;pending;pending&=pending-1) {
            const unsigned id=std::countr_zero(pending);
            const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+id);
            const auto lanes=live[id];
            unsigned defined=0,unproved=0;
            CallSite site(path.first(pos),path[pos],reaches_entry,scan.callee_entry);
            auto lookup=[&](unsigned mask) {
                const auto effect=call_effect(decoder,image,path[pos],op.ins,reg,mask,&site);
                note_call_effect(image,out,&scan,site,effect);
                return effect;
            };
            auto classify=[&](unsigned mask,CallEffect effect) {
                if (effect==CallEffect::DefinedReturn) defined|=mask;
                if (effect==CallEffect::Unproved) unproved|=mask;
            };
            const auto effect=lookup(lanes);
            if (effect==CallEffect::Unproved && (lanes&(lanes-1)) && op.ins.raw.imm[0].is_relative) {
                for (unsigned mask=lanes;mask;mask&=mask-1) {
                    const auto lane=mask&(~mask+1);
                    classify(lane,lookup(lane));
                }
            } else classify(lanes,effect);
            if (!(defined|unproved)) continue;
            consume(id,defined|unproved);
            if (text.empty()) text=decoder.format(op,image.pe.image_base+path[pos]);
            text+=" ; "+xmm_part({id,defined|unproved})+" after call";
            if (id==0 && defined && !(defined&~3u)) text+=image.sysv_abi() ? " (SysV FP return register)" : " (Win64 FP return register)";
            if (id==0 && lanes==1 && active==0 && effect==CallEffect::Unproved &&
                scan.scalar_return_block!=UINT32_MAX && path[pos]>=scan.scalar_return_block &&
                pos+5>=path.size() && !scan.callee_entry && spills.empty()) {
                auto sources=scalar_return_sources(decoder,image,path[pos],op.ins);
                if (!sources.empty()) {
                    for (auto &row:sources) leaf_rows.push_back(std::move(row));
                    note("conditional f32 return sources");
                    unproved=0;
                }
            }
            if (unproved) unknown("callee result unresolved");
            if (id==0 && effect==CallEffect::DefinedReturn && site.ret && !scan.first_write_only) {
                OriginScan source(&scan);
                source.xmm_lanes=defined;
                source.callee_entry=true;
                source.operand_inputs=&integer_inputs;
                source.xmm_stack_inputs=&vector_slots;
                auto value=local_query(image,NativeMode::Origin,site.path.front(),site.path[site.ret],"xmm0",limit,
                                       std::span(site.path).first(site.ret),false,&source);
                if (value.error.empty() && !value.lines.empty()) {
                    value.lines.front().text.insert(0,"callee: ");
                    append_tail_sites(leaf_rows,decoder,image,site);
                    for (auto &row:value.lines) leaf_rows.push_back(std::move(row));
                    inputs=std::move(source.xmm_pending);
                    record_assumptions(image,out,&scan,source.assumptions);
                    if (source.uncertain || source.needs_stack_path || source.needs_operand_paths) partial_input(out,&scan,false);
                    if (source.partial_comparison) partial_input(out,&scan);
                    out.limited|=value.limited;
                }
            }
        }
        if (!text.empty()) emit(path[pos],std::move(text));
        for (auto &row:leaf_rows) append_input(out,std::move(row),limit);
        for (auto slot:vector_slots) {
            if (!stack) stack.emplace(decoder,image,path,true,true);
            const auto &frame=stack->before[pos];
            if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
            std::string detail;
            const auto lanes=(1u<<(slot.bits/32))-1;
            if (frame.sp==Frame::unknown || !stack_source(pos,frame.sp-8+slot.offset,lanes,detail))
                unknown("caller stack value unresolved");
            else if (!detail.empty()) emit(path[pos],"stack input"+detail);
        }
        for (auto &input:integer_inputs) {
            if (input.reg!=ZYDIS_REGISTER_NONE) {
                register_input(out,image,entry,path[pos],path.first(pos),reaches_entry,limit,std::move(input),&scan);
            } else {
                if (!stack) stack.emplace(decoder,image,path,true,true);
                const auto &frame=stack->before[pos];
                const auto start=frame.sp==Frame::unknown ? 0 : frame.sp-8+input.slot.offset;
                const auto def=frame.sp==Frame::unknown ? StackHistory::Definition{} :
                    stack->find(pos,start,input.slot.bits,reaches_entry && frame.entry_coordinates);
                if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
                stack_operand_input(out,decoder,image,entry,path,pos,reaches_entry,limit,*stack,std::move(input),start,def,&scan);
            }
        }
        // These lanes are live before the call, even if the leaf also writes them.
        for (auto part:inputs) need(part.id,part.lanes);
    }
    void writer(unsigned pos,const Instruction &op,unsigned operand,unsigned id) {
        const unsigned wanted=live[id];
        auto write=operand==0 ? xmm_write(op.ins,op.op,wanted) : XmmWrite{};
        // One legacy packed integer add reads both old qwords. Do not
        // feed half-dword demands, memory or newer encodings to this rule.
        const auto exact_xmm=[](const ZydisDecodedOperand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==128 &&
                   v.reg.value>=ZYDIS_REGISTER_XMM0 && v.reg.value<=ZYDIS_REGISTER_XMM15;
        };
        const bool pair=!write.known && operand==0 && scan.packed_qword_sources &&
            (wanted==3 || wanted==12 || wanted==15) &&
            op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            op.ins.mnemonic==ZYDIS_MNEMONIC_PADDQ && op.ins.operand_count_visible==2 &&
            exact_xmm(op.op[0]) && exact_xmm(op.op[1]) &&
            op.op[0].actions==ZYDIS_OPERAND_ACTION_READWRITE &&
            op.op[1].actions==ZYDIS_OPERAND_ACTION_READ;
        if (pair) {
            write.known=true;
            write.affected=wanted;
            write.inputs[0]=write.inputs[1]=wanted;
        }
        if (!write.known && operand==0) {
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_SHUFPS) {
                if (scan.allow_shuffle_sources) {
                    write=xmm_origin_lane_select(op.ins,op.op,wanted);
                    scan.used_shuffle_sources|=write.known;
                }
            } else if (scan.expand_returns) {
                write=xmm_origin_lane_select(op.ins,op.op,wanted);
            }
        }
        // Legacy 128-bit PALIGNR puts the explicit source in the low half
        // and the old destination above it. Only complete dwords fit;
        // a fractional dword could need separately tracked byte writers.
        // Counts at or beyond the full 32-byte input need no writers.
        if (!write.known && operand==0 && scan.allow_shuffle_sources &&
            op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            op.ins.mnemonic==ZYDIS_MNEMONIC_PALIGNR && op.ins.operand_count_visible==3 &&
            exact_xmm(op.op[0]) && exact_xmm(op.op[1]) &&
            op.op[0].actions==ZYDIS_OPERAND_ACTION_READWRITE &&
            op.op[1].actions==ZYDIS_OPERAND_ACTION_READ &&
            op.op[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.op[2].size==8) {
            const unsigned count=static_cast<unsigned>(op.op[2].imm.value.u&255);
            if (count>=32 || !(count&3)) {
                const unsigned offset=count/4;
                write.known=true;
                write.affected=wanted;
                for (unsigned lane=0;lane<4;++lane) if (wanted&(1u<<lane)) {
                    const auto source=offset+lane;
                    if (source<4) write.inputs[1]|=1u<<source;
                    else if (source<8) write.inputs[0]|=1u<<(source-4);
                    else write.zero|=1u<<lane;
                }
            }
        }
        if (!write.known) write.affected=wanted;
        if (!write.affected) return;
        consume(id,write.affected);
        auto text=decoder.format(op,image.pe.image_base+path[pos]);
        if (pair) text+=wanted==3 ? " ; old qword 0 inputs" :
                         wanted==12 ? " ; old qword 1 inputs" : " ; old qwords 0 and 1 inputs";
        if (write.affected!=15 && (wanted==15 || (write.affected!=1 && write.affected!=3)))
            text+=" ; "+xmm_part({id,write.affected});
        if (write.zero) text+=" ; "+xmm_part({id,write.zero})+" = 0";
        if (!write.known) {emit(path[pos],std::move(text));unknown("vector inputs unresolved");return;}
        if (write.masked) unknown("mask value unresolved");
        const auto row=out.lines.size();
        emit(path[pos],{});
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            auto lanes=write.inputs[i];
            if (!lanes) continue;
            const auto &src=op.op[i];
            if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) memory(pos,op,src,lanes,text);
            if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto src_id=xmm_id(src.reg.value);
            if (src_id>=0) need(static_cast<unsigned>(src_id),lanes);
            else if (src.reg.value>=ZYDIS_REGISTER_AL && src.reg.value<=ZYDIS_REGISTER_R15) {
                const bool qword=wanted==3 && lanes==3 && src.size==64 && i==1 &&
                    op.ins.mnemonic==ZYDIS_MNEMONIC_MOVQ && op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY;
                integer(pos,src.reg.value,"value: ",qword ? 3 : 0);
            } else unknown("register source unresolved");
        }
        if (row<out.lines.size()) out.lines[row].text=std::move(text);
    }
public:
    XmmTrace(const Decoder &decoder,const Image &image,std::uint32_t entry,std::span<const std::uint32_t> path,
             bool reaches_entry,unsigned limit,OriginScan &scan)
        :decoder(decoder),image(image),entry(entry),path(path),reaches_entry(reaches_entry),limit(limit),scan(scan) {}
    NativeAnswer run(XmmPart part,std::string scope) {
        out.scope=xmm_part(part)+"; "+scope;
        need(part.id,part.lanes);
        for (unsigned pos=static_cast<unsigned>(path.size());pos && (active || !spills.empty());) {
            --pos;
            Instruction op;
            if (!decoder.read(image,path[pos],op) || opaque(op.ins)) {unknown("earlier vector sources unresolved");active=0;break;}
            const auto m=op.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_XRSTOR || m==ZYDIS_MNEMONIC_XRSTOR64 || m==ZYDIS_MNEMONIC_XRSTORS ||
                m==ZYDIS_MNEMONIC_XRSTORS64 || m==ZYDIS_MNEMONIC_FXRSTOR || m==ZYDIS_MNEMONIC_FXRSTOR64) {
                emit(path[pos],decoder.format(op,image.pe.image_base+path[pos]));unknown("restored vector state unresolved");active=0;break;
            }
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) call(pos,op);
            else if (m==ZYDIS_MNEMONIC_VZEROALL) {
                if (active&0xffffu) emit(path[pos],"vzeroall");
                for (unsigned i=0;i<16;++i) consume(i,15);
            } else if (m!=ZYDIS_MNEMONIC_VZEROUPPER) {
                const auto before=active;
                for (unsigned i=0;i<op.ins.operand_count;++i) {
                    const auto &v=op.op[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    const auto id=xmm_id(v.reg.value);
                    if (id>=0 && (before&(std::uint32_t{1}<<id)) && live[id]) writer(pos,op,i,id);
                }
            }
            bool noted=false;
            for (auto it=spills.begin();it!=spills.end();) {
                if (it->pos!=pos) {++it;continue;}
                if (!noted) {emit(path[pos],"stack store: "+decoder.format(op,image.pe.image_base+path[pos]));noted=true;}
                const auto id=xmm_id(it->source);
                if (id>=0) need(id,it->lanes);
                else {
                    const bool low_dword=it->lanes==1 &&
                        ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,it->source)==32;
                    integer(pos,it->source,"value: ",low_dword ? 1 : 0);
                }
                it=spills.erase(it);
            }
        }
        std::string incoming;
        for (;active;active&=active-1) {
            const unsigned id=std::countr_zero(active);
            if (!reaches_entry) {scan.xmm_pending.push_back({id,live[id]});continue;}
            if (!incoming.empty()) incoming+=", ";
            incoming+=xmm_part({id,live[id]});
            if (image.sysv_abi()) {
                if (id<8 && sysv_function(image,entry)) incoming+=" (SysV vector arg"+std::to_string(id+1)+")";
            } else if (id<4 && (live[id]&1) && !image.go_code(entry) && !image.vectorcall_entry(entry)) {
                incoming+=live[id]&~3u ? " (low scalar: Win64 arg" : " (Win64 arg";
                incoming+=std::to_string(id+1)+")";
            }
        }
        if (!incoming.empty()) emit(entry,"entry "+incoming);
        if (!scan.xmm_pending.empty()) note("earlier vector sources unresolved");
        return std::move(out);
    }
};
} // namespace

namespace {
constexpr ZyanU32 x87_compare_flags=ZYDIS_CPUFLAG_CF|ZYDIS_CPUFLAG_PF|ZYDIS_CPUFLAG_ZF;
bool x87_integer_compare(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_FCOMI || m==ZYDIS_MNEMONIC_FCOMIP ||
           m==ZYDIS_MNEMONIC_FUCOMI || m==ZYDIS_MNEMONIC_FUCOMIP;
}

// Describe the outcome at the original instruction. A popping form or
// an intervening FSTP can change the current meaning of the ST names.
const char *x87_branch_outcome(ZydisMnemonic branch) {
    switch (branch) {
    case ZYDIS_MNEMONIC_JP: return "unordered";
    case ZYDIS_MNEMONIC_JNP: return "ordered";
    case ZYDIS_MNEMONIC_JZ: return "equal or unordered";
    case ZYDIS_MNEMONIC_JNZ: return "less or greater";
    case ZYDIS_MNEMONIC_JB: return "less or unordered";
    case ZYDIS_MNEMONIC_JNB: return "greater or equal";
    case ZYDIS_MNEMONIC_JBE: return "less, equal or unordered";
    case ZYDIS_MNEMONIC_JNBE: return "greater";
    default: return nullptr;
    }
}
} // namespace

ZyanU32 BranchFlags::scan(const Image &image,std::uint32_t ip,ZyanU32 pending,ZeroResult *zero) {
    static const Decoder decoder;
    Instruction op;
    if (!decoder.read(image,ip,op) || opaque(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
        op.ins.meta.category==ZYDIS_CATEGORY_RET || op.ins.meta.category==ZYDIS_CATEGORY_SYSRET) {
        unresolved=true;
        return 0;
    }
    const auto &ins=op.ins;
    const auto *cpu=ins.cpu_flags;
    const auto changed=cpu ? pending & (cpu->modified|cpu->set_0|cpu->set_1|cpu->undefined) : 0u;
    if (zero && zero->stable) {
        zero->stable=std::uint64_t(ip)+ins.length==zero->next &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NONE;
        zero->next=ip;
        if (changed) {
            // OR writes its result, not just flags. ZF proves zero for the
            // whole destination only after a full GPR or zero-extending
            // dword write, with no later alias write on this path.
            const auto &dst=op.op[0], &src=op.op[1];
            if (zero->stable && changed==ZYDIS_CPUFLAG_ZF &&
                (cpu->modified&ZYDIS_CPUFLAG_ZF) && !(cpu->undefined&ZYDIS_CPUFLAG_ZF) &&
                ins.mnemonic==ZYDIS_MNEMONIC_OR &&
                ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                parent(dst.reg.value)==zero->root && dst.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                (dst.size==32 || dst.size==64) && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                src.size==dst.size && src.actions==ZYDIS_OPERAND_ACTION_READ)
                zero->proven=true;
        } else {
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &operand=op.op[i];
                if (writes(operand,zero->root) || operand.type==ZYDIS_OPERAND_TYPE_MEMORY)
                    zero->stable=false;
            }
        }
    }
    if (!changed) return pending;
    const auto &flags=*cpu;
    // Instructions with conditional or undefined flag writes do not establish
    // a producer. Other flags may still be traced through the instruction.
    const bool fp=scalar_compare_width(ins.mnemonic)!=0;
    bool defined=fp || binary_update(ins.mnemonic) || result_sets_zero_sign(ins,op.op);
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_MUL:
    case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SBB: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
    case ZYDIS_MNEMONIC_STC: case ZYDIS_MNEMONIC_CLC: case ZYDIS_MNEMONIC_CMC: case ZYDIS_MNEMONIC_SAHF:
    case ZYDIS_MNEMONIC_BT: case ZYDIS_MNEMONIC_BTC: case ZYDIS_MNEMONIC_BTR: case ZYDIS_MNEMONIC_BTS:
    case ZYDIS_MNEMONIC_CMPXCHG: case ZYDIS_MNEMONIC_CMPXCHG8B: case ZYDIS_MNEMONIC_CMPXCHG16B:
        defined=true; break;
    default: break;
    }
    auto established=defined ? changed & ~flags.undefined : 0u;
    const auto m = ins.mnemonic;
    bool conditional_x87=false;
    if (explicit_x87 && x87_integer_compare(m) && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        ins.operand_count_visible==2 && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.op[0].reg.value==ZYDIS_REGISTER_ST0 && op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.op[1].reg.value>=ZYDIS_REGISTER_ST0 && op.op[1].reg.value<=ZYDIS_REGISTER_ST7) {
        // An unmasked x87 exception can suppress these writes and may
        // be deferred past an integer Jcc. Record a possible writer but
        // keep the old unresolved alternative; do not assert flag update.
        established=changed & flags.modified & ~flags.undefined & x87_compare_flags;
        conditional_x87=established!=0;
        unresolved=true;
    }
    // Bit scans define only the zero test. Do not infer the destination
    // on that edge or any of the undefined arithmetic flags.
    if (m==ZYDIS_MNEMONIC_BSF || m==ZYDIS_MNEMONIC_BSR)
        established=changed & flags.modified & ~flags.undefined & ZYDIS_CPUFLAG_ZF;
    if (shift_or_rotate(m) || carry_rotate(m) || funnel_shift(m)) {
        const auto count = shift_count(op);
        const auto width = op.op[0].size;
        established = 0;
        if (count.immediate) {
            // A full ROL/ROR on a byte or word leaves the value in place but
            // still sets CF. A full rotation through carry preserves CF too.
            if (!count.masked || (carry_rotate(m) && !count.effective)) return pending;
            const bool rotate = m == ZYDIS_MNEMONIC_ROL || m == ZYDIS_MNEMONIC_ROR || carry_rotate(m);
            if (!funnel_shift(m) || count.masked <= width) {
                if (!rotate) established = ZYDIS_CPUFLAG_PF | ZYDIS_CPUFLAG_ZF | ZYDIS_CPUFLAG_SF;
                if (rotate || funnel_shift(m) || m == ZYDIS_MNEMONIC_SAR || count.masked < width)
                    established |= ZYDIS_CPUFLAG_CF;
                if (count.masked == 1) established |= ZYDIS_CPUFLAG_OF;
                established &= changed;
            }
        }
    }
    if (established!=changed) unresolved=true;
    if (established) {
        auto it=std::find_if(writers.begin(),writers.end(),[&](const auto &w){return w.line.rva==ip;});
        if (it==writers.end()) {
            writers.push_back({{ip,decoder.format(op,image.pe.image_base+ip)},established,ins.mnemonic,conditional_x87});
            conditional_x87_writers+=conditional_x87;
        } else it->mask|=established;
    }
    return pending & ~changed;
}

NativeLine BranchFlags::describe(const Image &image,const Writer &writer) const {
    auto line=writer.line;
    if (writer.mask==ZYDIS_CPUFLAG_ZF &&
        (writer.mnemonic==ZYDIS_MNEMONIC_BSF || writer.mnemonic==ZYDIS_MNEMONIC_BSR))
        line.text+=" ; ZF set iff the source operand is zero";
    if (writer.mask!=required) {
        std::string names;
        for (const auto &[bit,name]:{std::pair{ZYDIS_CPUFLAG_CF,"CF"}, {ZYDIS_CPUFLAG_PF,"PF"},
                                    {ZYDIS_CPUFLAG_ZF,"ZF"}, {ZYDIS_CPUFLAG_SF,"SF"}, {ZYDIS_CPUFLAG_OF,"OF"}}) {
            if (!(writer.mask&bit)) continue;
            if (!names.empty()) names+="/";
            names+=name;
        }
        if (!names.empty()) line.text=names+": "+line.text;
    }
    if (writer.conditional) {
        // The condition is tied to this producer, not to the current ST
        // names. Keep it conditional even on a sole predecessor path.
        const auto *outcome=explicit_x87 && writers.size()==1 && writer.mask==required ?
                            x87_branch_outcome(consumer) : nullptr;
        if (outcome) line.text+=std::string(" ; if flags updated: taken on x87 compare outcome: ")+outcome;
        else line.text+=" ; conditional x87 flag writer";
        return line;
    }
    if (writer.mask==required && writers.size()==1 && !unresolved) {
        if (scalar_compare_width(writer.mnemonic)) {
            const auto cond=float_branch_condition(image,line.rva,consumer);
            if (!cond.empty()) line.text+=" ; taken when "+cond;
        } else if (writer.mnemonic==ZYDIS_MNEMONIC_MUL || writer.mnemonic==ZYDIS_MNEMONIC_IMUL) {
            const bool overflow=consumer==ZYDIS_MNEMONIC_JO || consumer==ZYDIS_MNEMONIC_JB;
            if (overflow || consumer==ZYDIS_MNEMONIC_JNO || consumer==ZYDIS_MNEMONIC_JNB)
                line.text += std::string(" ; taken if ") + (writer.mnemonic==ZYDIS_MNEMONIC_MUL ? "unsigned" : "signed") +
                             (overflow ? " product overflows" : " product fits");
        }
    }
    return line;
}

std::optional<std::uint32_t> direct_pointer_getter(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                                                   ZydisDecodedInstruction &definition,ZydisDecodedOperand &value) {
    if (call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64) return {};
    const auto body=direct_body(image,ip,call);
    if (!body) return {};
    static const Decoder decoder;
    std::optional<std::uint32_t> producer;
    unsigned offset=0;
    for (unsigned i=0;i<6 && offset<body->size;++i) {
        const auto at=body->start+offset;
        Instruction op;
        if (!decoder.read(image,at,op) || (offset+=op.ins.length)>body->size || opaque(op.ins)) return {};
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
        if (m==ZYDIS_MNEMONIC_RET && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            !op.ins.operand_count_visible && op.ins.operand_width==64) return producer;
        if (producer || (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA) ||
            op.ins.operand_count_visible!=2 || op.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.op[0].reg.value!=ZYDIS_REGISTER_RAX) return {};
        producer=at;
        definition=op.ins;
        value=op.op[1];
    }
    return {};
}

// A saved pointer above Win64 shadow space could still overlap a later
// argument. Check every write of a straight-line leaf, including accesses
// through its frame pointer, and prove that it restores both stack bases.
bool LeafWrites::prove(const Decoder &decoder,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    if (call.mnemonic!=ZYDIS_MNEMONIC_CALL || !call.raw.imm[0].is_relative || image.go_code(ip) ||
        call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64 || opaque(call)) return false;
    const auto body=direct_body(image,ip,call);
    if (!body || image.go_code(body->start)) return false;
    const bool sysv=image.sysv_abi();
    StackHistory::State state;
    auto &sp=state.frame.sp;
    auto saved_bp=Frame::unknown;
    for (unsigned off=0,steps=0;off<body->size && steps<64;++steps) {
        const auto at=body->start+off;
        Instruction op;
        const auto &ins=op.ins;
        if (!decoder.read(image,at,op) || (off+=ins.length)>body->size || opaque(ins)) return false;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_RET)
            return !sp && saved_bp==Frame::unknown && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                   !ins.operand_count_visible && ins.operand_width==64;
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || ins.meta.category==ZYDIS_CATEGORY_CALL ||
            ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(ins,image.pe.subsystem)) return false;
        const bool bp=ins.operand_count_visible && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                      op.op[0].reg.value==ZYDIS_REGISTER_RBP;
        const bool restoring=bp && m==ZYDIS_MNEMONIC_POP;
        if (restoring && (sp!=saved_bp || ins.operand_width!=64)) return false;
        if (saved_bp==Frame::unknown) {
            for (unsigned i=0;i<ins.operand_count;++i) if (writes(op.op[i],ZYDIS_REGISTER_RBP)) return false;
        }
        const auto before=sp;
        const auto w=StackHistory::apply(decoder,image,at,op,state,false,false,nullptr,false);
        if (sp==Frame::unknown || sp>0 || w.bytes<0) return false;
        if (w.bytes) {
            const auto end=w.address+w.bytes;
            const bool own=w.address>=std::min(before,sp)-(sysv ? 128 : 0) && end<=0;
            if (!own && (sysv || w.address<8 || end>40)) return false;
            if (saved_bp!=Frame::unknown && w.overlaps(saved_bp,saved_bp+8)) return false;
            low=std::min(low,w.address);
            high=std::max(high,end);
        }
        if (restoring) saved_bp=Frame::unknown;
        if (bp && m==ZYDIS_MNEMONIC_PUSH) {
            if (saved_bp!=Frame::unknown || ins.operand_width!=64) return false;
            saved_bp=sp;
        }
        if (saved_bp!=Frame::unknown && sp>saved_bp) return false;
    }
    return false;
}

bool win64_private_inputs_safe(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    static const Decoder decoder;
    return !image.sysv_abi() && LeafWrites{}.prove(decoder,image,ip,call);
}

// First normalize addresses in entry-RSP coordinates. A back edge can
// destroy a previously known stack alias, so retain writes only after all
// block inputs have converged. The work list and the reverse walk use the
// same compact numbering of the (at most 64) predecessor blocks.
std::optional<StackOrigin> stack_origin(const Image &image,std::uint32_t entry,std::span<const StackBlock> blocks,
                                        unsigned load,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache,
                                        bool callee_literal) {
    const Decoder decoder(&cache);
    struct Node {
        StackHistory::State input;
        std::uint64_t children=0;
        std::size_t start=0;
    };
    auto bit=[](unsigned n) {return UINT64_C(1)<<n;};
    std::vector<Node> nodes(blocks.size());
    std::size_t count=0;
    std::uint64_t pending=0;
    for (unsigned i=0;i<blocks.size();++i) {
        const auto &block=blocks[i];
        nodes[i].start=count;
        count+=block.code.size();
        if (block.code.front().ip==entry) pending=bit(i);
        for (auto p=block.parents;p;p&=p-1) nodes[std::countr_zero(p)].children|=bit(i);
    }
    if (!pending || count>remaining) return {};
    auto seen=pending;
    std::vector<StackHistory::Write> writes(count);
    const auto first=blocks[0].code;
    unsigned selected_call=UINT32_MAX;
    if (callee_literal && read.bits==64 && !read.byte && image.is_elf() && image.sysv_abi() && load<first.size()) {
        // Pick one candidate from already-decoded local metadata. The
        // ordinary backward write test still decides whether the gap
        // preserves this exact memory version.
        for (unsigned n=load;n && load-n<8;) {
            --n;
            const auto &op=first[n];
            if (std::uint64_t(op.ip)+op.length!=first[n+1].ip || op.interrupt) break;
            if (op.flow==Flow::Call) {
                if (op.length==5 && (read.literal_call==UINT32_MAX || op.ip==read.literal_call))
                    selected_call=n;
                break;
            }
            if (op.flow!=Flow::Next) break;
        }
    }
    std::int64_t literal_sp=Frame::unknown;
    LiteralWrite literal;
    auto slot=Frame::unknown;
    StackOrigin result;
    while (pending) {
        const auto i=static_cast<unsigned>(std::bit_width(pending)-1);
        pending^=bit(i);
        auto state=nodes[i].input;
        const auto code=blocks[i].code;
        if (code.size()>remaining) return {};
        remaining-=static_cast<unsigned>(code.size());
        for (unsigned n=0;n<code.size();++n) {
            if (!i && n==load) result.assumes_call_frame=state.frame.assumes_call_frame;
            // The ordinary transfer and its write barrier stay unchanged.
            // Carry at most the one requested receipt through the same
            // converged caller frame, never across a different call.
            const bool selected=!i && n==selected_call;
            if (selected) {
                literal={};
                literal_sp=state.frame.sp;
            }
            writes[nodes[i].start+n]=StackHistory::advance(decoder,image,code[n].ip,state,true,false,
                                                            !i && n==load ? &slot : nullptr,false,
                                                            selected ? &literal : nullptr);
            if (!i && n>=selected_call && n<=load && state.frame.sp!=literal_sp) literal={};
            if (state.frame.sp==Frame::unknown || !state.frame.entry_coordinates) return {};
        }
        for (auto children=nodes[i].children;children;children&=children-1) {
            const auto child=std::countr_zero(children);
            auto &next=nodes[child].input;
            if (!(seen & bit(child))) {
                next=state;
                seen|=bit(child);
                pending|=bit(child);
                continue;
            }
            if (next.frame.sp!=state.frame.sp) return {};
            bool changed=false;
            if (next.frame.bp!=Frame::unknown && next.frame.bp!=state.frame.bp) {
                next.frame.bp=Frame::unknown;
                changed=true;
            }
            if (state.frame.assumes_call_frame && !next.frame.assumes_call_frame) {
                next.frame.assumes_call_frame=true;
                changed=true;
            }
            for (unsigned r=0;r<next.regs.values.size();++r) {
                auto &v=next.regs.values[r];
                if (v.kind!=StackValue::Unknown && v!=state.regs.values[r]) {v={}; changed=true;}
            }
            if (changed) pending|=bit(child);
        }
    }
    if (slot==Frame::unknown || std::size_t(std::popcount(seen))!=blocks.size()) return {};

    // Walk the prefix before the load once. Around a loop the full block
    // can precede it too. Every path must supply all queried bytes, and no
    // unknown alias or intervening partial write may reach the load.
    const auto start=slot+read.byte,end=start+read.bits/8;
    seen=0;
    auto visit=[&](unsigned id,std::size_t n) {
        const auto &block=blocks[id];
        while (n) {
            --n;
            const auto &w=writes[nodes[id].start+n];
            if (w.bytes<0) {
                if (!id && n==selected_call && literal.bytes==8 && literal.offset==start) {
                    result.literal=StackOrigin::CalleeLiteral{literal.value,block.code[n].ip,literal.writer};
                    return true;
                }
                return false;
            }
            if (!w.overlaps(start,end)) continue;
            if (w.source<0 || start<w.address || end>w.address+w.bytes) return false;
            const auto ip=block.code[n].ip;
            for (const auto &store:result.stores) if (store.line.rva==ip) return true;
            Instruction op;
            if (result.stores.size()>=4 || !decoder.read(image,ip,op)) return false;
            const auto &v=op.op[w.source];
            const bool imm=v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
            if (!imm && v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            const auto reg=imm ? ZYDIS_REGISTER_NONE : register_part(v.reg.value,read.bits,static_cast<unsigned>(start-w.address));
            result.stores.push_back({{ip,"stack store: "+decoder.format(op,image.pe.image_base+ip)},reg,imm});
            return true;
        }
        if (block.code.front().ip==entry) {
            const auto arg=StackHistory::argument_slot(start,read.bits,image.sysv_abi());
            if (!arg) return false;
            result.incoming=StackHistory::argument_text(image,entry,arg,start,true);
        } else if (!block.parents) return false;
        pending|=block.parents & ~seen;
        return true;
    };
    if (!visit(0,load)) return {};
    while (pending) {
        const auto i=std::countr_zero(pending);
        pending^=bit(i);
        seen|=bit(i);
        if (!visit(i,blocks[i].code.size())) return {};
    }
    if (!result.literal && result.incoming.empty()==result.stores.empty()) return {};
    std::sort(result.stores.begin(),result.stores.end(),[](const auto &a,const auto &b) {return a.line.rva<b.line.rva;});
    return result;
}

bool direct_call_preserves(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,ZydisRegister reg,
                           bool allow_abi) {
    static const Decoder decoder;
    const auto effect=call_effect(decoder,image,ip,call,reg,0,nullptr,nullptr,0,allow_abi);
    return effect==CallEffect::Preserved || (allow_abi && effect==CallEffect::Convention);
}

LoopEffect loop_register_effect(const Image &image,std::span<const std::uint32_t> path,std::string_view reg) {
    static const Decoder decoder;
    const auto wanted=gpr(reg), root=parent(wanted);
    const auto width=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
    if (root==ZYDIS_REGISTER_RSP || (width!=32 && width!=64)) return {};
    LoopEffect effect{true,{}};
    for (auto ip : path) {
        Instruction op;
        if (!decoder.read(image,ip,op) || opaque(op.ins)) return {};
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!call_to_next(op.ins) && call_effect(decoder,image,ip,op.ins,root)!=CallEffect::Preserved) return {};
            continue;
        }
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            if (!writes(op.op[i],root)) continue;
            if (i || effect.update || op.op[0].reg.value!=wanted ||
                op.op[0].actions & ZYDIS_OPERAND_ACTION_CONDWRITE) return {};
            const auto m=op.ins.mnemonic;
            std::int64_t stride;
            std::string expr(reg);
            if ((m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SHL) && op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto count=op.op[1].imm.value.u & (width==64 ? 63 : 31);
                expr+=(m==ZYDIS_MNEMONIC_SHR ? " >>= " : " <<= ")+std::to_string(count);
            } else {
                if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) stride=m==ZYDIS_MNEMONIC_INC ? 1 : -1;
                else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    stride=static_cast<std::int32_t>(op.op[1].imm.value.u);
                    if (m==ZYDIS_MNEMONIC_SUB) stride=-stride;
                } else if (m==ZYDIS_MNEMONIC_LEA && op.ins.address_width>=width &&
                           op.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY && parent(op.op[1].mem.base)==root &&
                           op.op[1].mem.index==ZYDIS_REGISTER_NONE) stride=op.op[1].mem.disp.value;
                else return {};
                expr+=(stride<0 ? " -= " : " += ")+std::to_string(stride<0 ? -stride : stride);
            }
            effect.update=NativeLine{ip,std::move(expr)};
        }
    }
    return effect;
}

// Whole-program optimization may leave an argument in a volatile register
// across a private helper. Every returning path must preserve it.
static bool preserved_on_returns(const Decoder &decoder,const Image &image,const ZydisDecodedInstruction &call,
                                 ZydisRegister root,const CallSite &site) {
    ReturnPaths route;
    unsigned paths=0;
    do {
        if (++paths>4) return false;
        CallSite arm(site.caller,site.ip,site.reaches_entry);
        arm.route=&route;
        if (call_effect(decoder,image,site.ip,call,root,0,&arm)!=CallEffect::Preserved || !route.count) return false;
    } while (route.next());
    return true;
}

// Replay the existing register and stack tracer with a different choice at
// each conditional branch. Never turn one known arm into a definite result
// when another path cannot be followed.
static std::optional<NativeAnswer> conditional_returns(const Image &image,std::uint32_t begin,std::uint32_t use,
        std::span<const std::uint32_t> through_call,bool reaches_entry,ZydisRegister reg,OriginScan &parent_scan,
        bool allow_partial,bool &partial) {
    ReturnPaths route;
    NativeAnswer result;
    OriginAssumptions assumptions;
    std::vector<NativeLine> values;
    struct BaseChain {std::size_t start,size;};
    std::vector<BaseChain> bases;
    unsigned paths=0;
    do {
        if (++paths>4) return {};
        OriginScan arm(&parent_scan);
        arm.return_path=&route;
        auto value=local_query(image,NativeMode::Origin,begin,use,ZydisRegisterGetString(reg),
                               64,through_call,reaches_entry,&arm);
        if (!route.defined || !route.count || value.lines.size()<2 || value.limited || !value.error.empty() ||
            arm.uncertain || arm.partial_comparison || !arm.pending.empty() || arm.needs_operand_paths || arm.needs_stack_path) {
            // A completed first arm and the opposite arm of the very same
            // decoded guard. Only positively identified old opaque stops
            // qualify; overlap, lack of flags, and exhaustion still fail.
            if (!allow_partial || paths!=2 || route.count!=1 || !route.taken(0) ||
                route.defined || route.stop!=ReturnPaths::Stop::OpaqueSibling ||
                !value.error.empty() || result.lines.size()!=2 || values.empty() ||
                result.lines[1].rva!=route.branches[0].rva ||
                result.lines[1].reader_entry!=route.branches[0].reader_entry ||
                result.lines[1].text!=route.branches[0].text)
                return {};
            partial=true;
            break;
        }
        assumptions.merge(arm.assumptions);
        if (result.lines.empty()) result.lines.push_back(std::move(value.lines.front()));
        std::string prefix="return if ";
        for (unsigned i=0;i<route.count;++i) {
            auto &branch=route.branches[i];
            if (i) prefix+=", ";
            prefix+="+0x"+hex_rva(branch.rva)+(route.taken(i) ? " taken" : " fall-through");
            const auto prior=std::find_if(result.lines.begin()+1,result.lines.end(),
                [&](const NativeLine &row){return row.rva==branch.rva;});
            if (prior==result.lines.end()) result.lines.push_back(std::move(branch));
            else if (prior->text!=branch.text) return {};
        }
        auto &first=value.lines[1].text;
        if (route.zero_extend_al) prefix+=" (EAX = zero_extend(AL))";
        first.replace(0,first.starts_with("callee: ") ? 8 : 0,prefix+": ");
        // Several fields can share the same caller-side pointer chain.
        // Keep every distinct instruction address and link each use to the
        // first load, even when the definition falls on another page.
        const auto chain=std::span(value.lines).subspan(2);
        if (!chain.empty() && std::all_of(chain.begin(),chain.end(),[&](const NativeLine &row) {
            return row.text.starts_with("base: ") &&
                   std::find(through_call.begin(),through_call.end(),row.rva)!=through_call.end();
        })) {
            const auto same=std::find_if(bases.begin(),bases.end(),[&](const BaseChain &saved) {
                return saved.size==chain.size() && std::equal(chain.begin(),chain.end(),values.begin()+saved.start,
                    [](const auto &a,const auto &b){return a.rva==b.rva && a.reader_entry==b.reader_entry && a.text==b.text;});
            });
            if (same==bases.end()) bases.push_back({values.size()+1,chain.size()});
            else {
                const auto link=" ; base from +0x"+hex_rva(chain.front().rva);
                auto &original=values[same->start-1].text;
                if (!original.ends_with(link)) original+=link;
                first+=link;
                value.lines.resize(2);
            }
        }
        for (auto it=value.lines.begin()+1;it!=value.lines.end();++it) values.push_back(std::move(*it));
    } while (route.next());
    for (auto &row:values) result.lines.push_back(std::move(row));
    parent_scan.assumptions.merge(assumptions);
    return result;
}

struct LocalFrameWitness {
    std::optional<NativeLine> store, source;
};

static NativeAnswer local_query_body(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path, bool reaches_entry,OriginScan *origin,
                         LocalFrameWitness &local_frame) {
    NativeAnswer out;
    const Decoder decoder(origin ? origin->context.cache : nullptr);
    Instruction current;
    if (!decoder.read(image, use, current)) {
        out.error = "invalid instruction at query address";
        return out;
    }
    if (mode == NativeMode::Branch && current.ins.meta.category != ZYDIS_CATEGORY_COND_BR) {
        out.error = "address is not a conditional branch";
        return out;
    }
    const auto vector=mode==NativeMode::Origin && reg.starts_with("xmm") ? xmm_query(reg) : std::nullopt;
    auto wanted = mode == NativeMode::Origin && !vector ? gpr(reg) : ZYDIS_REGISTER_NONE;
    if (mode == NativeMode::Origin && wanted == ZYDIS_REGISTER_NONE && !vector) {
        out.error = "expected a lowercase GPR or xmm0..xmm31[.f32|.f64|.u128]";
        return out;
    }
    // The flow graph supplies the predecessor path. Nested operand queries
    // can use the same instruction addresses without copying or re-decoding it.
    auto history=path.value_or(std::span<const std::uint32_t>{});
    if (history.size()>128) {history=history.last(128); reaches_entry=false;}
    const auto seen=static_cast<unsigned>(history.size());
    if (mode == NativeMode::Branch) {
        const auto pred = predicate(current.ins.mnemonic);
        auto text = decoder.format(current, image.pe.image_base + use);
        if (!pred.empty())
            text += "  (taken when " + std::string(pred) + ")";
        // E3 reads the current counter, not condition flags. The address
        // size selects the lane even when the last flag writer is nearby.
        else if (current.ins.mnemonic==ZYDIS_MNEMONIC_JRCXZ && current.ins.address_width==64)
            text += "  (taken when rcx == 0)";
        else if (current.ins.mnemonic==ZYDIS_MNEMONIC_JECXZ && current.ins.address_width==32)
            text += "  (taken when ecx == 0)";
        out.lines.push_back({use, std::move(text)});
        if (!pred.empty()) {
            if (auto flags=flag_producer(image,current.ins,history)) {
                if (limit>1) out.lines.push_back(std::move(*flags));
                else out.limited=true;
                out.scope="flag producer on a known predecessor path";
            }
        }
        return out;
    }
    out.scope = path ? "known predecessor path" : "local fall-through definitions only";
    if (vector) {
        OriginScan scratch;
        auto &scan=origin ? *origin : scratch;
        auto part=*vector;
        if (scan.xmm_lanes) part.lanes=scan.xmm_lanes;
        if (!part.lanes) part.lanes=xmm_use_lanes(current.ins,current.op,part.id);
        XmmTrace trace(decoder,image,begin,history,reaches_entry,limit,scan);
        return trace.run(part,std::move(out.scope));
    }
    std::optional<StackHistory> stack;
    const bool literal_origin=mode==NativeMode::Origin && origin && origin->expand_returns &&
        !origin->callee_entry && !origin->first_write_only && reaches_entry;
    const bool dynamic_origin=literal_origin && origin->allow_unambiguous_local_sources &&
        !origin->operand_inputs && !origin->stack_operands && image.is_elf() && image.sysv_abi();
    const bool dual_origin=dynamic_origin && wanted>=ZYDIS_REGISTER_EAX && wanted<=ZYDIS_REGISTER_R15D;
    auto frame_at=[&](unsigned pos) -> const Frame & {
        if (!stack) stack.emplace(decoder,image,history.first(pos+1),true,false,literal_origin,dynamic_origin,dual_origin);
        return stack->before[pos];
    };
    auto note_frame=[&] {
        record_assumptions(image,out,origin,{.call_frame=true});
    };
    auto slot_at=[&](unsigned pos,const Instruction &op,const ZydisDecodedOperand &src) {
        if (!stack_address_operand(op,src)) return Frame::unknown;
        const auto &frame=frame_at(pos);
        const auto slot=frame.memory;
        if (slot!=Frame::unknown && frame.assumes_call_frame) note_frame();
        return slot;
    };
    bool next_is_base=false;
    bool proved_rsp_copy=false;
    std::optional<std::uint32_t> preserved_rsp_call;
    auto evidence=[&](std::uint32_t address,std::string text) {
        if (next_is_base) { text.insert(0,"base: "); next_is_base=false; }
        out.lines.push_back({address,std::move(text)});
    };
    auto store_source=[&](int index,std::int64_t start,unsigned bits) {
        const auto &w=stack->writes[index];
        Instruction store;
        const auto ip=history[index];
        if (!decoder.read(image,ip,store)) return ZYDIS_REGISTER_NONE;
        if (out.lines.size()==limit) {out.limited=true; return ZYDIS_REGISTER_NONE;}
        evidence(ip,"stack store: "+decoder.format(store,image.pe.image_base+ip));
        const auto &value=store.op[w.source];
        if (value.type!=ZYDIS_OPERAND_TYPE_REGISTER) return ZYDIS_REGISTER_NONE;
        return register_part(value.reg.value,bits,static_cast<unsigned>(start-w.address));
    };
    // When the incoming RSP offset is unknown, a straight-line suffix
    // can still prove equality of one write and one load. Do not attach
    // this local coordinate to the frame model or to argument recovery.
    bool tried_local_rsp=false;
    auto stable_step=[&](std::uint32_t ip,std::uint32_t next,Instruction &op) {
        if (!decoder.read(image,ip,op) || ip>=next || next-ip!=op.ins.length || opaque(op.ins) ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
            op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_RET ||
            op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
            terminal_instruction(op.ins,image.pe.subsystem)) return false;
        return std::none_of(op.op,op.op+op.ins.operand_count,
                           [&](const auto &operand) {return writes(operand,ZYDIS_REGISTER_RSP);});
    };
    // Resolve a word already extracted by the GPR writer. This is a
    // register slice of the original read, not a new 16-bit memory access.
    auto word_source=[&](unsigned pos,int id,unsigned bit) -> std::optional<NativeLine> {
        auto next=history[pos];
        for (unsigned walked=0;pos && walked<8;++walked) {
            const auto ip=history[--pos];
            Instruction v;
            if (!stable_step(ip,next,v)) return {};
            next=ip;
            const auto m=v.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_VZEROALL ||
                m==ZYDIS_MNEMONIC_XRSTOR || m==ZYDIS_MNEMONIC_XRSTOR64 ||
                m==ZYDIS_MNEMONIC_XRSTORS || m==ZYDIS_MNEMONIC_XRSTORS64 ||
                m==ZYDIS_MNEMONIC_FXRSTOR || m==ZYDIS_MNEMONIC_FXRSTOR64) return {};
            for (unsigned i=0;i<v.ins.operand_count;++i) {
                const auto &dst=v.op[i];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(dst.reg.value)!=id ||
                    !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto bytes=m==ZYDIS_MNEMONIC_MOVQ ? 8u : m==ZYDIS_MNEMONIC_MOVD ? 4u : 0u;
                const auto &src=v.op[1];
                if (i || !bytes || bit+16>8*bytes ||
                    v.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || v.ins.operand_count_visible!=2 ||
                    v.ins.address_width!=64 || dst.reg.value!=ZYDIS_REGISTER_XMM0+id ||
                    dst.actions!=ZYDIS_OPERAND_ACTION_WRITE || src.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                    src.mem.type!=ZYDIS_MEMOP_TYPE_MEM || src.actions!=ZYDIS_OPERAND_ACTION_READ ||
                    (src.mem.segment!=ZYDIS_REGISTER_DS && src.mem.segment!=ZYDIS_REGISTER_SS) ||
                    src.size!=8*bytes) return {};
                const auto lane=1u<<(bit/32);
                const auto transfer=xmm_write(v.ins,v.op,lane);
                if (!transfer.known || transfer.masked || transfer.zero ||
                    transfer.affected!=lane || transfer.inputs[1]!=lane) return {};
                return NativeLine{ip,"source xmm"+std::to_string(id)+"["+std::to_string(bit)+".."+
                    std::to_string(bit+15)+"] from m"+std::to_string(8*bytes)+": "+
                    decoder.format(v,image.pe.image_base+ip)};
            }
        }
        return {};
    };
    auto local_frame_store=[&](unsigned pos,const ZydisDecodedOperand &src,Instruction &store)
                           -> std::optional<unsigned> {
        auto next=history[pos];
        for (unsigned walked=0;pos && walked<8;++walked) {
            const auto ip=history[--pos];
            if (!stable_step(ip,next,store)) return {};
            next=ip;
            bool memory_write=false;
            for (unsigned i=0;i<store.ins.operand_count;++i) {
                const auto &operand=store.op[i];
                if (src.mem.base==ZYDIS_REGISTER_RBP && writes(operand,ZYDIS_REGISTER_RBP)) return {};
                memory_write|=operand.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
            }
            if (!memory_write) continue;
            // Even a different base may alias. Stop at the first write
            // unless it is a complete, ordinary copy to this exact slot.
            const auto &dst=store.op[0];
            const auto &value=store.op[1];
            if (store.ins.mnemonic==ZYDIS_MNEMONIC_MOV && store.ins.operand_count==2 &&
                store.ins.operand_count_visible==2 && store.ins.address_width==64 &&
                dst.type==ZYDIS_OPERAND_TYPE_MEMORY && dst.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                dst.mem.type==ZYDIS_MEMOP_TYPE_MEM && dst.mem.segment==ZYDIS_REGISTER_SS &&
                dst.mem.base==src.mem.base && dst.mem.index==ZYDIS_REGISTER_NONE &&
                dst.mem.disp.value==src.mem.disp.value && dst.size==src.size &&
                value.type==ZYDIS_OPERAND_TYPE_REGISTER && value.size==src.size &&
                register_part(value.reg.value,value.size)!=ZYDIS_REGISTER_NONE) return pos;
            return {};
        }
        return {};
    };
    // Look for a single full-width reaching MOV of the store's source,
    // not a nested origin computation or the register's later value.
    bool tried_local_rbp=false;
    auto local_store_source=[&](unsigned pos,const ZydisDecodedOperand &slot,ZydisRegister reg)
                            -> std::optional<NativeLine> {
        auto next=history[pos];
        for (unsigned walked=0;pos && walked<8;++walked) {
            const auto ip=history[--pos];
            Instruction op;
            if (!stable_step(ip,next,op)) return {};
            next=ip;
            const auto root=parent(reg);
            bool changes=false;
            for (unsigned i=0;i<op.ins.operand_count;++i) {
                const auto &v=op.op[i];
                if (writes(v,ZYDIS_REGISTER_RBP)) return {};
                changes|=writes(v,root);
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                    !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                // Only an exact, disjoint write in the same local frame
                // is ignored here. An aliased base supplies no proof.
                if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || i || op.ins.address_width!=64 ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.mem.segment!=ZYDIS_REGISTER_SS ||
                    v.mem.base!=ZYDIS_REGISTER_RBP || v.mem.index!=ZYDIS_REGISTER_NONE ||
                    !v.size || v.size%8 ||
                    (v.mem.disp.value<slot.mem.disp.value+slot.size/8 &&
                     slot.mem.disp.value<v.mem.disp.value+v.size/8)) return {};
            }
            if (!changes) continue;
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count!=2 ||
                op.ins.operand_count_visible!=2 ||
                op.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.op[0].reg.value!=reg ||
                op.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE || op.op[0].size!=slot.size ||
                op.op[1].size!=slot.size) return {};
            return NativeLine{ip,"store source: "+decoder.format(op,image.pe.image_base+ip)};
        }
        return {};
    };
    auto caller_slot=[&](unsigned pos,OriginScan::StackInput input,std::int64_t &start) {
        const auto &frame=frame_at(pos);
        if (frame.sp==Frame::unknown) return StackHistory::Definition{};
        start=frame.sp-8+input.offset;
        if (frame.assumes_call_frame) note_frame();
        return stack->find(pos,start,input.bits,reaches_entry && frame.entry_coordinates);
    };
    auto forward_slot=[&](unsigned pos,const StackHistory::Definition &def,std::int64_t start,unsigned bits) {
        return origin && origin->callee_entry && origin->stack_operands && def.reached_start &&
               stack->before[pos].entry_coordinates && StackHistory::incoming_slot(start,bits);
    };
    auto missing_slot=[&](const StackHistory::Definition &def) {
        if (origin) {
            origin->uncertain=true;
            if (def.reached_start && !reaches_entry) origin->needs_stack_path=true;
        }
        if (out.scope.find("caller stack value unresolved")==out.scope.npos) out.scope+="; caller stack value unresolved";
    };
    bool byte_overlay=false;
    std::uint32_t overlay_next=0;
    const bool explicit_return_overlay=origin && origin->allow_unambiguous_local_sources &&
        !origin->first_write_only && !origin->callee_entry && !origin->operand_inputs &&
        reaches_entry && image.is_elf() && image.sysv_abi() && !image.go_code(begin) &&
        (wanted==ZYDIS_REGISTER_RAX || wanted==ZYDIS_REGISTER_EAX) &&
        current.ins.mnemonic==ZYDIS_MNEMONIC_RET && current.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
        current.ins.length==1 && current.ins.address_width==64 && !current.ins.raw.prefix_count &&
        !current.ins.operand_count_visible;
    std::optional<std::uint32_t> return_overlay_next;
    bool collect_zero=origin && origin->first_write_only && origin->collect_zero_bits &&
        ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted)==64 && !next_is_base &&
        wanted>=ZYDIS_REGISTER_RAX && wanted<=ZYDIS_REGISTER_R15 && wanted!=ZYDIS_REGISTER_RSP;
    struct PartialComplement {
        unsigned first,bits;
        std::optional<ZydisDecodedInstruction> condition;
        unsigned condition_pos;
    };
    std::optional<PartialComplement> partial;
    struct PreservedDword {
        std::uint32_t mask,younger;
        unsigned fuel;
    };
    std::optional<PreservedDword> preserved_dword;
    std::optional<std::uint32_t> complement_later;
    if (origin && origin->select_literal_complement) complement_later=use;
    auto unresolved_complement=[&] {
        origin->uncertain=true;
        out.scope+="; additional sources unresolved";
    };
    bool need_dword_definition=false;
    struct RhsObservation {
        ZydisRegister base=ZYDIS_REGISTER_NONE;
        std::uint32_t operation=0,younger=0,call=0;
        unsigned count=0;
    } rhs;
    std::optional<std::uint32_t> rotate_next;
    unsigned rotate_left=8;
    auto compare_next=origin && origin->capture_compare_call ? use : UINT32_MAX;
    auto exchange_next=origin && origin->exchange_edge && !origin->first_write_only &&
        !origin->callee_entry && !origin->operand_inputs ? use : UINT32_MAX;
    bool exchange_edge_seen=false;
    auto unresolved_rotate=[&] {
        if (origin) origin->uncertain=true;
        out.scope+="; additional sources unresolved";
    };
    for (unsigned nback = 0; nback < seen; ++nback) {
        const auto pos=seen-1-nback;
        const auto previous = history[pos];
        Instruction item;
        if (return_overlay_next && nback>8) return out;
        if (preserved_dword && !preserved_dword->fuel) return out;
        if (!decoder.read(image, previous, item)) {
            if (return_overlay_next || preserved_dword) return out;
            if (origin) origin->uncertain=true;
            out.scope+="; earlier source unresolved";
            return out;
        }
        const auto &compare_ins=item.ins;
        const bool compare_adjacent=compare_next!=UINT32_MAX &&
            std::uint64_t(previous)+compare_ins.length==compare_next;
        if (compare_next!=UINT32_MAX) compare_next=compare_adjacent &&
            !opaque(compare_ins) && compare_ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NONE &&
            compare_ins.meta.category!=ZYDIS_CATEGORY_COND_BR &&
            compare_ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
            compare_ins.meta.category!=ZYDIS_CATEGORY_RET ? previous : UINT32_MAX;
        bool exchange_failure=false;
        if (exchange_next!=UINT32_MAX) {
            const auto &edge=*origin->exchange_edge;
            const auto &ins=item.ins;
            const auto *flags=ins.cpu_flags;
            const bool next=std::uint64_t(previous)+ins.length==exchange_next;
            if (previous==edge.branch) {
                exchange_edge_seen=!exchange_edge_seen && exchange_next==edge.first && (edge.taken || next) &&
                    ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.operand_count_visible==1 &&
                    flags && flags->tested==ZYDIS_CPUFLAG_ZF &&
                    (edge.taken ? ins.mnemonic==ZYDIS_MNEMONIC_JNZ : ins.mnemonic==ZYDIS_MNEMONIC_JZ);
                exchange_next=exchange_edge_seen ? previous : UINT32_MAX;
            } else if (!next || opaque(ins) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                       (wanted!=ZYDIS_REGISTER_EAX && wanted!=ZYDIS_REGISTER_RAX)) {
                exchange_next=UINT32_MAX;
            } else {
                const auto ops=std::span(item.op,ins.operand_count);
                const bool zf_write=flags &&
                    ((flags->modified|flags->set_0|flags->set_1|flags->undefined)&ZYDIS_CPUFLAG_ZF);
                exchange_failure=exchange_edge_seen && zf_write && !(flags->undefined&ZYDIS_CPUFLAG_ZF) &&
                    ins.mnemonic==ZYDIS_MNEMONIC_CMPXCHG;
                if ((exchange_edge_seen && zf_write) ||
                    std::ranges::any_of(ops,[](const auto &v){return writes(v,ZYDIS_REGISTER_RAX);}))
                    exchange_next=UINT32_MAX;
                else exchange_next=previous;
            }
        }
        // Observe the RHS address only while following the original lhs
        // trace. A discontinuity or alias write cannot supply a definition.
        if (rhs.base!=ZYDIS_REGISTER_NONE) {
            if (++rhs.count>12 || opaque(item.ins) || std::uint64_t(previous)+item.ins.length!=rhs.younger ||
                item.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || item.ins.meta.category==ZYDIS_CATEGORY_RET)
                rhs.base=ZYDIS_REGISTER_NONE;
            else {
                rhs.younger=previous;
                for (unsigned i=0;i<item.ins.operand_count;++i) {
                    const auto &v=item.op[i];
                    if (!writes(v,rhs.base)) continue;
                    const auto &src=item.op[1];
                    if (rhs.call && i==0 && v.reg.value==rhs.base && v.size==64 &&
                        (v.actions&ZYDIS_OPERAND_ACTION_WRITE) && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                        item.ins.mnemonic==ZYDIS_MNEMONIC_MOV && item.ins.operand_count_visible==2 &&
                        src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==64 && item.ins.address_width==64 &&
                        src.mem.segment==ZYDIS_REGISTER_DS && src.mem.index==ZYDIS_REGISTER_NONE &&
                        LeafReads::index(src.mem.base)!=LeafReads::invalid &&
                        src.mem.disp.value>=INT32_MIN && src.mem.disp.value<=INT32_MAX)
                        *origin->rhs_address={previous,rhs.operation,rhs.call,rhs.base,src.mem.base,
                                              static_cast<std::int32_t>(src.mem.disp.value)};
                    rhs.base=ZYDIS_REGISTER_NONE;
                    break;
                }
            }
        }
        const auto root=parent(wanted);
        if (preserved_dword) {
            auto &proof=*preserved_dword;
            if (std::uint64_t(previous)+item.ins.length!=proof.younger ||
                item.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || opaque(item.ins)) return out;
            --proof.fuel;
            proof.younger=previous;
            const auto ops=std::span(item.op,item.ins.operand_count);
            const ZydisDecodedOperand *def=nullptr;
            for (const auto &operand:ops) {
                if (!writes(operand,root)) continue;
                if (def || operand.visibility!=ZYDIS_OPERAND_VISIBILITY_EXPLICIT ||
                    !(operand.actions&ZYDIS_OPERAND_ACTION_WRITE) ||
                    (operand.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                    (operand.size!=32 && operand.size!=64)) return out;
                def=&operand;
            }
            if (!def) continue;
            if (shift_write(item)==ShiftWrite::Written)
                evidence(previous,"preserved dword bits 0x"+hex_rva(proof.mask)+": "+
                    decoder.format(item,image.pe.image_base+previous));
            return out;
        }
        if (rotate_next) {
            if (!rotate_left || std::uint64_t(previous)+item.ins.length!=*rotate_next ||
                item.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || opaque(item.ins)) {
                unresolved_rotate();
                return out;
            }
            --rotate_left;
            *rotate_next=previous;
            const auto &dst=item.op[0];
            const auto m=item.ins.mnemonic;
            for (unsigned i=0;i<item.ins.operand_count;++i) {
                if (!writes(item.op[i],root)) continue;
                // Keep the original whole-register value, or the original
                // value supplied by a known zero-extending dword write.
                if (i || dst.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                    (dst.size!=32 && dst.size!=64) ||
                    (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
                     m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD)) {
                    unresolved_rotate();
                    return out;
                }
                rotate_next.reset();
            }
        }
        // On a normal near return immediately after LEAVE, the old RBP
        // supplies RSP. The memory value popped into RBP is not its source.
        if (!nback && wanted==ZYDIS_REGISTER_RSP && !next_is_base && origin &&
            origin->allow_owned_stack_witness && !origin->first_write_only && !origin->callee_entry &&
            image.sysv_abi() && !image.go_code(begin) &&
            current.ins.mnemonic==ZYDIS_MNEMONIC_RET && current.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            !current.ins.operand_count_visible && item.ins.mnemonic==ZYDIS_MNEMONIC_LEAVE &&
            item.ins.length==1 && item.ins.address_width==64 && !item.ins.raw.prefix_count &&
            std::uint64_t(previous)+item.ins.length==use) {
            evidence(previous,decoder.format(item,image.pe.image_base+previous)+" ; rsp = old rbp + 8");
            wanted=ZYDIS_REGISTER_RBP;
            continue;
        }
        const auto kind=item.ins.meta.category;
        if (return_overlay_next) {
            if (std::uint64_t(previous)+item.ins.length!=*return_overlay_next ||
                kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_RET ||
                kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR || opaque(item.ins))
                return out;
            unsigned writers=0;
            for (unsigned i=0;i<item.ins.operand_count;++i)
                writers+=writes(item.op[i],ZYDIS_REGISTER_RAX);
            if (!writers) {
                return_overlay_next=previous;
                continue;
            }
            const auto &dst=item.op[0],&src=item.op[1];
            if (writers==1 && item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                !(item.ins.attributes & ZYDIS_ATTRIB_HAS_LOCK) &&
                item.ins.mnemonic==ZYDIS_MNEMONIC_XOR && item.ins.operand_count_visible==2 &&
                dst.type==ZYDIS_OPERAND_TYPE_REGISTER && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (dst.reg.value==ZYDIS_REGISTER_EAX || dst.reg.value==ZYDIS_REGISTER_RAX) &&
                dst.actions==ZYDIS_OPERAND_ACTION_READWRITE && src.actions==ZYDIS_OPERAND_ACTION_READ &&
                dst.reg.value==src.reg.value) {
                // Keep SETcc and its unresolved condition. A full-register
                // zero followed by only an AL condition write proves 0/1.
                evidence(previous,decoder.format(item,image.pe.image_base+previous)+
                         " ; rax bits 63:1 known zero; rax is 0 or 1");
            }
            return out;
        }
        if (need_dword_definition && (kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_COND_BR ||
            kind==ZYDIS_CATEGORY_UNCOND_BR || kind==ZYDIS_CATEGORY_RET || opaque(item.ins))) return out;
        if (complement_later) {
            const auto category=item.ins.meta.category;
            const bool sequential=*complement_later>=previous && *complement_later-previous==item.ins.length &&
                category!=ZYDIS_CATEGORY_CALL && category!=ZYDIS_CATEGORY_RET &&
                category!=ZYDIS_CATEGORY_COND_BR && category!=ZYDIS_CATEGORY_UNCOND_BR && !opaque(item.ins);
            if (sequential) complement_later=previous;
            else if (partial) {
                unresolved_complement();
                return out;
            } else complement_later.reset();
        }
        if (partial) {
            unsigned writers=0;
            for (unsigned i=0; i<item.ins.operand_count; ++i)
                writers+=writes(item.op[i],root);
            if (!writers) continue;
            const auto &dst=item.op[0], &src=item.op[1];
            const auto m=item.ins.mnemonic;
            const bool literal=item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                item.ins.operand_count_visible==2 && writers==1 &&
                dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==wanted &&
                ((m==ZYDIS_MNEMONIC_MOV && dst.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                  src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                 (m==ZYDIS_MNEMONIC_XOR && dst.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                  src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==wanted));
            if (!literal) {
                unresolved_complement();
                return out;
            }
            std::optional<NativeLine> flags;
            if (partial->condition) {
                flags=flag_producer(image,*partial->condition,history.first(partial->condition_pos));
                if (!flags) {
                    unresolved_complement();
                    return out;
                }
            }
            const auto last=partial->first+partial->bits-1;
            std::string upper=partial->first ? "bits 0.."+std::to_string(partial->first-1)+" and " : "bits ";
            upper+=std::to_string(last+1)+"..31";
            // Origin evidence is paginated after analysis. Keep both
            // independent definitions and any flags on one physical row.
            auto &line=out.lines.back().text;
            line+=" ; defines bits "+std::to_string(partial->first)+".."+std::to_string(last);
            if (flags) line+=" ; flags@+0x"+hex_rva(flags->rva)+": "+flags->text;
            line+=" ; "+upper+" from +0x"+hex_rva(previous)+": "+
                decoder.format(item,image.pe.image_base+previous);
            return out;
        }
        if (collect_zero) {
            const bool zero=item.ins.mnemonic==ZYDIS_MNEMONIC_XOR &&
                item.ins.operand_count_visible==2 && item.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER && item.op[0].reg.value==item.op[1].reg.value &&
                parent(item.op[0].reg.value)==root && item.op[0].size>=32;
            if (byte_overlay) {
                if (previous+item.ins.length!=overlay_next || opaque(item.ins) ||
                    item.ins.meta.category==ZYDIS_CATEGORY_CALL) return out;
                if (zero) {
                    origin->zero_bits=~std::uint64_t{1};
                    return out;
                }
                for (unsigned i=0;i<item.ins.operand_count;++i) {
                    const auto &arg=item.op[i];
                    if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (arg.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) && parent(arg.reg.value)==root)
                        return out;
                }
                overlay_next=previous;
                continue;
            }
            if (zero) origin->zero_bits=~std::uint64_t{0};
        }
        if (item.ins.meta.category == ZYDIS_CATEGORY_CALL) {
            collect_zero=false;
            if (wanted==ZYDIS_REGISTER_RSP && preserved_rsp_call==previous) continue;
            if (call_to_next(item.ins)) {
                rhs.base=ZYDIS_REGISTER_NONE;
                if (root!=ZYDIS_REGISTER_RSP) continue;
                if (out.lines.size()==limit) out.limited=true;
                else evidence(previous,decoder.format(item,image.pe.image_base+previous)+" (push return address)");
                return out;
            }
            CallSite site(history.first(pos),previous,reaches_entry,origin && origin->callee_entry);
            if (origin && !nback) site.route=origin->return_path;
            site.want_linear_eax=origin && !origin->first_write_only && !origin->callee_entry &&
                                 origin->expand_operands && wanted==ZYDIS_REGISTER_EAX && !site.route;
            LeafReads leaf_reads;
            if (origin && !origin->first_write_only && !origin->callee_entry && origin->expand_operands &&
                root==ZYDIS_REGISTER_RAX && (wanted==ZYDIS_REGISTER_EAX || wanted==ZYDIS_REGISTER_RAX) &&
                !site.route)
                site.leaf_reads=&leaf_reads;
            site.want_physical_rdx=origin && wanted==ZYDIS_REGISTER_RDX && !origin->callee_entry &&
                !origin->first_write_only && !origin->return_path && !next_is_base &&
                origin->rdx_source_block!=UINT32_MAX && previous>=origin->rdx_source_block &&
                previous<use && use-previous<=32 && nback<=4;
            if (site.want_physical_rdx) site.leaf_reads=&leaf_reads;
            const auto effect=call_effect(decoder,image,previous,item.ins,root,accumulator_bytes(wanted),&site);
            if (rhs.base!=ZYDIS_REGISTER_NONE) {
                const auto index=LeafReads::index(rhs.base);
                if (!rhs.call && !site.route && index!=LeafReads::invalid &&
                    effect==CallEffect::DefinedReturn && site.returned && site.leaf_reads &&
                    site.leaf_reads->valid && !(site.leaf_reads->touched&(1u<<index)))
                    rhs.call=previous;
                else
                    rhs.base=ZYDIS_REGISTER_NONE;
            }
            if (site.conditional && origin && origin->expand_returns && root!=ZYDIS_REGISTER_RAX &&
                preserved_on_returns(decoder,image,item.ins,root,site)) continue;
            std::optional<NativeAnswer> partial_returns;
            if (site.conditional && origin && origin->expand_returns && root==ZYDIS_REGISTER_RAX) {
                bool partial=false;
                const bool allow_partial=origin->report_partial_returns && wanted==ZYDIS_REGISTER_EAX && !nback &&
                    !origin->callee_entry && !origin->first_write_only && !origin->return_path;
                auto candidates=conditional_returns(image,begin,use,history.first(pos+1),reaches_entry,wanted,*origin,
                                                    allow_partial,partial);
                if (partial) partial_returns=std::move(candidates);
                else if (candidates) {
                    if (next_is_base) candidates->lines.front().text.insert(0,"base: ");
                    for (auto &line:candidates->lines) append_input(out,std::move(line),limit);
                    out.scope+="; conditional return candidates";
                    origin->assumptions.note(out,image);
                    return out;
                }
            }
            note_call_effect(image,out,origin,site,effect);
            if (effect==CallEffect::Preserved || effect==CallEffect::Convention) continue;
            if (site.want_physical_rdx && effect==CallEffect::DefinedReturn && site.returned && site.ret) {
                if (const auto *writer=leaf_reads.full_entry_copy(ZYDIS_REGISTER_RDX)) {
                    const bool memory=writer->transfer==LeafReads::Transfer::Load;
                    const auto callee=site.path.front();
                    const auto src=memory ? leaf_reads.base :
                        static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+writer->src);
                    Instruction op;
                    if (decoder.read(image,writer->ip,op)) {
                        if (out.lines.size()==limit) {out.limited=true;return out;}
                        evidence(previous,decoder.format(item,image.pe.image_base+previous)+" ; callee defines rdx");
                        append_input(out,{writer->ip,"callee: "+decoder.format(op,image.pe.image_base+writer->ip),callee},limit);
                        if (memory) {
                            if (origin) origin->uncertain=true;
                            out.scope+="; callee memory value unresolved";
                        }
                        // Resume at the original caller value, before this
                        // concrete CALL, not the post-call carrier version.
                        if (out.limited) return out;
                        wanted=src;
                        next_is_base=memory;
                        continue;
                    }
                }
            }
            if (root==ZYDIS_REGISTER_RAX) {
                if (effect!=CallEffect::DefinedReturn) {
                    if (origin) {
                        origin->possible_return=origin->uncertain=true;
                        if (compare_adjacent && origin->capture_compare_call && origin->first_write_only &&
                            item.ins.mnemonic==ZYDIS_MNEMONIC_CALL && item.ins.length==5 &&
                            item.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && !item.ins.raw.prefix_count &&
                            item.ins.operand_count_visible==1 && item.op[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                            item.ins.raw.imm[0].is_relative)
                            origin->compare_call_at=previous;
                    }
                    out.scope+="; callee result unresolved";
                }
                if (out.lines.size() == limit) out.limited=true;
                else {
                    std::string label;
                    if (item.ins.raw.imm[0].is_relative) {
                        const auto dest=std::int64_t(previous)+item.ins.length+item.ins.raw.imm[0].value.s;
                        if (dest>=0 && dest<image.pe.image_size) label=image.display_name(static_cast<std::uint32_t>(dest));
                    } else if (item.ins.operand_count_visible) label=import_target(image,previous,item.ins,item.op[0]);
                    auto text=label.empty() ? decoder.format(item,image.pe.image_base+previous) : "call "+label;
                    evidence(previous,text+(image.sysv_abi() ? " (SysV return register)" : " (Win64 return register)"));
                }
                if (partial_returns) {
                    // Keep the original unresolved CALL evidence and scope.
                    // Only append rows after the already validated guard.
                    out.scope+="; one conditional return proved, other paths not proved to return";
                    for (auto &row:std::span(partial_returns->lines).subspan(1))
                        append_input(out,std::move(row),limit);
                    origin->assumptions.note(out,image);
                    return out;
                }
                if (effect==CallEffect::DefinedReturn && site.ret && (!origin || !origin->first_write_only)) {
                    OriginScan source(origin);
                    std::vector<OriginScan::StackInput> stack_operands;
                    std::vector<OriginScan::OperandInput> operand_inputs;
                    source.stack_operands=&stack_operands;
                    source.callee_entry=true;
                    source.expand_comparison=!origin || origin->expand_comparison;
                    source.operand_inputs=&operand_inputs;
                    source.expand_operands=!origin || origin->expand_operands;
                    // Allow a caller's conditional move to select a return
                    // value that itself comes from a conditional move. Only
                    // the first call boundary gets another selection.
                    source.expand_select=!origin || origin->expand_select ||
                        (!origin->callee_entry && origin->expand_operands && origin->join_call_inputs);
                    if (site.tail_count) {
                        std::vector<NativeLine> tails;
                        append_tail_sites(tails,decoder,image,site);
                        for (auto &row:tails) append_input(out,std::move(row),limit);
                    }
                    // Each callee keeps its own frame until an input is
                    // translated back to its physical location at CALL.
                    const bool byte_result=wanted==ZYDIS_REGISTER_EAX && site.zero_extend_al;
                    const auto callee_reg=byte_result ? ZYDIS_REGISTER_AL : wanted;
                    auto value=local_query(image,mode,site.path.front(),site.path[site.ret],ZydisRegisterGetString(callee_reg),
                                           limit,std::span(site.path).first(site.ret),false,&source);
                    const auto input=source.pending.empty() ? ZYDIS_REGISTER_NONE : gpr(source.pending);
                    if (value.lines.empty() || !value.error.empty()) return out;
                    const bool incomplete=source.needs_operand_paths || source.uncertain || source.needs_stack_path ||
                                          parent(input)==ZYDIS_REGISTER_RSP;
                    if (incomplete) {
                        if (origin && origin->join_call_inputs && origin->expand_select && origin->expand_operands) {
                            if (auto joined=register_call_inputs(decoder,image,site,begin,wanted,limit,*origin)) {
                                joined->lines.front().text.insert(0,"callee: ");
                                for (auto &row:joined->lines) append_input(out,std::move(row),limit);
                                origin->assumptions.note(out,image);
                                if (origin->partial_comparison) partial_input(out,origin);
                                return out;
                            }
                        }
                        partial_input(out,origin,false);
                    }
                    value.lines.front().text.insert(0,"callee: ");
                    if (byte_result && !site.route) value.lines.front().text+=" (EAX = zero_extend(AL))";
                    if (site.route) for (auto &row:value.lines) row.reader_entry=site.path.front();
                    for (auto &row:value.lines) append_input(out,std::move(row),limit);
                    if (out.limited) return out;
                    record_assumptions(image,out,origin,source.assumptions);
                    for (auto &operand:operand_inputs) {
                        if (operand.reg!=ZYDIS_REGISTER_NONE)
                            register_input(out,image,begin,previous,history.first(pos),reaches_entry,limit,std::move(operand),origin);
                        else {
                            std::int64_t start=0;
                            const auto def=caller_slot(pos,operand.slot,start);
                            stack_operand_input(out,decoder,image,begin,history,pos,reaches_entry,limit,*stack,std::move(operand),start,def,origin);
                        }
                    }
                    if (incomplete && site.leaf_reads && !out.limited && !value.limited)
                        leaf_reads.append(out,limit,site.path.front(),wanted==ZYDIS_REGISTER_EAX ? 32 : 64,operand_inputs);
                    if (source.partial_comparison) partial_input(out,origin);
                    out.limited|=value.limited;
                    if (out.limited || incomplete) return out;
                    if (source.pointer_load && source.pointer_load->base==input && stack_operands.empty()) {
                        // The callee dereferenced a caller-supplied pointer before any
                        // store could change it. Look up the value at CALL, including
                        // intervening stores since the caller took its address.
                        const auto load=*source.pointer_load;
                        StackHistory::State args;
                        for (auto ip:site.caller) StackHistory::advance(decoder,image,ip,args,true,false);
                        const auto address=args.regs.get(args.frame,input).slot();
                        if (address!=Frame::unknown && args.frame.sp!=Frame::unknown && address+load.displacement>=args.frame.sp) {
                            const auto start=address+load.displacement;
                            const auto &frame=frame_at(pos);
                            const auto def=stack->find(pos,start,load.bits,reaches_entry && frame.entry_coordinates);
                            if (def.index>=0) {
                                OriginScan arm; arm.expand_operands=false; arm.expand_select=false;
                                trace_input(out,image,begin,previous,history.first(pos),reaches_entry,limit,"base: ",input,arm,origin);
                                wanted=store_source(def.index,start,load.bits);
                                if (wanted==ZYDIS_REGISTER_NONE) return out;
                                next_is_base=load.supplies_base;
                                nback=seen-1-def.index;
                                continue;
                            }
                        }
                    }
                    // A binary operation has a register input as well as the
                    // memory operand. Trace each incoming slot independently.
                    for (auto operand:stack_operands) {
                        std::int64_t start=0;
                        const auto def=caller_slot(pos,operand,start);
                        if (def.index>=0) {
                            const auto part=store_source(def.index,start,operand.bits);
                            if (part!=ZYDIS_REGISTER_NONE) {
                                OriginScan arm;
                                arm.expand_operands=false;
                                if (trace_input(out,image,begin,history[def.index],history.first(def.index),reaches_entry,
                                                limit,"stack input: ",part,arm,origin)) missing_slot(def);
                            }
                        } else if (def.argument) {
                            append_input(out,{previous,"stack input"+StackHistory::argument_text(image,begin,def.argument,start,true)},limit);
                        } else if (forward_slot(pos,def,start,operand.bits)) {
                            origin->stack_operands->push_back({start,operand.bits});
                        } else missing_slot(def);
                        if (out.limited) return out;
                    }
                    if (source.entry_stack) {
                        std::int64_t start=0;
                        const auto def=caller_slot(pos,*source.entry_stack,start);
                        if (def.index>=0) {
                            wanted=store_source(def.index,start,source.entry_stack->bits);
                            if (wanted==ZYDIS_REGISTER_NONE) return out;
                            nback=seen-1-def.index;
                            continue;
                        }
                        if (def.argument) {
                            auto text=StackHistory::argument_text(image,begin,def.argument,start,true);
                            if (stack_operands.empty()) out.lines.back().text+=text;
                            else append_input(out,{previous,"value"+text},limit);
                        } else if (forward_slot(pos,def,start,source.entry_stack->bits)) {
                            origin->entry_stack=OriginScan::StackInput{start,source.entry_stack->bits};
                        } else missing_slot(def);
                    } else if (input!=ZYDIS_REGISTER_NONE) {
                        if (!stack_operands.empty()) {
                            OriginScan arm;
                            arm.expand_operands=false;
                            if (trace_input(out,image,begin,previous,history.first(pos),reaches_entry,limit,
                                            source.pending_base ? "base: " : "value: ",input,arm,origin)) {
                                if (origin) origin->uncertain=true;
                                out.scope+="; earlier source unresolved";
                            }
                            return out;
                        }
                        wanted=input;
                        next_is_base=source.pending_base;
                        continue;
                    }
                }
            } else {
                if (origin) origin->uncertain=true;
                if (image.go_code(previous)) {
                    if (out.lines.size()<limit) evidence(previous,decoder.format(item,image.pe.image_base+previous));
                    else out.limited=true;
                    out.scope+="; Go call, earlier source unresolved";
                } else if (nonvolatile_gpr(root,image.sysv_abi())) {
                    if (out.lines.size()<limit) evidence(previous,decoder.format(item,image.pe.image_base+previous));
                    else out.limited=true;
                    out.scope+="; callee preservation unproved, earlier source unresolved";
                } else out.scope += "; volatile register across call, earlier source unresolved";
            }
            return out;
        }
        if (opaque(item.ins)) {
            if (origin) origin->uncertain=true;
            out.scope += "; opaque transfer, earlier source unresolved";
            return out;
        }
        for (unsigned n = 0; n < item.ins.operand_count; ++n) {
            const auto &op = item.op[n];
            if (op.type != ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                parent(op.reg.value)!=root)
                continue;
            if (need_dword_definition) {
                // A full, unconditional dword definition is enough: the
                // high old bits at the edit were all zero, not input bits.
                const auto repeated=ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE;
                if (n || !item.ins.operand_count_visible || op.size!=32 ||
                    !(op.actions&ZYDIS_OPERAND_ACTION_WRITE) || (op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                    (item.ins.attributes&repeated) || shift_write(item)!=ShiftWrite::Written) return out;
                for (unsigned j=1;j<item.ins.operand_count;++j)
                    if (item.op[j].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (item.op[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                        parent(item.op[j].reg.value)==root) return out;
                need_dword_definition=false;
            }
            const auto width = ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64, wanted);
            if (width == 8 && op.size == 8 && op.reg.value != wanted)
                continue;
            const auto m=item.ins.mnemonic;
            const auto effect=n==0 ? shift_write(item) : ShiftWrite::Written;
            if (effect==ShiftWrite::Unchanged && (op.size!=32 || width<=32)) continue;
            if (out.lines.size() == limit) {
                out.limited = true;
                return out;
            }
            // AX, CX, DX and BX may be assembled from two independent byte
            // writes. Trace each slice through the same predecessor path.
            if (width == 16 && op.size == 8 && (op.actions & ZYDIS_OPERAND_ACTION_WRITE) &&
                (!origin || !origin->first_write_only)) {
                const auto high = register_part(wanted, 8, 1);
                if (high != ZYDIS_REGISTER_NONE) {
                    const auto prior = history.first(pos + 1);
                    OriginScan arm;
                    arm.expand_operands = !origin || origin->expand_operands;
                    arm.expand_select = !origin || origin->expand_select;
                    const bool low_pending = trace_input(out, image, begin, use, prior, reaches_entry, limit,
                                                         "low byte: ", register_part(wanted, 8), arm, origin);
                    const bool high_pending = trace_input(out, image, begin, use, prior, reaches_entry, limit,
                                                          "high byte: ", high, arm, origin);
                    if (low_pending || high_pending) {
                        if (origin) origin->uncertain = true;
                        out.scope += "; additional byte sources unresolved";
                    }
                    return out;
                }
            }
            auto text = decoder.format(item, image.pe.image_base + previous);
            const bool multi_shift = n == 0 && (funnel_shift(m) || carry_rotate(m));
            if (effect==ShiftWrite::Unchanged) {
                evidence(previous, std::move(text) + " (upper 32 bits zeroed)");
                wanted=op.reg.value;
                break;
            }
            if (multi_shift && (width<=op.size || op.size==32)) {
                if (!shift_count(item).immediate)
                    text += op.size == 32 && width == 64 ? " (zero count preserves low 32 bits; upper 32 bits zeroed)" :
                                                          " (zero count preserves value)";
                evidence(previous, std::move(text));
                if (!origin || !origin->first_write_only)
                    shifted_inputs(out, image, item, begin, previous, history.first(pos),
                                   reaches_entry, limit, origin);
                return out;
            }
            if (exchange_failure && !next_is_base && (width==32 || width==64) && op.size==width &&
                op.reg.value==wanted && n>=item.ins.operand_count_visible &&
                (op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                item.ins.address_width==64 && item.ins.operand_count_visible==2 &&
                (item.ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                const auto &mem=item.op[0], &src=item.op[1];
                if (mem.type==ZYDIS_OPERAND_TYPE_MEMORY && mem.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                    mem.mem.segment==ZYDIS_REGISTER_DS && mem.size==width &&
                    !(item.ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_XACQUIRE|ZYDIS_ATTRIB_HAS_XRELEASE)) &&
                    mem.mem.index==ZYDIS_REGISTER_NONE &&
                    mem.mem.base>=ZYDIS_REGISTER_RAX && mem.mem.base<=ZYDIS_REGISTER_R15 &&
                    mem.mem.base!=ZYDIS_REGISTER_RAX && mem.mem.base!=ZYDIS_REGISTER_RSP &&
                    mem.actions==ZYDIS_OPERAND_ACTION_READ_CONDWRITE &&
                    src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==width &&
                    (src.actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
                    !(src.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                    evidence(previous,std::move(text)+" ; "+ZydisRegisterGetString(wanted)+
                        " is this operation's observed m"+std::to_string(width)+
                        " on the ZF=0 edge at +0x"+hex_rva(origin->exchange_edge->branch));
                    return out;
                }
            }
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE)
                text += " (conditional write)";
            else if (op.size < width && op.size != 32)
                text += " (partial register write)";
            const bool supplies_base=next_is_base;
            evidence(previous,std::move(text));
            if (m==ZYDIS_MNEMONIC_PEXTRW && origin && origin->allow_unambiguous_local_sources &&
                !origin->callee_entry && !origin->first_write_only && !origin->operand_inputs &&
                !origin->stack_operands && !supplies_base && !n && out.lines.size()==1 &&
                out.lines.size()<limit && width==16 && op.size==32 &&
                wanted==register_part(op.reg.value,16) && root!=ZYDIS_REGISTER_RSP &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && item.ins.operand_count_visible==3 &&
                op.actions==ZYDIS_OPERAND_ACTION_WRITE) {
                const auto &vec=item.op[1], &index=item.op[2];
                if (vec.type==ZYDIS_OPERAND_TYPE_REGISTER && vec.reg.value>=ZYDIS_REGISTER_XMM0 &&
                    vec.reg.value<=ZYDIS_REGISTER_XMM15 && vec.size==128 &&
                    vec.actions==ZYDIS_OPERAND_ACTION_READ && index.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                    index.imm.value.u<8) {
                    if (auto source=word_source(pos,xmm_id(vec.reg.value),16*unsigned(index.imm.value.u)))
                        evidence(source->rva,std::move(source->text));
                }
            }
            const bool whole_vector_copy=wanted==op.reg.value && width==64;
            const bool low_dword_vector_copy=width==32 && parent(wanted)==op.reg.value;
            if (origin && origin->vector_copy && out.lines.size()==1 && reaches_entry && !supplies_base &&
                !n && (whole_vector_copy || low_dword_vector_copy) && op.size==64 && root!=ZYDIS_REGISTER_RSP &&
                op.actions==ZYDIS_OPERAND_ACTION_WRITE && m==ZYDIS_MNEMONIC_MOVQ &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && item.ins.operand_count_visible==2) {
                const auto &src=item.op[1];
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.actions==ZYDIS_OPERAND_ACTION_READ &&
                    src.reg.value>=ZYDIS_REGISTER_XMM0 && src.reg.value<=ZYDIS_REGISTER_XMM15)
                    *origin->vector_copy=OriginScan::VectorCopy{pos,static_cast<unsigned>(xmm_id(src.reg.value)),
                        whole_vector_copy ? 3u : 1u};
            }
            if (complement_later && wanted==ZYDIS_REGISTER_EAX && !origin->first_write_only &&
                !supplies_base && out.lines.size()==1 && root!=ZYDIS_REGISTER_RSP && n==0 && width==32 && op.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                (op.size==8 || op.size==16) && ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,op.reg.value)==op.size &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY) {
                const bool condition=item.ins.meta.category==ZYDIS_CATEGORY_SETCC && item.ins.operand_count_visible==1;
                const bool literal=m==ZYDIS_MNEMONIC_MOV && item.ins.operand_count_visible==2 &&
                    item.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
                const bool high=op.reg.value>=ZYDIS_REGISTER_AH && op.reg.value<=ZYDIS_REGISTER_BH;
                if ((condition || literal) &&
                    register_part(wanted,op.size,high ? 1 : 0)==op.reg.value) {
                    partial.emplace(PartialComplement{high ? 8u : 0u,op.size,
                        condition ? std::optional{item.ins} : std::nullopt,pos});
                    break;
                }
            }
            if (origin && origin->allow_owned_stack_witness && !origin->callee_entry &&
                !origin->first_write_only && !origin->operand_inputs && !supplies_base &&
                out.lines.size()==1 && !n && width==64 && wanted==root &&
                wanted!=ZYDIS_REGISTER_RSP && wanted!=ZYDIS_REGISTER_RBP &&
                (op.size==8 || op.size==16) && register_part(root,op.size)==op.reg.value &&
                op.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                item.ins.operand_count_visible==2 && item.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (m==ZYDIS_MNEMONIC_ROL || m==ZYDIS_MNEMONIC_ROR) && effect==ShiftWrite::Written) {
                // The rotate permutes the old low bits, leaving the rest
                // untouched. Both parts depend on the same old register.
                rotate_next=previous;
                break;
            }
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE || (op.size<width && op.size!=32)) {
                if ((!origin || (!origin->first_write_only && origin->expand_select)) && n==0 &&
                    item.ins.meta.category==ZYDIS_CATEGORY_CMOV && item.ins.operand_count_visible==2 &&
                    (width<=op.size || (width==64 && op.size==32)) &&
                    (item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER || item.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY)) {
                    select_sources(out,decoder,image,item,begin,previous,history.first(pos),
                                   reaches_entry,limit,origin,wanted);
                } else {
                    if (origin) origin->uncertain=true;
                    out.scope+="; additional sources unresolved";
                }
                // Retain the old unresolved verdict and the writer itself.
                // Only bits outside this physical destination can be traced
                // independently of the operation, not its flags or result.
                if (origin && origin->allow_unambiguous_local_sources && !origin->callee_entry &&
                    !origin->first_write_only && !origin->operand_inputs && !supplies_base &&
                    !nback && !n && out.lines.size()==1 && out.lines.size()<limit &&
                    width==32 && (op.size==8 || op.size==16) &&
                    root>=ZYDIS_REGISTER_RAX && root<=ZYDIS_REGISTER_R15 &&
                    root!=ZYDIS_REGISTER_RSP && root!=ZYDIS_REGISTER_RBP &&
                    op.visibility==ZYDIS_OPERAND_VISIBILITY_EXPLICIT &&
                    (op.actions&ZYDIS_OPERAND_ACTION_WRITE) && !(op.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                    item.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NONE && !opaque(item.ins) &&
                    effect==ShiftWrite::Written && std::uint64_t(previous)+item.ins.length==use &&
                    // Leave the established complete SETcc return proof alone.
                    item.ins.meta.category!=ZYDIS_CATEGORY_SETCC &&
                    std::none_of(item.op+1,item.op+item.ins.operand_count,
                                 [&](const auto &other){return writes(other,root);})) {
                    const auto offset=op.reg.value>=ZYDIS_REGISTER_AH && op.reg.value<=ZYDIS_REGISTER_BH ? 8 : 0;
                    if (register_part(wanted,op.size,offset/8)==op.reg.value) {
                        const auto written=((UINT32_C(1)<<op.size)-1)<<offset;
                        preserved_dword=PreservedDword{~written,previous,8};
                        break;
                    }
                }
                if (explicit_return_overlay && !nback && !n && !supplies_base &&
                    out.lines.size()==1 && std::uint64_t(previous)+item.ins.length==use &&
                    item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                    item.ins.meta.category==ZYDIS_CATEGORY_SETCC && item.ins.operand_count_visible==1 &&
                    op.actions==ZYDIS_OPERAND_ACTION_WRITE && op.reg.value==ZYDIS_REGISTER_AL && op.size==8) {
                    return_overlay_next=previous;
                    break;
                }
                if (collect_zero && n==0 && !supplies_base && item.ins.meta.category==ZYDIS_CATEGORY_SETCC &&
                    op.size==8 && op.reg.value==register_part(root,8) &&
                    !(op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                    byte_overlay=true;
                    overlay_next=previous;
                    break;
                }
                return out;
            }
            if (origin && origin->first_write_only) return out;
            // A register swap is two simultaneous copies from the versions
            // before this instruction. Follow only the requested output.
            if (m==ZYDIS_MNEMONIC_XCHG && n<2 && item.ins.operand_count_visible==2 &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                (op.size==32 || op.size==64) && (!origin || !origin->callee_entry)) {
                const auto &other=item.op[1-n];
                if (other.type==ZYDIS_OPERAND_TYPE_REGISTER && other.size==op.size &&
                    op.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                    other.actions==ZYDIS_OPERAND_ACTION_READWRITE) {
                    const auto opposite=parent(other.reg.value);
                    if (opposite!=root && root!=ZYDIS_REGISTER_RSP && root!=ZYDIS_REGISTER_RBP &&
                        opposite!=ZYDIS_REGISTER_RSP && opposite!=ZYDIS_REGISTER_RBP) {
                        const unsigned byte=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0;
                        const auto slice=register_part(other.reg.value,std::min<unsigned>(width,op.size),byte);
                        if (slice!=ZYDIS_REGISTER_NONE) {
                            if (width==64 && op.size==32)
                                out.lines.back().text+=" (zero-extended to 64 bits)";
                            wanted=slice;
                            next_is_base=supplies_base;
                            break;
                        }
                    }
                }
            }
            if (item.ins.meta.category==ZYDIS_CATEGORY_SETCC) {
                if (auto flags=flag_producer(image,item.ins,history.first(pos))) {
                    const auto compare=flags->rva;
                    flags->text.insert(0,"flags: ");
                    append_input(out,std::move(*flags),limit);
                    if (out.limited || (origin && !origin->expand_comparison)) return out;
                    const auto prior=history.first(pos);
                    const auto found=std::find(prior.rbegin(),prior.rend(),compare);
                    Instruction producer;
                    if (found==prior.rend() || !decoder.read(image,compare,producer) ||
                        (producer.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && producer.ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return out;
                    const auto *changes=producer.ins.cpu_flags;
                    if (changes && item.ins.cpu_flags && !(item.ins.cpu_flags->tested & ~(changes->set_0|changes->set_1))) return out;
                    const auto at=static_cast<unsigned>(found.base()-prior.begin()-1);
                    const auto &left=producer.op[0],&right=producer.op[1];
                    const bool same=left.type==ZYDIS_OPERAND_TYPE_REGISTER && right.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        left.reg.value==right.reg.value;
                    if (same && producer.ins.mnemonic==ZYDIS_MNEMONIC_CMP) return out;
                    for (unsigned side=0;side<(same ? 1u : 2u);++side) {
                        const std::string role=same ? "value" : side ? "rhs" : "lhs";
                        const auto &operand=producer.op[side];
                        auto reg_input=[&](std::string label,ZydisRegister r) {
                            if (r>=ZYDIS_REGISTER_AL && r<=ZYDIS_REGISTER_R15)
                                register_input(out,image,begin,compare,history.first(at),reaches_entry,limit,{std::move(label),compare,r},origin);
                        };
                        if (operand.type==ZYDIS_OPERAND_TYPE_REGISTER) reg_input(role,operand.reg.value);
                        if (operand.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                        const auto slot=slot_at(at,producer,operand);
                        if (slot!=Frame::unknown) {
                            const bool coordinates=stack->before[at].entry_coordinates;
                            const auto def=stack->find(at,slot,operand.size,reaches_entry && coordinates);
                            stack_operand_input(out,decoder,image,begin,history,at,reaches_entry,limit,*stack,
                                                {role,compare,ZYDIS_REGISTER_NONE,{slot,operand.size}},slot,def,origin);
                        } else {
                            reg_input(role+" base",operand.mem.base);
                            reg_input(role+" index",operand.mem.index);
                            if (operand.mem.segment==ZYDIS_REGISTER_FS || operand.mem.segment==ZYDIS_REGISTER_GS)
                                partial_input(out,origin);
                        }
                    }
                } else {
                    if (origin) {origin->uncertain=true; origin->needs_operand_paths=!reaches_entry;}
                    out.scope+="; condition flags unresolved";
                }
                return out;
            }
            if (const auto ext = accumulator_extension(m); ext.source != ZYDIS_REGISTER_NONE) {
                // CBW/CWDE/CDQE copy the input-covered low bits
                // unchanged. Do not widen an AL/AH/AX source request
                // and accidentally follow a disjoint byte definition.
                const unsigned byte=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0;
                const auto lane=!ext.high && parent(wanted)==parent(ext.source)
                    ? register_part(ext.source,width,byte) : ZYDIS_REGISTER_NONE;
                // Bits made from the sign, including CBW's new AH and
                // CWD/CDQ/CQO outputs, still need the original source.
                wanted=lane!=ZYDIS_REGISTER_NONE ? lane : ext.source;
                break;
            }
            if (implicit_integer_math(item.ins)) {
                implicit_math_sources(out, decoder, image, item, n, wanted, begin, history.first(pos + 1),
                                      reaches_entry, limit, origin);
                return out;
            }
            const bool full_result=!n && (wanted==op.reg.value || (width==64 && op.size==32));
            // BMI2 shifts read two old versions; neither is an implicit
            // read of the destination. Attach only exact covering definitions
            // from the supplied local history, not a value or an ABI slot.
            if (full_result && !supplies_base && origin && origin->allow_unambiguous_local_sources &&
                origin->expand_operands && !origin->callee_entry && !origin->operand_inputs &&
                (m==ZYDIS_MNEMONIC_SHLX || m==ZYDIS_MNEMONIC_SHRX || m==ZYDIS_MNEMONIC_SARX) &&
                item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX && item.ins.operand_count_visible==3 &&
                (op.size==32 || op.size==64) && item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                item.op[2].type==ZYDIS_OPERAND_TYPE_REGISTER && item.op[1].size==op.size &&
                item.op[2].size==op.size && parent(item.op[1].reg.value)!=ZYDIS_REGISTER_RSP &&
                parent(item.op[2].reg.value)!=ZYDIS_REGISTER_RSP) {
                const std::array regs{item.op[1].reg.value,item.op[2].reg.value};
                std::array<std::optional<NativeLine>,2> witnesses;
                unsigned pending=3;
                auto younger=previous;
                for (unsigned i=pos, budget=8; i && budget && pending; --budget) {
                    const auto ip=history[--i];
                    Instruction source;
                    if (!decoder.read(image,ip,source) || std::uint64_t(ip)+source.ins.length!=younger ||
                        opaque(source.ins) || source.ins.meta.category==ZYDIS_CATEGORY_CALL ||
                        source.ins.meta.category==ZYDIS_CATEGORY_RET ||
                        source.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                        source.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
                    younger=ip;
                    for (unsigned arm=0;arm<regs.size();++arm) {
                        const auto bit=1u<<arm;
                        if (!(pending&bit)) continue;
                        for (unsigned k=0;k<source.ins.operand_count;++k) {
                            const auto &def=source.op[k];
                            if (!writes(def,parent(regs[arm]))) continue;
                            pending &= ~bit;
                            // Only one plain explicit writer of this root:
                            // a narrower partial write must block the older
                            // full value rather than be ignored.
                            const bool repeat=std::any_of(&source.op[0]+k+1,&source.op[0]+source.ins.operand_count,
                                [&](const auto &other){return writes(other,parent(regs[arm]));});
                            if (!repeat && def.visibility==ZYDIS_OPERAND_VISIBILITY_EXPLICIT &&
                                (def.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                                !(def.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                                (def.size==32 || def.size==64) && source.ins.meta.category!=ZYDIS_CATEGORY_SHIFT &&
                                source.ins.meta.category!=ZYDIS_CATEGORY_ROTATE)
                                witnesses[arm]=NativeLine{ip,decoder.format(source,image.pe.image_base+ip)};
                            break;
                        }
                    }
                }
                const bool same=regs[0]==regs[1];
                if (witnesses[0]) {
                    witnesses[0]->text.insert(0,same ? "value/count: " : "value: ");
                    append_input(out,std::move(*witnesses[0]),limit);
                }
                if (!same && witnesses[1]) {
                    witnesses[1]->text.insert(0,"count: ");
                    append_input(out,std::move(*witnesses[1]),limit);
                }
                if (bool(witnesses[0])!=bool(witnesses[1])) {
                    origin->uncertain=true;
                    out.scope+="; additional shift inputs unresolved";
                }
                return out;
            }
            const bool carry=full_result && (m==ZYDIS_MNEMONIC_ADC || m==ZYDIS_MNEMONIC_SBB);
            if (carry) {
                if (auto writer=flag_producer(image,item.ins,history.first(pos))) {
                    out.lines.back().text+=" ; carry from +0x"+hex_rva(writer->rva)+" "+writer->text;
                } else {
                    if (origin) origin->uncertain=true;
                    out.scope+="; carry source unresolved";
                }
                if (m==ZYDIS_MNEMONIC_SBB && item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.reg.value==item.op[1].reg.value) return out;
            }
            if (!nback && !n && !supplies_base && width==8 &&
                origin && origin->allow_unambiguous_local_sources && origin->expand_operands &&
                !origin->callee_entry && !origin->operand_inputs && !origin->stack_operands &&
                m==ZYDIS_MNEMONIC_BSWAP && item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                item.ins.operand_count_visible==1 && (op.size==32 || op.size==64) &&
                op.actions==ZYDIS_OPERAND_ACTION_READWRITE && root!=ZYDIS_REGISTER_RSP &&
                std::uint64_t(previous)+item.ins.length==use) {
                const unsigned byte=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0;
                if (register_part(op.reg.value,8,byte)!=wanted) return out;
                const auto low=op.size-8-8*byte;
                auto younger=previous;
                for (unsigned i=pos, budget=4; i && budget; --budget) {
                    const auto ip=history[--i];
                    Instruction load;
                    if (!decoder.read(image,ip,load) || std::uint64_t(ip)+load.ins.length!=younger ||
                        opaque(load.ins) || load.ins.meta.category==ZYDIS_CATEGORY_CALL ||
                        load.ins.meta.category==ZYDIS_CATEGORY_RET ||
                        load.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                        load.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
                    younger=ip;
                    unsigned writers=0;
                    for (unsigned k=0;k<load.ins.operand_count;++k)
                        writers+=writes(load.op[k],root);
                    if (!writers) continue;
                    const auto &dst=load.op[0],&src=load.op[1];
                    if (writers==1 && load.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                        load.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                        load.ins.operand_count==2 && load.ins.operand_count_visible==2 &&
                        load.ins.address_width==64 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        dst.reg.value==op.reg.value && dst.size==op.size &&
                        dst.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==op.size &&
                        src.actions==ZYDIS_OPERAND_ACTION_READ && src.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                        (src.mem.segment==ZYDIS_REGISTER_DS || src.mem.segment==ZYDIS_REGISTER_SS)) {
                        // Point at the one original load, not at a new
                        // byte read using a potentially newer address.
                        append_input(out,{ip,decoder.format(load,image.pe.image_base+ip)+
                            " ; source bits "+std::to_string(low)+".."+std::to_string(low+7)+
                            " of this m"+std::to_string(src.size)+" load"},limit);
                    }
                    break;
                }
                return out;
            }
            if (full_result && item.ins.operand_count_visible==1 &&
                (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_NEG ||
                 m==ZYDIS_MNEMONIC_NOT || m==ZYDIS_MNEMONIC_BSWAP)) {
                wanted=op.reg.value;
                break;
            }
            const bool covers_slice=full_result || (!n && width<op.size);
            if (origin && origin->expand_returns && covers_slice && root!=ZYDIS_REGISTER_RSP &&
                item.ins.operand_count_visible==2 && item.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && (op.size==16 || op.size==32 || op.size==64) &&
                (m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BTR || m==ZYDIS_MNEMONIC_BTC)) {
                const auto bit=static_cast<unsigned>(item.op[1].imm.value.u)&(op.size-1);
                const auto low=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 8u : 0u;
                if (m!=ZYDIS_MNEMONIC_BTC && bit>=low && bit<low+width) {
                    // Do not blame an overwritten bit on the old value.
                    // Continue only if the same backward pass can prove
                    // all other high bits zero and only the low dword live.
                    if (width!=64 || op.size!=64 || bit<32) return out;
                    const auto slice=register_part(op.reg.value,32);
                    if (slice==ZYDIS_REGISTER_NONE) return out;
                    wanted=slice;
                    need_dword_definition=true;
                } else if (width==64 && op.size==32) {
                    wanted=op.reg.value;
                }
                break;
            }
            const bool arithmetic=covers_slice && item.ins.operand_count_visible==2 && (carry || binary_update(m));
            const bool shift=covers_slice && item.ins.operand_count_visible==2 && shift_or_rotate(m);
            if ((arithmetic || shift) && item.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                const auto mask=op.size==64 ? UINT64_MAX : (UINT64_C(1)<<op.size)-1;
                const auto value=item.op[1].imm.value.u & mask;
                // SHL clears [0,count). A definition of a narrower
                // slice can therefore be independent of the old register,
                // even though the rest of the destination is still live.
                // Require an entry-rooted history for the current definition,
                // both for a direct slice and for a nested operand query.
                if (m==ZYDIS_MNEMONIC_SHL && width<op.size && history.front()==begin && previous<use) {
                    const unsigned end=width+(wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 8u : 0u);
                    const auto count=shift_count(item).masked;
                    if (end<=count && count<op.size) {
                        if (const auto fn=image.function_range(use); fn && fn->first==begin && previous>=begin) {
                            out.lines.back().text+=" ("+std::string(ZydisRegisterGetString(wanted))+" zeroed)";
                            return out;
                        }
                    }
                }
                if ((m==ZYDIS_MNEMONIC_AND && !value) || (m==ZYDIS_MNEMONIC_OR && value==mask) ||
                    ((m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR) && (value & (op.size==64 ? 63 : 31))>=op.size))
                    return out;
                wanted=op.reg.value;
                break;
            }
            if (arithmetic && item.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                const auto &src=item.op[1];
                if (!nback && origin && origin->rhs_address && wanted==ZYDIS_REGISTER_RAX && src.size==64 &&
                    LeafReads::index(src.mem.base)!=LeafReads::invalid && src.mem.base==parent(src.mem.base) &&
                    src.mem.segment==ZYDIS_REGISTER_DS && src.mem.index==ZYDIS_REGISTER_NONE &&
                    item.ins.address_width==64 && std::uint64_t(previous)+item.ins.length==use)
                    rhs={src.mem.base,previous,previous};
                if (stack_address_operand(item,src)) {
                    const auto slot=slot_at(pos,item,src);
                    if (slot!=Frame::unknown && stack->before[pos].entry_coordinates &&
                        (reaches_entry || (origin && origin->stack_operands))) {
                        const auto arg=stack->argument_slot(slot,src.size);
                        if (arg && reaches_entry) {
                            const auto def=stack->find(pos,slot,src.size,true);
                            out.lines.back().text+=StackHistory::argument_text(image,begin,arg,slot,def.argument!=0);
                            if (!def.argument && out.scope.find("stack value unresolved")==out.scope.npos) out.scope+="; stack value unresolved";
                        } else if (origin && origin->stack_operands && StackHistory::incoming_slot(slot,src.size)) {
                            const auto def=stack->find(pos,slot,src.size,false);
                            if (def.reached_start) {
                                const OriginScan::StackInput input{slot,src.size};
                                auto &operands=*origin->stack_operands;
                                if (std::find(operands.begin(),operands.end(),input)==operands.end()) operands.push_back(input);
                            } else if (origin->operand_inputs) {
                                stack_operand_input(out,decoder,image,begin,history,pos,reaches_entry,limit,*stack,
                                                    {"stack input",previous,ZYDIS_REGISTER_NONE,{slot,src.size},false},slot,def,origin);
                            } else origin->uncertain=true;
                        }
                    }
                }
                // The memory operand is in the instruction. Continue along the
                // previous destination, including a chain of arithmetic updates.
                wanted=op.reg.value;
                break;
            }
            if ((arithmetic || shift) && item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (op.reg.value==item.op[1].reg.value) {
                    if (m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR) return out;
                    wanted=op.reg.value;
                    break;
                }
                if (!origin || origin->expand_operands) {
                    auto lhs=op.reg.value,rhs=item.op[1].reg.value;
                    const bool high=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH;
                    // Each output bit of these operations uses only the
                    // matching input bits. Keep the wider instruction row,
                    // but don't turn a low-lane Origin into two full-register
                    // requests. Other operations keep the old demand.
                    if (!n && width<op.size && !high && reaches_entry &&
                        origin && origin->expand_returns && !origin->first_write_only &&
                        !origin->callee_entry && !origin->operand_inputs &&
                        (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR) &&
                        item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                        op.actions==ZYDIS_OPERAND_ACTION_READWRITE && item.op[1].actions==ZYDIS_OPERAND_ACTION_READ &&
                        op.size==item.op[1].size) {
                        const auto a=register_part(lhs,width),b=register_part(rhs,width);
                        if (a==wanted && b!=ZYDIS_REGISTER_NONE) {lhs=a;rhs=b;}
                    }
                    const auto next=std::uint64_t(previous)+item.ins.length;
                    auto *join=origin && !nback && !n && !shift && width==op.size &&
                        (width==32 || width==64) && item.op[1].size==width && next==use &&
                        current.ins.meta.category==ZYDIS_CATEGORY_CALL &&
                        current.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                        current.ins.raw.imm[0].is_relative && !call_to_next(current.ins) &&
                        op.actions==ZYDIS_OPERAND_ACTION_READWRITE && item.op[1].actions==ZYDIS_OPERAND_ACTION_READ
                        ? origin->operand_join : nullptr;
                    operand_sources(out,image,begin,previous,history.first(pos),reaches_entry,limit,origin,
                                    lhs,shift ? "value: " : "lhs: ",rhs,shift ? "count: " : "rhs: ",join);
                } else origin->uncertain=true;
                return out;
            }
            // Three-operand IMUL reads the explicit source and immediate. The
            // previous destination is independent unless it is also the source.
            const bool product=full_result && m==ZYDIS_MNEMONIC_IMUL && item.ins.operand_count_visible==3 &&
                               item.op[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
            if (product && !item.op[2].imm.value.u) return out;
            if (!product && (n || item.ins.operand_count_visible!=2 ||
                (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
                 m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_LEA))) return out;
            const auto &src=item.op[1];
            const auto bits=std::min<unsigned>({width,op.size,src.size});
            unsigned byte=(op.size>8 && wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH) ? 1 : 0;
            if (byte && src.size==8) {
                if (m==ZYDIS_MNEMONIC_MOVZX) {out.lines.back().text+=" (zero-extended bits)"; return out;}
                if (m==ZYDIS_MNEMONIC_MOVSX) byte=0;
            }
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                // Use the version of RSP that the original MOV actually
                // captured, not RSP at the later CALL. Keep the old stack
                // operations visible in the backward trace.
                if (origin && origin->allow_unambiguous_local_sources && origin->expand_returns &&
                    !origin->callee_entry && !origin->first_write_only && !origin->operand_inputs &&
                    !origin->stack_operands && !origin->return_path && out.lines.size()==1 &&
                    current.ins.meta.category==ZYDIS_CATEGORY_CALL &&
                    current.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                    current.ins.raw.imm[0].is_relative && !call_to_next(current.ins) &&
                    image.is_elf() && sysv_function(image,begin) && reaches_entry && pos && pos<=16 &&
                    m==ZYDIS_MNEMONIC_MOV && item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                    src.reg.value==ZYDIS_REGISTER_RSP && bits==64 && width==64 && !byte &&
                    op.reg.value!=ZYDIS_REGISTER_RSP && op.reg.value!=ZYDIS_REGISTER_RBP &&
                    op.actions==ZYDIS_OPERAND_ACTION_WRITE && src.actions==ZYDIS_OPERAND_ACTION_READ) {
                    // A small caller replay may reuse the existing
                    // bounded return/footprint check for one exact call.
                    // Only carry its frame coordinate, never stored values.
                    static constexpr std::array args{ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                                     ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
                    StackHistory::State state;
                    std::optional<std::uint32_t> call;
                    std::int64_t call_sp=Frame::unknown;
                    for (unsigned i=0;i<pos;++i) {
                        const auto before=state.frame;
                        const auto ip=history[i];
                        const bool same_slot=std::any_of(args.begin(),args.end(),[&](auto reg) {
                            return state.regs.get(before,reg).slot()==before.sp;
                        });
                        StackHistory::advance(decoder,image,ip,state,false,false);
                        if (state.frame.entry_coordinates && state.frame.sp!=Frame::unknown) continue;
                        if (call || !i || before.sp>=0 || before.sp==Frame::unknown ||
                            std::find(args.begin(),args.end(),op.reg.value)==args.end() || !same_slot) break;
                        Instruction call_op;
                        if (!decoder.read(image,ip,call_op) || call_op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL)
                            break;
                        CallSite site(history.first(i),ip,true);
                        site.balance_frame=true;
                        CallWalk walk;
                        walk.remaining=24;
                        if (call_effect(decoder,image,ip,call_op.ins,ZYDIS_REGISTER_RSP,0,&site,&walk)
                            !=CallEffect::Preserved || !site.returned) break;
                        call=ip;
                        call_sp=before.sp;
                        state.frame=before;
                        state.frame.bp=Frame::unknown;
                    }
                    const auto sp=state.frame.sp;
                    if (call && sp!=call_sp) state.frame.entry_coordinates=false;
                    if (call && state.frame.entry_coordinates && sp!=Frame::unknown) {
                        preserved_rsp_call=call;
                    }
                    if (state.frame.entry_coordinates && sp!=Frame::unknown && sp) {
                        out.lines.back().text+=" ; entry rsp"+std::string(sp<0 ? "-" : "+")+
                            std::to_string(sp<0 ? -sp : sp);
                        if (preserved_rsp_call)
                            out.lines.back().text+=" ; verified return from call@+0x"+hex_rva(*preserved_rsp_call);
                        proved_rsp_copy=true;
                    }
                }
                const auto part=register_part(src.reg.value,bits,byte);
                if (part==ZYDIS_REGISTER_NONE) return out;
                wanted=part;
                break;
            }
            const bool address=m==ZYDIS_MNEMONIC_LEA;
            if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || item.ins.address_width!=64 ||
                (!address && (src.mem.type!=ZYDIS_MEMOP_TYPE_MEM || src.mem.segment==ZYDIS_REGISTER_FS ||
                              src.mem.segment==ZYDIS_REGISTER_GS)) || !bits || bits%8) return out;
            const auto slot=slot_at(pos,item,src);
            if (slot!=Frame::unknown || (src.mem.index==ZYDIS_REGISTER_NONE &&
                (src.mem.base==ZYDIS_REGISTER_RSP || src.mem.base==ZYDIS_REGISTER_RBP))) {
                auto defer_load=[&] {
                    if (origin && !reaches_entry && !address && !product)
                        origin->stack_read=OriginScan::StackRead{static_cast<unsigned>(out.lines.size()-1),bits,byte};
                };
                if (slot!=Frame::unknown) {
                    if (address) {
                        if (reaches_entry && stack->before[pos].entry_coordinates)
                            out.lines.back().text+=" ; entry rsp"+std::string(slot<0 ? "-" : "+")+
                            std::to_string(slot<0 ? -slot : slot);
                        return out;
                    }
                    const auto start=slot+byte;
                    const bool literal_calls=literal_origin && !product && !next_is_base && !byte && bits==src.size;
                    const bool ymm_cover=origin && origin->allow_owned_stack_witness && !origin->callee_entry &&
                        !origin->first_write_only && !origin->operand_inputs && !origin->stack_operands &&
                        !product && !next_is_base && !byte && image.sysv_abi() &&
                        m==ZYDIS_MNEMONIC_MOV && bits==64 && width==64 && src.size==64 &&
                        src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
                        src.mem.segment==ZYDIS_REGISTER_SS && stack->before[pos].sp!=Frame::unknown;
                    const bool xmm_cover=ymm_cover && origin->allow_unambiguous_local_sources &&
                        origin->expand_returns && reaches_entry && image.is_elf() && !image.go_code(begin) &&
                        stack->before[pos].entry_coordinates && !stack->before[pos].assumes_call_frame &&
                        !n && item.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                        item.ins.operand_count==2 && item.ins.operand_count_visible==2 &&
                        !(item.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) &&
                        op.size==64 && op.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        src.actions==ZYDIS_OPERAND_ACTION_READ;
                    const auto def=stack->find(pos,start,bits,reaches_entry && stack->before[pos].entry_coordinates,
                                               literal_calls,ymm_cover,xmm_cover);
                    if (def.index<0 && def.untyped_cover<0 && !def.literal.bytes && !def.reached_start &&
                        origin && origin->allow_unambiguous_local_sources && reaches_entry &&
                        !origin->callee_entry && !origin->operand_inputs && !origin->stack_operands &&
                        !origin->first_write_only && !product && !next_is_base && !byte &&
                        (m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVZX) &&
                        !n && item.ins.operand_count==2 && op.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        (!item.ins.raw.prefix_count || (item.ins.raw.prefix_count==1 &&
                         (item.ins.raw.prefixes[0].value&0xf0)==0x40)) &&
                        bits==16 && src.size==16 && src.actions==ZYDIS_OPERAND_ACTION_READ &&
                        src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
                        src.mem.segment==ZYDIS_REGISTER_SS && (width==32 || width==64) &&
                        (op.size==32 || op.size==64) && out.lines.size()+2<=limit) {
                        std::array<Instruction,2> stores;
                        if (const auto word=stack->split_word(decoder,image,history,pos,start,stores)) {
                            std::uint64_t value=*word;
                            if (m==ZYDIS_MNEMONIC_MOVSX && (value&0x8000)) value|=UINT64_MAX<<16;
                            if (op.size==32 || width==32) value&=UINT32_MAX;
                            out.lines.back().text+=" ; m16=0x"+hex_rva(*word)+
                                "; "+ZydisRegisterGetString(wanted)+"=0x"+hex_rva(value);
                            for (unsigned i=0;i<2;++i) {
                                const auto ip=history[pos-1-i];
                                evidence(ip,"stack store: "+decoder.format(stores[i],image.pe.image_base+ip));
                            }
                            return out;
                        }
                    }
                    if (def.untyped_cover>=0) {
                        const auto index=static_cast<unsigned>(def.untyped_cover);
                        const auto ip=history[index];
                        Instruction store;
                        if (decoder.read(image,ip,store) && store.ins.address_width==64 &&
                            store.ins.operand_count==2 && store.ins.operand_count_visible==2) {
                            const auto &dst=store.op[0], &value=store.op[1];
                            const auto lane=start-stack->writes[index].address;
                            const bool ymm=store.ins.mnemonic==ZYDIS_MNEMONIC_VMOVDQA &&
                                store.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX &&
                                value.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                value.reg.value>=ZYDIS_REGISTER_YMM0 && value.reg.value<=ZYDIS_REGISTER_YMM15 &&
                                dst.size==256 && value.size==256 && lane>=0 && lane<=24 && lane%8==0;
                            // A 64-bit reload uses the indicated half of this original
                            // stack store, not the current value of its XMM register.
                            const bool xmm=xmm_cover && store.ins.mnemonic==ZYDIS_MNEMONIC_MOVAPS &&
                                store.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                                !(store.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) &&
                                value.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                value.reg.value>=ZYDIS_REGISTER_XMM0 && value.reg.value<=ZYDIS_REGISTER_XMM15 &&
                                dst.size==128 && value.size==128 && (lane==0 || lane==8);
                            if ((ymm || xmm) && dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                                dst.actions==ZYDIS_OPERAND_ACTION_WRITE && dst.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                                dst.mem.base==ZYDIS_REGISTER_RSP && dst.mem.index==ZYDIS_REGISTER_NONE &&
                                dst.mem.segment==ZYDIS_REGISTER_SS && value.actions==ZYDIS_OPERAND_ACTION_READ) {
                                if (out.lines.size()==limit) {out.limited=true; return out;}
                                const auto low=std::to_string(lane*8), high=std::to_string(lane*8+63);
                                evidence(ip,"stack store: "+decoder.format(store,image.pe.image_base+ip)+
                                    " ; value: "+ZydisRegisterGetString(value.reg.value)+"["+low+".."+high+"]");
                                return out;
                            }
                        }
                    }
                    if (def.literal.bytes) {
                        out.lines.back().text+=" ; loaded value=0x"+hex_rva(def.literal.value)+
                            " from callee store +0x"+hex_rva(def.literal.writer);
                        return out;
                    }
                    if (def.dual_call && dual_origin && bits==32 && width==32 && !product && !byte && !next_is_base) {
                        const auto &base=*def.dual_call;
                        if (const auto proof=closed_dual_stack_read(decoder,image,history[base.index],base,item,start)) {
                            out.lines.back().text+=" ; loaded value=u32(load@+0x"+hex_rva(proof->read)+
                                "[image+0x"+hex_rva(proof->source)+"]) from callee store +0x"+hex_rva(proof->write);
                            return out;
                        }
                        if ((wanted==ZYDIS_REGISTER_ECX || wanted==ZYDIS_REGISTER_R8D) &&
                            current.ins.mnemonic==ZYDIS_MNEMONIC_CALL && current.ins.length==5 &&
                            current.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                            current.ins.raw.imm[0].is_relative && !call_to_next(current.ins)) {
                            const auto call=history[base.index];
                            if (const auto proof=closed_frame_word(decoder,image,call,base,item,start)) {
                                out.lines.back().text+=" ; loaded value="+frame_word_text(proof->word,call)+
                                    " from callee store +0x"+hex_rva(proof->writer);
                                return out;
                            }
                        }
                    }
                    if (def.dynamic_call && bits==16 && dynamic_origin) {
                        const auto &base=*def.dynamic_call;
                        if (const auto proof=closed_stack_value(decoder,image,history[base.index],base,item,start)) {
                            const auto value="u16(load@+0x"+hex_rva(proof->read)+"["+
                                ZydisRegisterGetString(proof->input)+"+"+std::to_string(proof->offset)+"])";
                            out.lines.back().text+=" ; loaded value="+
                                (proof->swapped ? "bswap16("+value+")" : value)+
                                " from callee store +0x"+hex_rva(proof->write);
                            return out;
                        }
                    }
                    if (def.index>=0) {
                        wanted=store_source(def.index,start,bits);
                        if (wanted==ZYDIS_REGISTER_NONE) return out;
                        nback=seen-1-def.index;
                        break;
                    }
                    if (def.argument) {
                        out.lines.back().text+=StackHistory::argument_text(image,begin,def.argument,start,true);
                        return out;
                    }
                    if (reaches_entry && stack->before[pos].entry_coordinates) {
                        if (const auto arg=stack->argument_slot(start,bits))
                            out.lines.back().text+=StackHistory::argument_text(image,begin,arg,start,false);
                    }
                    if (origin) {
                        if (origin->stack_operands && def.reached_start && !reaches_entry &&
                            stack->before[pos].entry_coordinates && StackHistory::incoming_slot(start,bits)) {
                            origin->entry_stack=OriginScan::StackInput{start,bits};
                            return out;
                        }
                        origin->uncertain=true;
                        origin->needs_stack_path|=def.reached_start && !reaches_entry;
                        // The exact first unresolved write of this demand
                        // may be a direct call with an existing literal receipt.
                        // A partial overlap is not such a barrier.
                        bool call_candidate=false;
                        if (!reaches_entry && origin->allow_unambiguous_local_sources && origin->expand_returns &&
                            !origin->first_write_only &&
                            !origin->callee_entry && !origin->operand_inputs && !origin->stack_operands &&
                            !address && !product && !next_is_base && !byte && width==64 && bits==64 &&
                            src.size==64 && m==ZYDIS_MNEMONIC_MOV && image.is_elf() && image.sysv_abi() &&
                            src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
                            src.mem.segment==ZYDIS_REGISTER_SS && def.unknown_write>=0 &&
                            pos-static_cast<unsigned>(def.unknown_write)<=8) {
                            Instruction call;
                            call_candidate=decoder.read(image,history[def.unknown_write],call) &&
                                call.ins.mnemonic==ZYDIS_MNEMONIC_CALL && call.ins.length==5 &&
                                call.ins.raw.imm[0].is_relative;
                        }
                        if (def.reached_start || call_candidate) defer_load();
                        if (call_candidate && !def.reached_start && origin->stack_read) {
                            origin->stack_read->only_callee_literal=true;
                            origin->stack_read->literal_call=history[def.unknown_write];
                        }
                    }
                    out.scope+="; stack value unresolved";
                    return out;
                }
                if (src.mem.base==ZYDIS_REGISTER_RSP) {
                    if (address) {out.scope+="; address relative to local rsp"; return out;}
                    if (!tried_local_rsp && path && reaches_entry && origin && origin->expand_returns &&
                        !origin->callee_entry && !origin->operand_inputs && !origin->stack_operands &&
                        !origin->first_write_only && !next_is_base && image.sysv_abi() &&
                        m==ZYDIS_MNEMONIC_MOV && src.mem.segment==ZYDIS_REGISTER_SS &&
                        (width==32 || width==64) && width==op.size && width==src.size && !byte) {
                        tried_local_rsp=true;
                        Instruction store;
                        if (const auto previous_store=local_frame_store(pos,src,store)) {
                            const auto ip=history[*previous_store];
                            if (out.lines.size()==limit) {out.limited=true; return out;}
                            evidence(ip,"stack store: "+decoder.format(store,image.pe.image_base+ip));
                            out.scope+="; same local rsp, entry offset unresolved";
                            wanted=store.op[1].reg.value;
                            nback=seen-1-*previous_store;
                            break;
                        }
                    }
                    if (origin) origin->uncertain=true;
                    out.scope+="; stack frame unresolved";
                    return out;
                }
                if (!tried_local_rbp && path && reaches_entry && origin && origin->expand_returns &&
                    !origin->callee_entry && !origin->operand_inputs && !origin->stack_operands &&
                    !origin->first_write_only && !supplies_base && image.sysv_abi() &&
                    src.mem.base==ZYDIS_REGISTER_RBP && src.mem.segment==ZYDIS_REGISTER_SS &&
                    m==ZYDIS_MNEMONIC_MOV && (width==32 || width==64) &&
                    width==op.size && width==src.size && !byte) {
                    tried_local_rbp=true;
                    Instruction store;
                    if (const auto pos_store=local_frame_store(pos,src,store)) {
                        const auto ip=history[*pos_store];
                        local_frame.store=NativeLine{ip,"stack store: "+decoder.format(store,image.pe.image_base+ip)};
                        local_frame.source=local_store_source(*pos_store,src,store.op[1].reg.value);
                    }
                }
                if (origin && !reaches_entry) origin->needs_stack_path=true;
                defer_load();
            }
            if (src.mem.index!=ZYDIS_REGISTER_NONE) {
                if (src.mem.base==src.mem.index) {
                    wanted=src.mem.base;
                    next_is_base=true;
                    break;
                }
                if (!origin || origin->expand_operands)
                    operand_sources(out,image,begin,previous,history.first(pos),reaches_entry,limit,origin,
                                    src.mem.base,"base: ",src.mem.index,"index: ");
                else origin->uncertain=true;
                return out;
            }
            if (src.mem.base>=ZYDIS_REGISTER_RAX && src.mem.base<=ZYDIS_REGISTER_R15) {
                if (!address && !product && origin && origin->callee_entry && origin->stack_operands &&
                    src.mem.base!=ZYDIS_REGISTER_RSP && reads_incoming_pointer(decoder,image,history.first(pos),src.mem.base))
                    origin->pointer_load=OriginScan::PointerLoad{src.mem.base,src.mem.disp.value+byte,bits,supplies_base};
                next_is_base=true;
                wanted=src.mem.base;
                break;
            }
            return out;
        }
    }
    if (preserved_dword) return out;
    if (partial) {
        unresolved_complement();
        return out;
    }
    if (rotate_next) {
        unresolved_rotate();
        return out;
    }
    if (need_dword_definition) return out;
    if (byte_overlay || return_overlay_next) return out;
    if (reaches_entry) {
        const auto root=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,wanted);
        static constexpr std::array win{ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        static constexpr std::array sysv{ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                         ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        const auto args=image.sysv_abi() ? std::span<const ZydisRegister>(sysv) : std::span<const ZydisRegister>(win);
        const auto it=std::find(args.begin(),args.end(),root);
        const bool go=image.go_code(begin);
        if (it!=args.end() || go) {
            auto text="entry "+std::string(ZydisRegisterGetString(wanted));
            if (sysv_function(image,begin)) text+=" (SysV integer arg"+std::to_string(it-args.begin()+1)+")";
            else if (!go && !image.sysv_abi() && !image.vectorcall_entry(begin)) text+=" (Win64 arg"+std::to_string(it-args.begin()+1)+")";
            if (out.lines.empty()) out.lines.push_back({begin,text});
            else out.lines.back().text += (next_is_base ? " ; base: " : " ; ")+text;
            return out;
        }
    }
    if (proved_rsp_copy && wanted==ZYDIS_REGISTER_RSP) return out;
    if (origin) {
        origin->pending=ZydisRegisterGetString(wanted);
        origin->pending_base=next_is_base;
    }
    out.scope += "; earlier source unresolved";
    return out;
}
NativeAnswer local_query(const Image &image, NativeMode mode, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path, bool reaches_entry,OriginScan *origin) {
    LocalFrameWitness extra;
    auto out=local_query_body(image,mode,begin,use,reg,limit,path,reaches_entry,origin,extra);
    // Keep the existing frame proof ahead of supplemental value evidence.
    if (extra.store && out.error.empty() && !out.limited) {
        if (out.lines.size()<limit) out.scope+="; same local rbp, entry offset unresolved";
        append_input(out,std::move(*extra.store),limit);
        if (extra.source) append_input(out,std::move(*extra.source),limit);
    }
    return out;
}

} // namespace dfa::native
