#include "native_local.hpp"
#include "native_micro_ir.hpp"
#include "native_register_ssa.hpp"
#include "native_scalar_coverage.hpp"
#include "native_abi_inputs.hpp"
#include "native_runtime_contract.hpp"
#include "native_memory_ssa.hpp"
#include "native_abi.hpp"
#include "native_apx.hpp"
#include "native_branch.hpp"
#include "native_call_inputs.hpp"
#include "native_conditions.hpp"
#include "native_decode.hpp"
#include "native_elf.hpp"
#include "native_flow.hpp"
#include "native_function.hpp"
#include "native_integer.hpp"
#include "native_noreturn.hpp"
#include "native_pe_runtime.hpp"
#include "native_switch.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
extern "C" {
#include "Zydis.h"
}
#include <array>
#include <bit>
#include <charconv>
#include <cstring>
#include <list>
#include <queue>
#include <unordered_map>


namespace dfa::native {
// One externally proved exit. The view and its frozen function are
// borrowed only by the synchronous operand formatter for this CALL.
struct BoundReturn {
    const FunctionCode &code;
    std::span<const std::uint32_t> path;
    bool zero_extend_al=false;
};
struct OriginCache::Data {
    using Instruction=MicroInstruction;
    struct FrameEffect {
        enum Kind { Reset, Convention, Private, DropBase } kind=Reset;
        std::int64_t start=0,bytes=-1;
        RuntimeWrite runtime=RuntimeWrite::Unknown;
        bool all_below=false;
        std::uint32_t gap_start=0,gap_end=0;
        bool accepts_alias=false;
    };
    using Frames=AbiSummaryCache<FrameEffect,7>;
    std::unique_ptr<Frames> calls;
    struct Leaf {
        unsigned untouched=0;
        bool stores=false;
    };
    AbiSummaryCache<Leaf,5> leaves;
    MicroIR instructions;
};
OriginCache::OriginCache()=default;
OriginCache::~OriginCache()=default;
const MicroIR &OriginCache::micro_ir() {
    if (!data) data=std::make_unique_for_overwrite<Data>();
    return data->instructions;
}

namespace {
using Instruction=OriginCache::Data::Instruction;
struct Decoder {
    OriginCache::Data *cache=nullptr;
    const MicroIR *program=nullptr;
    const FunctionCode *leaf=nullptr;
    Decoder()=default;
    explicit Decoder(OriginCache *owner,const MicroIR *ir=nullptr,const FunctionCode *frozen=nullptr)
        : program(ir),leaf(frozen) {
        if (!owner) return;
        const auto &local=owner->micro_ir();
        cache=owner->data.get();
        if (!program) program=&local;
    }
    bool read(const Image &image, std::uint32_t ip, Instruction &out) const {
        if (leaf) {
            const auto p=leaf->ops.find(ip);
            if (p!=leaf->ops.end()) {
                const auto view=micro_op(image,*leaf,ip,p->second);
                if (!view) return false;
                out.ins=*view.ins;
                out.ins.operand_count=static_cast<ZyanU8>(view.operands.size());
                std::copy(view.operands.begin(),view.operands.end(),out.op);
                return true;
            }
        }
        if (!program) {
            const auto bytes=image.at(ip,true);
            return !bytes.empty() && intel_decoder().read_data_selected(bytes,out.ins,out.op);
        }
        const auto selected=program->read(image,ip);
        if (!selected) return false;
        out.assign(*selected.decoded);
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
// No ZydisRegister number in the bundled decoder denotes R16..R31.
// Keep this query slice separate even when crossing a register copy.
struct ExtendedPart {
    unsigned id=0,bits=0;
    explicit operator bool() const { return bits!=0; }
};
ExtendedPart extended_part(std::string_view name) {
    if ((name.size()!=3 && name.size()!=4) || name.front()!='r') return {};
    unsigned id=0;
    const auto end=name.data()+3;
    if (std::from_chars(name.data()+1,end,id).ptr!=end || id<16 || id>=32) return {};
    const unsigned bits=name.size()==3 ? 64 : name[3]=='d' ? 32 : name[3]=='w' ? 16 : name[3]=='b' ? 8 : 0;
    return {id,bits};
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

// Intel AVX10.2, table 8.1. Here ZF means ordered equality, and signed
// tests may distinguish less from unordered even on floating operands.
std::string_view enhanced_predicate(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_JZ: return "equal";
    case ZYDIS_MNEMONIC_JNZ: return "less, greater or unordered";
    case ZYDIS_MNEMONIC_JL: return "less";
    case ZYDIS_MNEMONIC_JNL: return "greater, equal or unordered";
    case ZYDIS_MNEMONIC_JLE: return "less or equal";
    case ZYDIS_MNEMONIC_JNLE: return "greater or unordered";
    case ZYDIS_MNEMONIC_JB: return "less or unordered";
    case ZYDIS_MNEMONIC_JNB: return "greater or equal";
    case ZYDIS_MNEMONIC_JBE: case ZYDIS_MNEMONIC_JO: return "less, equal or unordered";
    case ZYDIS_MNEMONIC_JNBE: case ZYDIS_MNEMONIC_JNO: return "greater";
    case ZYDIS_MNEMONIC_JS: return "equal or unordered";
    case ZYDIS_MNEMONIC_JNS: return "less or greater";
    case ZYDIS_MNEMONIC_JP: return "unordered";
    case ZYDIS_MNEMONIC_JNP: return "ordered";
    default: return {};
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
using micro::shift_or_rotate;
using micro::carry_rotate;
using micro::funnel_shift;
using micro::shift_count;
using micro::ShiftWrite;
using micro::shift_write;
using micro::opaque;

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
    StackEpoch epoch=0;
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
    // Allocate high slots only when a real assignment supplies a known
    // offset or number. Ordinary histories keep the same 16-value array.
    std::vector<StackValue> extended;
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
    StackValue physical(const Frame &frame,unsigned id) const {
        if (id<16) return get(frame,static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id));
        return id<32 && !extended.empty() ? extended[id-16] : StackValue{};
    }
    void assign(unsigned id,StackValue value) {
        if (id<16) {values[id]=value;return;}
        if (extended.empty()) {
            if (value.kind==StackValue::Unknown) return;
            extended.resize(16);
        }
        extended[id-16]=value;
    }
    StackValue address(const Frame &frame,const ApxAddress &mem) const {
        const auto base=physical(frame,mem.base);
        if (base.kind==StackValue::Unknown) return {};
        auto delta=mem.displacement;
        if (mem.index<32) {
            const auto index=physical(frame,mem.index);
            if (index.kind!=StackValue::Number || index.low!=index.high) return {};
            delta+=index.low*mem.scale;
        }
        const auto result=base.shifted(delta);
        if (result.kind==StackValue::Number && (result.low<0 || result.high>UINT32_MAX)) return {};
        return result;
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
            if (dst.reg.value==ZYDIS_REGISTER_RSP && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto amount=get(frame,src.reg.value);
                if (amount.kind==StackValue::Number && amount.low==amount.high)
                    next=get(frame,dst.reg.value).shifted(op.ins.mnemonic==ZYDIS_MNEMONIC_ADD ? amount.low : -amount.low);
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
// One physical CALL owns the frozen instructions used by its effect,
// value and caller-alias queries. Never retain a caller's incoming state.
struct CalleeProjection {
    struct Frozen {
        std::pmr::monotonic_buffer_resource storage;
        FunctionCode code{&storage};
    };
    static constexpr unsigned allowance=65536;
    AbiBudget work{allowance};
    std::unique_ptr<Frozen> view;
    bool requested=false,complete=false,cacheable=true;
    const FunctionCode *code() const {return view ? &view->code : nullptr;}
    const FunctionCode *read(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &call);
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
    bool returned=false,conditional=false,invalid_store=false;
    const BoundReturn *selected=nullptr;
    CalleeProjection projection;
    bool project=false;
    const FunctionCode *leaf() const {
        return selected ? &selected->code : projection.code();
    }
    std::span<const std::uint32_t> steps() const {
        return selected ? selected->path : std::span<const std::uint32_t>(path).first(ret+1);
    }
    CallSite(std::span<const std::uint32_t> prefix,std::uint32_t call,bool from_entry,bool known_frame=false)
        : caller(prefix),ip(call),reaches_entry(from_entry),frame_entry(from_entry || known_frame) {}
};
CallEffect call_effect(const Decoder &,const Image &,std::uint32_t,const ZydisDecodedInstruction &,ZydisRegister,
                       unsigned result_bytes=0,CallSite *site=nullptr,CallWalk *walk=nullptr,unsigned depth=0,
                       bool check_save=false);
bool fixed_data_write(const Image &,std::uint32_t,const Instruction &,const ZydisDecodedOperand &);
std::optional<OriginCache::Data::FrameEffect> closed_call_frame(const Decoder &,const Image &,CalleeProjection &,
        std::uint32_t ip,const ZydisDecodedInstruction &,const StackRegisters *caller=nullptr,std::int64_t caller_sp=0);
std::optional<OriginCache::Data::FrameEffect> bounded_stack_effect(const Decoder &,const Image &,std::uint32_t,
    const ZydisDecodedInstruction &,bool,const FunctionCode *);

bool fixed_memory_update(const ZydisDecodedInstruction &ins) {
    if (ins.meta.category==ZYDIS_CATEGORY_SETCC) return true;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_SBB:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_NOT:
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG:
    // These operations can modify only the explicit memory operand.
    // Neither an unknown count nor a mask proves that a store happened.
    case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
    case ZYDIS_MNEMONIC_SHLD: case ZYDIS_MNEMONIC_SHRD:
    case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR: case ZYDIS_MNEMONIC_RCL: case ZYDIS_MNEMONIC_RCR:
    case ZYDIS_MNEMONIC_FST: case ZYDIS_MNEMONIC_FSTP: case ZYDIS_MNEMONIC_FNSTCW:
    case ZYDIS_MNEMONIC_FIST: case ZYDIS_MNEMONIC_FISTP: case ZYDIS_MNEMONIC_FISTTP:
    case ZYDIS_MNEMONIC_EXTRACTPS: case ZYDIS_MNEMONIC_VEXTRACTPS:
    case ZYDIS_MNEMONIC_PEXTRB: case ZYDIS_MNEMONIC_PEXTRW: case ZYDIS_MNEMONIC_PEXTRD: case ZYDIS_MNEMONIC_PEXTRQ:
    case ZYDIS_MNEMONIC_VPEXTRB: case ZYDIS_MNEMONIC_VPEXTRW: case ZYDIS_MNEMONIC_VPEXTRD: case ZYDIS_MNEMONIC_VPEXTRQ:
    case ZYDIS_MNEMONIC_MOVHPD: case ZYDIS_MNEMONIC_MOVHPS: case ZYDIS_MNEMONIC_VMOVHPD: case ZYDIS_MNEMONIC_VMOVHPS:
    case ZYDIS_MNEMONIC_VMOVDQA32: case ZYDIS_MNEMONIC_VMOVDQA64:
    case ZYDIS_MNEMONIC_VMOVDQU8: case ZYDIS_MNEMONIC_VMOVDQU16: case ZYDIS_MNEMONIC_VMOVDQU32: case ZYDIS_MNEMONIC_VMOVDQU64:
    case ZYDIS_MNEMONIC_VMOVAPS: case ZYDIS_MNEMONIC_VMOVAPD: case ZYDIS_MNEMONIC_VMOVUPS: case ZYDIS_MNEMONIC_VMOVUPD:
    case ZYDIS_MNEMONIC_VMOVSS: case ZYDIS_MNEMONIC_VMOVSD:
    case ZYDIS_MNEMONIC_VMASKMOVPS: case ZYDIS_MNEMONIC_VMASKMOVPD:
    case ZYDIS_MNEMONIC_VPMASKMOVD: case ZYDIS_MNEMONIC_VPMASKMOVQ:
    case ZYDIS_MNEMONIC_KMOVB: case ZYDIS_MNEMONIC_KMOVW: case ZYDIS_MNEMONIC_KMOVD: case ZYDIS_MNEMONIC_KMOVQ:
    case ZYDIS_MNEMONIC_XCHG: case ZYDIS_MNEMONIC_XADD: case ZYDIS_MNEMONIC_CMPXCHG: return true;
    default: return false;
    }
}

// Zydis exposes an explicit K0 for an unmasked EVEX scalar store.
// Keep the actual source operand index. A conditional store through
// K1..K7 does not establish that any requested byte was written.
int stack_vector_source(const Instruction &op) {
    if (xmm_store_copy(op.ins,op.op)) return 1;
    if (op.ins.operand_count_visible==3 &&
        (op.ins.mnemonic==ZYDIS_MNEMONIC_VMOVSS || op.ins.mnemonic==ZYDIS_MNEMONIC_VMOVSD) &&
        op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.op[0].actions==ZYDIS_OPERAND_ACTION_WRITE &&
        op.op[1].encoding==ZYDIS_OPERAND_ENCODING_MASK && op.op[1].reg.value==ZYDIS_REGISTER_K0 &&
        op.op[2].type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(op.op[2].reg.value)>=0) return 2;
    return -1;
}
static bool second_return(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
    if (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        image.nonreturning_imports().setjmps.empty()) return false;
    std::optional<std::uint32_t> direct;
    if (ins.raw.imm[0].is_relative) {
        const auto at=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (at<0 || at>=image.pe.image_size) return false;
        direct=static_cast<std::uint32_t>(at);
    }
    return NoReturnCalls(image).returns_twice(ip,direct);
}
// Imported runtime declarations require a checked instruction and
// binding. Local symbols and calls through general registers carry no
// footprint, even if a display label matches a library routine.
static RuntimeWrite runtime_write(const Decoder &decoder,const Image &image,
        std::uint32_t ip,const Instruction &op,bool private_frame=false) {
    const auto &ins=op.ins;
    if (ins.operand_width!=64 || (ins.mnemonic!=ZYDIS_MNEMONIC_CALL && ins.mnemonic!=ZYDIS_MNEMONIC_JMP) ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible!=1 ||
        !image.readonly_section(ip,ins.length,true)) return RuntimeWrite::Unknown;
    const bool direct=ins.raw.imm[0].is_relative;
    auto target=ip;
    if (direct) {
        const auto at=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (at<0 || at>=image.pe.image_size) return RuntimeWrite::Unknown;
        target=static_cast<std::uint32_t>(at);
    }
    if (image.is_elf()) {
        if (private_frame || ins.mnemonic!=ZYDIS_MNEMONIC_CALL || image.go_code(ip) ||
            image.nonreturning_imports().libc.empty()) return RuntimeWrite::Unknown;
        const auto imported=sysv_runtime_import(image,target,direct,decoder.program,&op);
        if (!imported || !image.loader_unchanged(ip,ins.length) ||
            (direct && (!image.readonly_section(target,imported->length,true) ||
                        !image.loader_unchanged(target,imported->length)))) return RuntimeWrite::Unknown;
        return runtime_footprint(RuntimeProvider::SysVLibc,imported->name);
    }
    if (!image.import_directory.present || image.sysv_abi()) return RuntimeWrite::Unknown;
    const auto name=direct ? ordinary_import_thunk_name(image,target) :
                             ordinary_import_target_name(image,ip,ins,op.op[0]);
    const auto split=name.find('!');
    if (split==name.npos || image.go_code(ip)) return RuntimeWrite::Unknown;
    const auto dll=std::string_view(name).substr(0,split),symbol=std::string_view(name).substr(split+1);
    // Limit this extension to verified ABI frame checks. Scalar CRT
    // math and read-only assertion strings cannot designate output
    // buffers in the caller's private save area. This says nothing
    // about global effects, termination or a return-register value.
    if (private_frame) {
        const auto fixed=fixed_win64_import_inputs(name);
        bool numeric=fixed.vectors && fixed.count<=4;
        for (unsigned i=0;numeric && i<fixed.count;++i)
            if (!(fixed.vectors&(1u<<i)) && fixed.bits[i]!=32) numeric=false;
        if (fixed.resolved && (numeric || symbol=="_assert" || symbol=="_wassert"))
            return RuntimeWrite::Read;
    }
    const auto module=[&](std::string_view expected){return pe_module_is(dll,expected);};
    const bool crt=module("msvcrt.dll") || module("ucrtbase.dll") || module("ucrtbased.dll") ||
        module("api-ms-win-crt-string-l1-1-0.dll") || module("api-ms-win-crt-private-l1-1-0.dll");
    if (crt) return runtime_footprint(RuntimeProvider::WinCRT,symbol);
    if (module("vcruntime140.dll") || module("vcruntime140d.dll"))
        return runtime_footprint(RuntimeProvider::VCRuntime,symbol);
    return RuntimeWrite::Unknown;
}

std::string stack_bits(std::uint64_t value,unsigned bits);

// The same transfer computes frame coordinates and potential writes
// for a single path, a normal graph or a protected-call prefix.
struct StackTransfer {
    using Write=MemoryDef;
    struct State {
        Frame frame;
        StackRegisters regs;
        void restart(StackEpoch epoch) {
            *this={};
            frame.entry_coordinates=false;
            frame.epoch=epoch;
        }
        enum class Merge { Same, Changed, Incompatible };
        Merge merge(const State &other) {
            if (frame.sp!=other.frame.sp || frame.epoch!=other.frame.epoch ||
                frame.entry_coordinates!=other.frame.entry_coordinates) return Merge::Incompatible;
            bool changed=false;
            if (frame.bp!=Frame::unknown && frame.bp!=other.frame.bp) {
                frame.bp=Frame::unknown;
                changed=true;
            }
            if (other.frame.assumes_call_frame && !frame.assumes_call_frame) {
                frame.assumes_call_frame=true;
                changed=true;
            }
            const auto weaken=[&](auto &values,const auto &incoming) {
                for (unsigned r=0;r<values.size();++r) {
                    auto &v=values[r];
                    if (v.kind!=StackValue::Unknown && (r>=incoming.size() || v!=incoming[r])) {
                        v={};
                        changed=true;
                    }
                }
            };
            weaken(regs.values,other.regs.values);
            weaken(regs.extended,other.regs.extended);
            return changed ? Merge::Changed : Merge::Same;
        }
    };
    using FrameEffect=OriginCache::Data::FrameEffect;
    // Supply no caller history. The footprint includes nested return
    // addresses and is relative to RSP immediately before CALL.
    static FrameEffect inspect_call(const Decoder &outer,const Image &image,std::uint32_t ip,
                                    const Instruction &op,bool has_sp,bool has_bp,CalleeProjection &projection) {
        const auto &ins=op.ins;
        auto decoder=outer;
        if (has_sp) {
            if (const auto bound=closed_call_frame(decoder,image,projection,ip,ins)) return *bound;
            if (const auto *leaf=projection.code()) decoder.leaf=leaf;
        }
        CallWalk walk;
        CallSite site({},ip,false);
        if (call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_NONE,0,&site,&walk)==CallEffect::Preserved) {
            const bool drop=has_bp && call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_RBP)!=CallEffect::Preserved;
            return {drop ? FrameEffect::DropBase : FrameEffect::Private,site.low_sp-8,8-site.low_sp};
        }
        if (has_sp && ins.raw.imm[0].is_relative && !image.sysv_abi()) {
            const auto *frozen=projection.complete ? projection.code() : nullptr;
            if (const auto effect=bounded_stack_effect(decoder,image,ip,ins,has_bp,frozen)) return *effect;
        }
        if (has_sp) {
            const auto effect=runtime_write(decoder,image,ip,op);
            if (effect!=RuntimeWrite::Unknown) return {FrameEffect::Convention,0,-1,effect};
        }
        FrameEffect fallback;
        if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            call_effect(decoder,image,ip,ins,ZYDIS_REGISTER_RBP)!=CallEffect::Unproved)
            fallback.kind=FrameEffect::Convention;
        // An incoming address can only refine a closed projection. A
        // nested CALL or an unfinished edge stays opaque for every path.
        fallback.accepts_alias=projection.complete;
        return fallback;
    }
    static FrameEffect frame_effect(const Decoder &decoder,const Image &image,std::uint32_t ip,
                                    const Instruction &op,const Frame &frame,CalleeProjection &projection) {
        const bool has_sp=frame.sp!=Frame::unknown,has_bp=frame.bp!=Frame::unknown;
        if (!has_sp || !decoder.cache || ip==UINT32_MAX)
            return inspect_call(decoder,image,ip,op,has_sp,has_bp,projection);
        auto &memo=decoder.cache->calls;
        if (!memo) memo=std::make_unique<OriginCache::Data::Frames>();
        const AbiTarget key{ip,abi_at(image,ip).id};
        const auto initial=projection.work.remaining;
        // Restore the same allowance before any caller-specific retry,
        // even on a hit from a different physical predecessor.
        const auto mode=initial*2+unsigned(has_bp);
        if (const auto *saved=memo->find(key,mode,projection.work.remaining)) return *saved;
        const auto effect=inspect_call(decoder,image,ip,op,true,has_bp,projection);
        if (projection.cacheable && projection.work.remaining)
            memo->store(key,mode,initial-projection.work.remaining,effect);
        return effect;
    }
    // A call may use the return slot, everything below the caller RSP
    // (including the SysV red zone) and any home area. Model the gap
    // before a distinct verified output buffer in the caller's frame.
    static Write runtime_effect(State &state,RuntimeWrite kind,const AbiDescriptor &abi) {
        auto &[frame,regs]=state;
        frame.assumes_call_frame=true;
        if (abi.gprs.size()<3 || frame.sp==Frame::unknown) {
            regs={};
            frame.bp=Frame::unknown;
            return Write::barrier();
        }
        const auto dest=regs.values[abi.gprs[0]],value=regs.values[abi.gprs[1]],count=regs.values[abi.gprs[2]];
        const bool checked=kind==RuntimeWrite::CheckedCopy || kind==RuntimeWrite::CheckedFill;
        const auto capacity=checked && abi.gprs.size()>3 ? regs.values[abi.gprs[3]] : StackValue{};
        for (auto mask=abi.volatile_gpr;mask;mask&=mask-1) regs.values[std::countr_zero(mask)]={};
        regs.extended.clear();
        const auto reserved=abi.entry_stack();
        Write w{frame.sp-abi.word,reserved,-1};
        w.all_below=true;
        if (kind==RuntimeWrite::Read) return w;
        if (checked && (count.kind!=StackValue::Number || capacity.kind!=StackValue::Number ||
                        count.high>capacity.low)) return Write::barrier();
        regs.values[0]=dest;
        if (count.kind!=StackValue::Number) return Write::barrier();
        if (!count.high) return w;
        if (dest.kind!=StackValue::Offset) return Write::barrier();
        const bool wide=kind==RuntimeWrite::Wide || kind==RuntimeWrite::WideFill;
        const auto element=!wide ? 1 : abi.id==AbiId::SysV64 ? 4 : 2;
        const auto first=dest.low-w.address;
        const auto last=dest.high-w.address+count.high*element;
        if (last<=reserved) return w;
        w.bytes=last;
        if (first>=reserved && first<=UINT32_MAX) {
            w.gap_start=reserved;
            w.gap_end=static_cast<std::uint32_t>(first);
            if ((kind==RuntimeWrite::Fill || kind==RuntimeWrite::WideFill || kind==RuntimeWrite::CheckedFill) &&
                dest.low==dest.high && count.low==count.high && value.kind==StackValue::Number && value.low==value.high) {
                w.fill_width=static_cast<std::uint8_t>(element);
                w.checked_fill=checked;
                w.pattern=static_cast<std::uint32_t>(value.low);
            }
        }
        return w;
    }
    static Write extended_write(State &state,const ApxWrites &effects,std::int64_t *operand_slot,bool vector_stores) {
        auto &[frame,regs]=state;
        const auto &move=effects.move;
        const auto address=regs.address(frame,effects.address);
        const auto slot=address.slot();
        if (operand_slot) *operand_slot=slot;
        StackValue value;
        if (effects.zero_result && (effects.bits>=32 || effects.zero_upper)) value={StackValue::Number};
        else if (effects.address.lea64) value=address;
        else if (move.bits==64 && move.source<32) value=regs.physical(frame,move.source);
        else if (move.bits>=32 && move.immediate && *move.immediate<=UINT32_MAX) {
            const auto n=std::int64_t(*move.immediate);
            value={StackValue::Number,n,n};
        }
        for (auto mask=effects.gprs;mask;mask&=mask-1) regs.assign(std::countr_zero(mask),value);
        if (effects.writes(5)) frame.bp=value.slot();
        if (effects.stack_adjust && frame.sp!=Frame::unknown) {
            // Keep a pair as one write. Select its source only once the
            // requested byte range is known, without crossing the slots.
            frame.sp+=effects.stack_adjust;
            return effects.stack_adjust<0 ? Write{frame.sp,-effects.stack_adjust,0} : Write{};
        }
        if (effects.writes(4)) {
            const auto old=frame.sp;
            frame.sp=value.slot();
            if (old==Frame::unknown || frame.sp==Frame::unknown) return {0,-1};
            if (frame.sp<old) return {frame.sp,old-frame.sp,-1};
            return {};
        }
        if (!effects.memory) return {};
        if (slot==Frame::unknown) return {0,-1};
        if (move.vector<32) {
            Write write{slot,move.bits/8,vector_stores ? 1 : -1};
            write.vector_source=1;
            return write;
        }
        if (!move.immediate && move.source>=32)
            return effects.memory_bytes ? Write{slot,effects.memory_bytes,-1} : Write{0,-1};
        return {slot,move.bits/8,1};
    }
    // Advance one instruction in path-entry coordinates. The same transfer
    // handles caller arguments, frame aliases and the ordinary store history.
    static Write advance(const Decoder &decoder,const Image &image,std::uint32_t ip,State &state,
                         bool allow_abi,bool vector_stores,std::int64_t *operand_slot=nullptr,bool verified_calls=false,
                         bool *split_barrier=nullptr) {
        auto &[frame,regs]=state;
        Write w;
        Instruction op;
        if (decoder.read(image,ip,op)) {
            if (split_barrier) *split_barrier=op.ins.meta.category==ZYDIS_CATEGORY_CALL;
            if (!opaque(op.ins)) return apply(decoder,image,ip,op,state,allow_abi,vector_stores,operand_slot,verified_calls);
        } else {
            ApxWrites effects;
            if (decode_apx_data(image.at(ip,true),0,nullptr,&effects).length)
                return extended_write(state,effects,operand_slot,vector_stores);
            if (split_barrier) *split_barrier=true;
        }
        frame={Frame::unknown,Frame::unknown,false}; regs={}; w.bytes=-1; return w;
    }
    static Write apply(const Decoder &decoder,const Image &image,std::uint32_t ip,const Instruction &op,State &state,
                       bool allow_abi,bool vector_stores,std::int64_t *operand_slot,bool verified_calls) {
        auto &[frame,regs]=state;
        Write w;
        const auto m=op.ins.mnemonic;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (call_to_next(op.ins)) {
                if (frame.sp==Frame::unknown) w.bytes=-1;
                else {frame.sp-=8; w={frame.sp,8,-1};}
                return w;
            }
            // longjmp restores a control context, not a snapshot of
            // memory. Even a stack slot private to this function may
            // have been assigned since the first return from setjmp.
            if (second_return(image,ip,op.ins)) {
                regs={};
                frame.bp=Frame::unknown;
                return {0,-1};
            }
            // A concrete allocation size may survive a Win64 page probe.
            // Require the actual incoming value and verify the entire helper.
            // A similar-looking ordinary call kills the value as usual.
            if (allow_abi && !verified_calls && !image.sysv_abi() && op.ins.raw.imm[0].is_relative &&
                op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && op.ins.operand_width==64 &&
                !image.go_code(ip) && regs.values[0].kind==StackValue::Number &&
                regs.values[0].low==regs.values[0].high && regs.values[0].low>0) {
                const auto target=std::int64_t(ip)+op.ins.length+op.ins.raw.imm[0].value.s;
                bool saves_only=false;
                if (target>=0 && target<image.pe.image_size &&
                    verified_probe_body(image,static_cast<std::uint32_t>(target),&saves_only)) {
                    const auto amount=regs.values[0];
                    regs={};
                    regs.values[0]=amount;
                    if (saves_only && frame.sp!=Frame::unknown) return {frame.sp-24,24,-1};
                    return {0,-1};
                }
            }
            if (verified_calls) {regs={}; frame.bp=Frame::unknown; return w;}
            CalleeProjection projection;
            auto effect=allow_abi ? frame_effect(decoder,image,ip,op,frame,projection) : FrameEffect{};
            if (effect.runtime!=RuntimeWrite::Unknown) return runtime_effect(state,effect.runtime,abi_at(image,ip));
            // The cached summary cannot depend on incoming aliases. Retry
            // an opaque footprint with this path's actual frame pointers.
            // A different predecessor must start with its own values.
            if (effect.accepts_alias && frame.sp!=Frame::unknown &&
                std::ranges::any_of(abi_at(image,ip).gprs,[&](auto id){return regs.values[id].slot()!=Frame::unknown;})) {
                if (const auto exact=closed_call_frame(decoder,image,projection,ip,op.ins,&regs,frame.sp)) effect=*exact;
            }
            regs={};
            if (effect.bytes>0) {
                if (frame.sp!=Frame::unknown) w={frame.sp+effect.start,effect.bytes,-1};
                else w.bytes=-1;
                if (effect.kind==FrameEffect::DropBase) frame.bp=Frame::unknown;
                w.all_below=effect.all_below;
                w.gap_start=effect.gap_start;
                w.gap_end=effect.gap_end;
                if (effect.kind==FrameEffect::Convention || w.all_below) frame.assumes_call_frame=true;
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
                const int src=m==ZYDIS_MNEMONIC_MOV ? 1 : stack_vector_source(op);
                const bool copy=src>=0;
                // A register-indexed bit string or scatter can write
                // beyond the nominal operand. Keep the full alias barrier.
                if ((!copy && !fixed_memory_update(op.ins)) || n!=mem || !v.size || v.size%8 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM)
                    w.bytes=-1;
                else if (address.kind!=StackValue::Offset) {
                    if (!fixed_data_write(image,ip,op,v)) w.bytes=-1;
                } else if (w.bytes) w.bytes=-1;
                else {
                    const bool source=copy && address.low==address.high &&
                        n==0 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) && op.ins.operand_count_visible==src+1;
                    w={address.low,address.high-address.low+v.size/8,source && (m==ZYDIS_MNEMONIC_MOV || vector_stores) ? src : -1};
                    if (source && m!=ZYDIS_MNEMONIC_MOV) w.vector_source=static_cast<std::uint8_t>(src);
                    w.vector_slice=copy && xmm_full_copy(op.ins) && address.low==address.high &&
                        n==0 && v.size==128 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                        op.ins.operand_count_visible==2 && op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        op.op[1].size==128 && xmm_id(op.op[1].reg.value)>=0;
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
};

// One prefix transfer serves ordinary paths, incremental graph lookups
// and the bounded near-use fallback. Only concrete stack effects and
// coordinate changes survive. A long register-only run costs one row.
struct StackPrefix {
    using State=StackTransfer::State;
    enum class Mode { Path, Local, Graph, Unwind };
    struct Options {
        bool abi,vectors;
        Mode mode;
    };
    struct Coordinate {
        unsigned position;
        Frame frame;
    };
    MemoryTrace writes;
    std::vector<Coordinate> coordinates;
    std::vector<unsigned> cuts;
    Frame after;
    unsigned through=0;
    bool valid=true;

    static bool transfer(const Decoder &decoder,const Image &image,std::uint32_t ip,
                         unsigned n,State &state,MemoryTrace &out,Options options,
                         std::int64_t *slot=nullptr,bool *cut=nullptr) {
        const auto epoch=state.frame.epoch;
        auto write=StackTransfer::advance(decoder,image,ip,state,options.abi,options.vectors,slot,false,cut);
        if (options.mode==Mode::Graph || options.mode==Mode::Unwind) {
            if (!state.frame.entry_coordinates && !state.frame.epoch) return false;
            if (state.frame.sp==Frame::unknown) {
                // Fresh writes after the same adjustment can reach a join.
                // The epoch cannot supply an entry or unwind coordinate.
                if (options.mode==Mode::Unwind || ip==UINT32_MAX) return false;
                state.restart(ip+1);
                write=MemoryDef::barrier();
            }
        } else if (state.frame.sp==Frame::unknown &&
                   (options.mode==Mode::Local || (options.abi && state.frame.bp==Frame::unknown))) {
            // A register path may still use an intact frame pointer.
            // An explicit local lookup instead starts a fresh allocation.
            state.restart(epoch+1);
            write=MemoryDef::barrier();
        } else state.frame.epoch=epoch;
        write.epoch=epoch;
        out.append(n,write);
        return true;
    }
    static std::uint32_t address(std::uint32_t ip) { return ip; }
    static std::uint32_t address(const FlowInstruction &op) { return op.ip; }
    void extend(const Decoder &decoder,const Image &image,const auto &code,State &tail,Options options) {
        while (valid && through<code.size()) {
            const auto n=through++;
            auto before=tail.frame;
            bool cut=false;
            valid=transfer(decoder,image,address(code[n]),n,tail,writes,options,&before.memory,
                           options.mode==Mode::Path || options.mode==Mode::Local ? &cut : nullptr);
            if (cut) cuts.push_back(n);
            if (!coordinates.empty() && before.memory==Frame::unknown) {
                const auto &last=coordinates.back().frame;
                if (before.sp==last.sp && before.bp==last.bp && before.epoch==last.epoch &&
                    before.entry_coordinates==last.entry_coordinates &&
                    before.assumes_call_frame==last.assumes_call_frame) continue;
            }
            coordinates.push_back({n,before});
        }
        after=tail.frame;
    }
    Frame at(unsigned n) const {
        if (n>=through) return after;
        const auto &row=*std::prev(std::ranges::upper_bound(coordinates,n,{},&Coordinate::position));
        auto frame=row.frame;
        if (row.position!=n) frame.memory=Frame::unknown;
        return frame;
    }
    bool call_free(unsigned first,std::size_t end) const {
        const auto next=std::ranges::lower_bound(cuts,first);
        return next==cuts.end() || *next>=end;
    }
};

struct StackPath : StackPrefix {
    bool sysv;
    StackPath(const Decoder &decoder,const Image &image,std::span<const std::uint32_t> path,bool allow_abi=false,
              bool vector_stores=false,Frame *finish=nullptr,std::int64_t initial_bp=Frame::unknown) : sysv(image.sysv_abi()) {
        State state;
        state.frame.bp=initial_bp;
        extend(decoder,image,path,state,{allow_abi,vector_stores,finish ? Mode::Local : Mode::Path});
        if (finish) *finish=after;
    }
    struct Definition {
        int index=-1;
        std::int64_t argument=0;
        bool reached_start=false;
        int blocking=-1;
        // A full frame proof may know the destination or count at
        // a call whose register setup lies beyond this local prefix.
        bool through_alias=false;
    };
    std::optional<NativeLine> fill_line(std::span<const std::uint32_t> path,const Definition &def,
                                         std::int64_t start,unsigned bits) const {
        if (def.blocking<0) return {};
        const auto value=writes[def.blocking].filled(start,bits);
        if (!value) return {};
        return NativeLine{path[def.blocking],"stack store: "+stack_bits(*value,bits)+" ; "+writes[def.blocking].fill_name()};
    }
    // Win64 home space has an address but no implicit argument value. A
    // callee can pass the coordinate outwards to look for an actual store.
    static bool incoming_slot(std::int64_t start,unsigned bits) {
        return start>=8 && bits && bits<=64 && !(bits%8) && (start%8)*8+bits<=64;
    }
    static std::int64_t argument_slot(std::int64_t start,unsigned bits,bool sysv) {
        const auto &abi=sysv ? sysv64_abi : win64_abi;
        return start>=abi.entry_stack() && incoming_slot(start,bits) ? start/abi.word : 0;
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
    Definition find(unsigned pos,std::int64_t start,unsigned bits,bool reaches_entry,bool vector_slice=false) const {
        const auto epoch=at(pos).epoch;
        const auto hit=writes.reaching(pos,{start,bits,epoch});
        if (hit.overlap==AliasClass::MayAlias) return {.through_alias=true};
        if (hit.position>=0) {
            const auto &w=writes[hit.position];
            if (hit.overlap==AliasClass::MustAlias &&
                (w.source>=0 || (vector_slice && bits==64 && w.vector_slice &&
                                  (start==w.address || start==w.address+8))))
                return {hit.position,0};
            return {.blocking=hit.position,.through_alias=w.all_below};
        }
        if (reaches_entry) return {-1,argument_slot(start,bits),true};
        return {-1,0,true};
    }
};
// Only the flags read by this consumer have to survive. Keep the original
// producer address when an intervening MOV has since changed its operands.
std::optional<NativeLine> flag_producer(const Decoder &decoder,const Image &image,
                                        const ZydisDecodedInstruction &consumer,std::span<const std::uint32_t> history) {
    BranchFlags flags(consumer);
    auto pending=flags.required;
    for (auto it=history.rbegin();pending && it!=history.rend();++it)
        pending=flags.scan(image,*it,pending,nullptr,decoder.program,decoder.leaf);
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
    const StackPath slots(decoder,image,path.first(last_write+1),false,vector);
    const auto &frame=slots.at(last_write);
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
    StackTransfer::State state;
    if (site.frame_entry)
        for (auto ip:site.caller) StackTransfer::advance(decoder,image,ip,state,true,false);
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
            StackTransfer::advance(decoder,image,ip,state,true,false);
            if (!state.frame.entry_coordinates || state.frame.sp!=before) return false;
        }
    }
    const auto low=state.frame.sp;
    if (!state.frame.entry_coordinates || low==Frame::unknown || low>=0) return false;
    const auto entry=low-8;
    state.frame.sp=entry;
    for (auto ip:leaf) {
        const auto before=state.frame.sp;
        const auto write=StackTransfer::advance(decoder,image,ip,state,false,false,nullptr,true);
        if (write.bytes<0 || state.frame.sp==Frame::unknown || state.frame.sp>entry) return false;
        if (!write.bytes) continue;
        const auto end=write.address+write.bytes;
        const bool own=write.address>=std::min(before,state.frame.sp) && end<=entry;
        if (!own && (write.address<low || end>0)) return false;
    }
    site.assumes_frame|=state.frame.assumes_call_frame;
    site.unwind_frame|=use_unwind;
    site.needs_caller_path=false;
    return true;
}

static bool tracked_leaf_op(const ZydisDecodedInstruction &ins,bool saves) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_LOGICAL:
    case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_ROTATE: case ZYDIS_CATEGORY_CMOV:
    case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_NOP: case ZYDIS_CATEGORY_WIDENOP:
    case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX: case ZYDIS_CATEGORY_AVX2:
    case ZYDIS_CATEGORY_LOGICAL_FP: case ZYDIS_CATEGORY_CONVERT:
    case ZYDIS_CATEGORY_VFMA: case ZYDIS_CATEGORY_FMA4: return true;
    case ZYDIS_CATEGORY_PUSH: case ZYDIS_CATEGORY_POP: return saves;
    default: return ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64;
    }
}

static bool preserves_extended(const ZydisDecodedInstruction &ins) {
    // Legacy operands cannot name an EGPR. Calls and untracked state
    // changes still end the proof, including XRSTOR.
    const auto cat=ins.meta.category;
    return !opaque(ins) && !restores_vector_state(ins.mnemonic) &&
        (tracked_leaf_op(ins,true) || cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR ||
         cat==ZYDIS_CATEGORY_BMI1 || cat==ZYDIS_CATEGORY_BMI2 || cat==ZYDIS_CATEGORY_PREFETCH);
}

struct DirectBody {
    std::uint32_t start;
    std::size_t size;
    bool extra_entry=false;
};
std::optional<DirectBody> direct_body(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &op,
                                      std::size_t limit=256) {
    if (!op.raw.imm[0].is_relative) return {};
    const auto target=std::int64_t(ip)+op.length+op.raw.imm[0].value.s;
    if (target<0 || target>=image.pe.image_size) return {};
    const auto start=static_cast<std::uint32_t>(target);
    const auto fn=image.runtime_piece(start);
    if (fn && fn->begin!=start) return {};
    const auto length=std::min<std::size_t>(image.at(start,true).size(),fn ? limit : 256);
    const auto bound=fn ? std::min<std::size_t>(length,fn->end-start) : image.inferred_length(start,length);
    // Every inference from a direct body, including effects on a
    // normal return, uses the same load-time bytes. A read-only
    // section can still contain a loader-written slot.
    if (!bound || !image.contiguous_code(start,bound) ||
        !image.loader_unchanged(start,static_cast<unsigned>(bound))) return {};
    // A local projection has no state from a parent frame or a landing
    // pad. Do not summarize their exits as an ordinary call's effects.
    const bool extra=fn && (fn->entry!=start || fn->handler ||
        (image.is_elf() && elf_eh_frame(image,start,fn->end)));
    return DirectBody{start,bound,extra};
}

const FunctionCode *CalleeProjection::read(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    if (requested) return code();
    requested=true;
    if (call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.operand_width!=64 || !call.raw.imm[0].is_relative || !call.raw.imm[0].value.s ||
        opaque(call) || image.go_code(ip)) return nullptr;
    auto body=direct_body(image,ip,call,16384);
    if (!body) body=direct_body(image,ip,call);
    if (!body || image.go_code(body->start)) return nullptr;
    auto part=std::make_unique<Frozen>();
    const auto &leaf=part->code;
    const auto end=body->start+static_cast<unsigned>(body->size);
    const bool closed=discover_local_body(image,body->start,end,part->code,4096,LocalBody::Leaf);
    if (!closed && leaf.ops.size()>=4096) cacheable=false;
    // Discovery can follow a separately owned cold region. A local
    // read may borrow only instruction boundaries in the exact
    // loader-checked span. A stopped prefix is never a return proof.
    if (leaf.ops.empty() || leaf.ops.begin()->first!=body->start || leaf.bound!=end || leaf.overlap ||
        std::uint64_t(leaf.ops.rbegin()->first)+leaf.ops.rbegin()->second.ins.length>end) return nullptr;
    view=std::move(part);
    complete=closed;
    return &leaf;
}

std::optional<std::int64_t> fixed_sp_change(const Instruction &op,ZydisRegister result) {
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
        // The immediate is sign-extended to the stack operand size.
        // Account for its space without treating it as a saved register.
        if (m==ZYDIS_MNEMONIC_PUSH && op.ins.operand_width==64 &&
            op.op[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return -8;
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
        (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || fixed_memory_update(op.ins) || xmm_store_copy(op.ins,op.op));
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
                if (m==ZYDIS_MNEMONIC_PUSH && a.type==ZYDIS_OPERAND_TYPE_REGISTER && (bit(a.reg.value)&p.regs))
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

CallEffect call_effect(const Decoder &outer,const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                       ZydisRegister root,unsigned result_bytes,CallSite *site,CallWalk *walk,unsigned depth,
                       bool check_save) {
    if (site) {
        site->returned=false; site->conditional=false; site->invalid_store=false; site->tail_count=0; site->ret=0;
        site->low_sp=0;
        site->needs_caller_path=false; site->assumes_frame=false; site->unwind_frame=false;
    }
    const int vector=root<ZYDIS_REGISTER_XMM0 ? -1 : xmm_id(root);
    const bool saved=nonvolatile_gpr(root,image.sysv_abi()) || (!image.sysv_abi() && vector>=6 && vector<=15);
    const auto fallback=saved ? CallEffect::Convention : CallEffect::Unproved;
    if (opaque(call) || root==ZYDIS_REGISTER_RSP || image.go_code(ip)) return CallEffect::Unproved;
    if (second_return(image,ip,call)) return CallEffect::Unproved;
    if ((site || root==ZYDIS_REGISTER_NONE) && (call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64))
        return CallEffect::Unproved;
    auto body=direct_body(image,ip,call);
    if (!body) return check_save ? CallEffect::Unproved : fallback;
    if (image.go_code(body->start)) return CallEffect::Unproved;
    // A checked stack probe can have back edges. Its normal return
    // restores RCX and RAX instead of producing a new call result.
    if (!saved && root!=ZYDIS_REGISTER_NONE && !image.sysv_abi() &&
        call.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && call.operand_width==64) {
        const auto next=image.at(ip+call.length,true);
        if (next.size()>=3 && next[0]==0x48 && (next[1]==0x29 || next[1]==0x2b) &&
            preserved_probe_call(image,ip,body->start,static_cast<unsigned>(body->size))) return CallEffect::Preserved;
    }
    Decoder decoder=outer;
    if (site && site->project && !depth && root==ZYDIS_REGISTER_RAX && result_bytes) {
        // Use discovery once for the conditional proof and all subsequent
        // operand reads. Preserve the old straight-call checks when a
        // callee has an unsupported transfer or a nested call.
        if (const auto *leaf=site->projection.read(image,ip,call)) {
            decoder.leaf=leaf;
            if (site->projection.complete && leaf->has_targets && std::ranges::any_of(leaf->ops,[](const auto &row) {
                    return row.second.ins.meta.category==ZYDIS_CATEGORY_COND_BR;
                })) {
                site->conditional=true;
                return fallback;
            }
        }
    }
    CallWalk first;
    if (!walk && site && result_bytes && (root==ZYDIS_REGISTER_RAX || root==ZYDIS_REGISTER_XMM0)) walk=&first;
    auto enter=[&](std::uint32_t start,unsigned level) {
        if (level>=walk->entries.size() || std::find(walk->entries.begin(),walk->entries.begin()+level,start)!=walk->entries.begin()+level)
            return false;
        walk->entries[level]=start;
        return true;
    };
    if (walk && !enter(body->start,depth)) return fallback;
    // Whole-program optimization sometimes keeps a volatile argument live
    // across a private leaf. Prove its returning path and every register write.
    std::array<std::uint32_t,48> local_path;
    auto &path=site ? site->path : local_path;
    unsigned first_write=48,last_write=0;
    unsigned defined_bytes=0,changed_bytes=0;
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
        if (walk && op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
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
            if (sp || site->tail_count==site->tails.size()) return fallback;
            body=direct_body(image,path[n],op.ins);
            if (!body || !enter(body->start,++depth)) return fallback;
            site->tails[site->tail_count++]=path[n];
            off=0;
            continue;
        }
        if (walk) {
            if (const auto delta=fixed_sp_change(op,root)) {
                sp+=*delta;
                if (sp>0) return fallback;
                site->low_sp=std::min(site->low_sp,sp);
                off+=op.ins.length;
                continue;
            }
        }
        if (vector>=0 && restores_vector_state(op.ins.mnemonic)) return CallEffect::Unproved;
        if (vector>=0 && op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) {off+=op.ins.length;continue;}
        if (vector>=0 && op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) {
            if (vector<16) {first_write=std::min(first_write,n); last_write=n; defined_bytes|=15; changed_bytes|=15;}
            off+=op.ins.length;
            continue;
        }
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_count_visible) return CallEffect::Unproved;
            if ((site || root==ZYDIS_REGISTER_NONE) && (op.ins.operand_width!=64 || sp)) return CallEffect::Unproved;
            const auto leaf=std::span(path).first(n);
            if (check_frame && !writes_caller_locals(decoder,image,*site,leaf)) {
                // A register mask summarizes the callee alone. It cannot
                // overrule a failed proof for this caller's actual frame.
                site->invalid_store=true;
                return fallback;
            }
            if (site) {
                site->returned=true; site->ret=n;
                site->changed=changed_bytes&result_bytes; site->defined=defined_bytes&result_bytes;
            }
            if (first_write==48 || (saved && restores_input(decoder,image,leaf,first_write,last_write,root)))
                return CallEffect::Preserved;
            return result_bytes && (defined_bytes&result_bytes)==result_bytes ? CallEffect::DefinedReturn : CallEffect::Unproved;
        }
        if (!tracked_leaf_op(op.ins,saved)) return fallback;
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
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
                if (!saved && !result_bytes) return CallEffect::Unproved;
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
                 const char *physical_name=nullptr,bool show_missing=true) {
    if (parent_scan) {
        arm.context=parent_scan->context;
        arm.join_call_inputs=parent_scan->join_call_inputs;
        arm.callee_entry=parent_scan->callee_entry;
        arm.expand_comparison=parent_scan->expand_comparison;
    }
    const bool capture=parent_scan && parent_scan->operand_inputs && parent_scan->callee_entry;
    std::vector<OriginScan::OperandInput> nested;
    std::vector<OriginScan::StackInput> slots;
    if (capture) {arm.operand_inputs=&nested; arm.stack_operands=&slots;}
    const auto name=physical_name ? physical_name : ZydisRegisterGetString(r);
    auto value=origin_query(image,entry,ip,name,limit,prior,reaches_entry,&arm);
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
    // Preserve the path-aware join above when it can close all operands.
    // Otherwise recover the actual input at this read, not at the later
    // vector consumer (which may have clobbered the base or index).
    std::string linked_role;
    unsigned alternatives=0;
    if (parent_scan && parent_scan->joined && !reaches_entry && !capture && !arm.uncertain &&
        !arm.needs_stack_path && !arm.needs_operand_paths && arm.pending==name &&
        !arm.pending_base && !value.limited && value.error.empty() && value.lines.empty() &&
        out.lines.size()<limit && parent(r)!=ZYDIS_REGISTER_RSP &&
        (alternatives=parent_scan->joined->definitions(ip,name,limit-static_cast<unsigned>(out.lines.size()),
                                                       value.lines,arm.assumptions))!=0) {
        arm.pending={};
        constexpr std::string_view tag="; reaching definitions at control-flow join";
        if (out.scope.find(tag)==out.scope.npos) out.scope+=tag;
        if (parent_scan->attachments)
            parent_scan->attachments->push_back({static_cast<unsigned>(out.lines.size()),
                static_cast<unsigned>(value.lines.size()),ip});
        // A page may end partway through the set. Mark the number of
        // alternatives even when only its first write is displayed.
        if (alternatives>1 && label.ends_with(": ")) {
            linked_role=std::string(label.substr(0,label.size()-2))+"("+std::to_string(alternatives)+"): ";
            label=linked_role;
        }
    }
    record_assumptions(image,out,parent_scan,arm.assumptions);
    if (arm.partial_comparison) partial_input(out,parent_scan);
    if (show_missing && value.lines.empty() && !forward && !arm.entry_stack)
        missing_input(out,ip,std::string(label)+name+" (source unresolved)",limit,parent_scan);
    for (auto &row : value.lines) {
        row.text.insert(0,label);
        append_input(out,std::move(row),limit);
    }
    out.limited|=value.limited;
    return arm.uncertain || (!arm.pending.empty() && !forward) || !value.error.empty();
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
    auto value=origin_query(image,entry,use,ZydisRegisterGetString(input.reg),limit,prior,reaches_entry,&arm);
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
                         const StackPath &stack,OriginScan::OperandInput input,std::int64_t start,
                         const StackPath::Definition &def,OriginScan *scan) {
    if (auto fill=stack.fill_line(path,def,start,input.slot.bits)) {
        fill->text.insert(0,input.role+": ");
        append_input(out,std::move(*fill),limit);
        return;
    }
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
        auto text=StackPath::argument_text(image,entry,def.argument,start,true);
        operand_entry(out,input,{entry,text.substr(3)},limit);
        return;
    } else if (def.reached_start && scan && scan->operand_inputs && scan->callee_entry && stack.at(pos).entry_coordinates &&
               StackPath::incoming_slot(start,input.slot.bits)) {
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
    const auto callee=site.steps().first(site.ret);
    auto reader=decoder;
    if (const auto *leaf=site.leaf()) reader.leaf=leaf;
    for (auto ip:callee) {
        Instruction ins;
        if (!reader.read(image,ip,ins)) return {};
        for (unsigned i=0;i<ins.ins.operand_count;++i) {
            const auto &op=ins.op[i];
            if (op.type==ZYDIS_OPERAND_TYPE_MEMORY ||
                (op.type==ZYDIS_OPERAND_TYPE_REGISTER && parent(op.reg.value)==ZYDIS_REGISTER_RSP)) return {};
        }
    }
    std::vector<std::uint32_t> history;
    history.reserve(site.caller.size()+callee.size());
    history.insert(history.end(),site.caller.begin(),site.caller.end());
    history.insert(history.end(),callee.begin(),callee.end());
    OriginScan joined(&scan);
    joined.join_call_inputs=false;
    joined.expand_comparison=scan.expand_comparison;
    joined.callee_entry=scan.callee_entry;
    std::vector<OriginScan::OperandInput> inputs;
    if (scan.operand_inputs) joined.operand_inputs=&inputs;
    joined.context.leaf=reader.leaf;
    auto result=origin_query(image,entry,site.steps()[site.ret],ZydisRegisterGetString(wanted),
                            limit,std::span(history),site.reaches_entry,&joined);
    if (result.lines.empty() || !result.error.empty() || result.limited || !joined.pending.empty() ||
        ((joined.uncertain || joined.needs_operand_paths || joined.needs_stack_path) && !joined.partial_comparison)) return {};
    scan.assumptions.merge(joined.assumptions);
    for (auto &input:inputs) scan.operand_inputs->push_back(std::move(input));
    if (joined.partial_comparison) partial_input(result,&scan);
    return result;
}
void operand_sources(NativeAnswer &out,const Image &image,std::uint32_t entry,std::uint32_t ip,
                     std::span<const std::uint32_t> prior,bool reaches_entry,unsigned limit,OriginScan *origin,
                     ZydisRegister first,std::string_view first_label,ZydisRegister second,std::string_view second_label) {
    OriginScan arm;
    arm.expand_operands=false;
    arm.expand_select=!origin || origin->expand_select;
    bool unresolved=false;
    const auto input=[&](ZydisRegister r,std::string_view label) {
        if (r>=ZYDIS_REGISTER_AL && r<=ZYDIS_REGISTER_R15)
            unresolved|=trace_input(out,image,entry,ip,prior,reaches_entry,limit,label,r,arm,origin);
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
    auto trace = [&](ZydisRegister r, std::string label, unsigned use) {
        OriginScan arm;
        arm.expand_operands = false;
        arm.expand_select = !scan || scan->expand_select;
        incomplete |= trace_input(out, image, entry, path[use], path.first(use), reaches_entry, limit,
                                  label + ": ", r, arm, scan);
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
            const StackPath stack(decoder, image, path, true);
            const auto &frame = stack.at(pos);
            const auto slot = frame.memory;
            if (slot != Frame::unknown) {
                stack_value = true;
                if (frame.assumes_call_frame) record_assumptions(image,out,scan,{.call_frame=true});
                const auto def = stack.find(pos, slot, bits, reaches_entry && frame.entry_coordinates);
                if (def.argument)
                    out.lines[writer].text += StackPath::argument_text(image, entry, def.argument, slot, true);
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
    if (incomplete) {
        if (scan) scan->uncertain = true;
        out.scope += "; additional operand sources unresolved";
    }
}

void shifted_inputs(NativeAnswer &out, const Decoder &decoder, const Image &image, const Instruction &op,
                    std::uint32_t entry,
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
        if (auto flags = flag_producer(decoder, image, op.ins, prior)) {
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
                       std::span<const std::uint32_t> prior,bool reaches_entry,NativeLine &flags) {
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
        const auto path=prior.first(at.base()-prior.begin()-1);
        auto value=origin_query(image,entry,flags.rva,name,1,path,reaches_entry,&source);
        if (source.uncertain || value.lines.empty() || source.assumptions.callee_save) continue;
        const auto &row=value.lines.front();
        flags.text+=" ; "+std::string(name)+" at compare: +0x"+hex_rva(row.rva)+" "+row.text;
    }
}

void select_sources(NativeAnswer &out,const Decoder &decoder,const Image &image,const Instruction &item,
                    std::uint32_t entry,std::uint32_t ip,std::span<const std::uint32_t> prior,
                    bool reaches_entry,unsigned limit,OriginScan *origin,ZydisRegister wanted) {
    const auto &src=item.op[1], &dst=item.op[0];
    bool incomplete=false;
    auto input=[&](std::string_view label,ZydisRegister r) {
        OriginScan arm;
        arm.expand_select=false;
        arm.expand_operands=!origin || origin->expand_operands;
        incomplete|=trace_input(out,image,entry,ip,prior,reaches_entry,limit,label,r,arm,origin);
    };
    const auto bits=std::min<unsigned>(dst.size,ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted));
    const unsigned byte=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0;
    const auto old=register_part(dst.reg.value,bits,byte);
    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) {
        input("both: ",old);
    } else {
        if (auto flags=flag_producer(decoder,image,item.ins,prior)) {
            comparison_inputs(decoder,image,entry,prior,reaches_entry,*flags);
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
        input("if false: ",old);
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

std::string entry_register(const Image &image,std::uint32_t begin,ZydisRegister wanted) {
    const auto root=parent(wanted);
    static constexpr std::array win{ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    static constexpr std::array sysv{ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                     ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    const auto args=image.sysv_abi() ? std::span<const ZydisRegister>(sysv) : std::span<const ZydisRegister>(win);
    const auto it=std::find(args.begin(),args.end(),root);
    const bool go=image.go_code(begin);
    if (it==args.end() && !go) return {};
    auto text="entry "+std::string(ZydisRegisterGetString(wanted));
    if (sysv_function(image,begin)) text+=" (SysV integer arg"+std::to_string(it-args.begin()+1)+")";
    else if (!go && !image.sysv_abi() && !image.vectorcall_entry(begin))
        text+=" (Win64 arg"+std::to_string(it-args.begin()+1)+")";
    return text;
}

// A register-only multiply/shift leaf often forks the original value
// into a high product and a correction term. Independent operand walks
// lose the identity of these values. Retain the exact instruction slice
// and ask the ordinary leaf evaluator for the same arithmetic proof.
std::optional<NativeAnswer> arithmetic_return(const Decoder &decoder,const Image &image,
        std::uint32_t entry,std::span<const std::uint32_t> path,std::uint32_t ret,
        const Instruction &last,ZydisRegister wanted,unsigned limit) {
    if (path.size()<2 || path.size()>=64 || last.ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
        last.ins.length!=1 || last.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        last.ins.operand_count_visible || (wanted!=ZYDIS_REGISTER_RAX && wanted!=ZYDIS_REGISTER_EAX) ||
        image.project || image.go_code(entry) || (image.sysv_abi() ? !sysv_function(image,entry) :
                                                   image.vectorcall_entry(entry))) return {};
    struct Step {
        unsigned read=0,wide=0,written=0;
        bool high=false,wide_result=false;
    };
    std::array<Step,64> steps{};
    bool product=false,shift=false;
    auto next=std::uint64_t(entry);
    for (unsigned i=0;i<path.size();++i) {
        Instruction op;
        if (path[i]!=next || !decoder.read(image,path[i],op)) return {};
        const auto &ins=op.ins;
        next+=ins.length;
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK))) return {};
        const auto m=ins.mnemonic;
        switch (m) {
        case ZYDIS_MNEMONIC_NOP: case ZYDIS_MNEMONIC_ENDBR64: continue;
        case ZYDIS_MNEMONIC_MUL: case ZYDIS_MNEMONIC_IMUL: product=true; break;
        case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: shift=true; break;
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_NEG: break;
        default: return {};
        }
        auto &step=steps[i];
        const auto read=[&](ZydisRegister reg,unsigned bits) {
            if (reg==ZYDIS_REGISTER_NONE) return true;
            const auto id=gpr_number(reg);
            if (id<0 || id==4 || bits<32) return false;
            step.read|=1u<<id;
            if (bits==64) step.wide|=1u<<id;
            return true;
        };
        for (const auto &arg:std::span(op.op).first(ins.operand_count)) {
            if (arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) continue;
            if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (m!=ZYDIS_MNEMONIC_LEA || !read(arg.mem.base,ins.operand_width) ||
                    !read(arg.mem.index,ins.operand_width)) return {};
                continue;
            }
            if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
            const auto reg=arg.reg.value;
            if (reg==ZYDIS_REGISTER_RFLAGS || reg==ZYDIS_REGISTER_EFLAGS) continue;
            if ((arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !read(reg,arg.size)) return {};
            if (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                const auto id=gpr_number(reg);
                if (id<0 || id==4 || arg.size<32) return {};
                step.written|=1u<<id;
                if (!id) step.wide_result=arg.size==64;
            }
        }
        if (!step.written) return {};
        step.high=(m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_IMUL) && ins.operand_count_visible==1;
    }
    if (!product || !shift || next!=ret) return {};
    unsigned live=1,wide=0;
    for (auto i=path.size();i;) {
        auto &step=steps[--i];
        if (!step.written) continue;
        if (!(live&step.written)) return {};
        step.high&=(live&(1u<<2))!=0;
        live=(live&~step.written)|step.read;
        wide=(wide&~step.written)|step.wide;
    }
    if (!std::has_single_bit(live)) return {};
    const auto input=static_cast<ZydisRegister>((wide ? ZYDIS_REGISTER_RAX : ZYDIS_REGISTER_EAX)+
                                               std::countr_zero(live));
    auto source=entry_register(image,entry,input);
    if (source.empty()) return {};
    std::pmr::monotonic_buffer_resource pool;
    FunctionCode code(&pool);
    auto append=[&](std::uint32_t ip,const Instruction &op) {
        auto &dst=code.ops[ip];
        dst.ins=op.ins;
        std::copy_n(op.op,op.ins.operand_count_visible,dst.ops);
    };
    for (auto ip:path) {
        Instruction op;
        if (!decoder.read(image,ip,op)) return {};
        append(ip,op);
    }
    append(ret,last);
    code.bound=ret+1;
    std::vector<NativeLine> fields;
    const auto result=leaf_return(code,entry,image.sysv_abi(),fields);
    if (!result || !fields.empty() || result->empty()) return {};
    NativeAnswer out;
    out.scope="known predecessor path";
    for (auto i=path.size();i;) {
        if (!steps[--i].written) continue;
        Instruction op;
        if (!decoder.read(image,path[i],op)) return {};
        auto text=decoder.format(op,image.pe.image_base+path[i]);
        if (steps[i].high) text+=" (high product)";
        if (out.lines.empty()) text+=" ; "+(wanted==ZYDIS_REGISTER_EAX && steps[i].wide_result ?
                                              "u32("+*result+")" : *result);
        out.lines.push_back({path[i],std::move(text)});
    }
    out.lines.push_back({entry,std::move(source)});
    if (out.lines.size()>limit) {out.lines.resize(limit);out.limited=true;}
    return out;
}

std::string register_ranges(std::uint64_t mask) {
    std::string out;
    while (mask) {
        const auto lo=std::countr_zero(mask);
        const auto hi=lo+std::countr_one(mask>>lo)-1;
        if (!out.empty()) out+=',';
        out+=std::to_string(lo)+".."+std::to_string(hi);
        mask&=~fixed_width::low(hi+1);
    }
    return out;
}

// Follow just the still-needed parts of each physical register. This is
// a single backwards walk, including when several writes use the same
// source. Older overwritten bytes have no provenance at the final read.
// Publish only a complete chain of copies, zero extensions and literals.
bool register_parts(const Decoder &decoder,const Image &image,std::uint32_t begin,
                    std::span<const std::uint32_t> path,ZydisRegister wanted,unsigned width,
                    NativeAnswer &out,unsigned limit) {
    using U64=std::uint64_t;
    const auto root=gpr_number(wanted);
    if (root<0 || root==4 || (width!=32 && width!=64) || path.empty() || out.lines.empty() ||
        image.go_code(begin)) return false;
    std::array<U64,16> live{};
    live[root]=fixed_width::low(width);
    std::vector<NativeLine> rows;
    for (auto pos=path.size();pos && std::any_of(live.begin(),live.end(),[](U64 v){return v!=0;});) {
        const auto ip=path[--pos];
        Instruction op;
        if (!decoder.read(image,ip,op) || opaque(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
            op.ins.meta.category==ZYDIS_CATEGORY_RET) return false;
        for (unsigned j=0;j<op.ins.operand_count;++j) {
            const auto &dst=op.op[j];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto reg=gpr_number(dst.reg.value);
            if (reg<0 || !live[reg]) continue;
            const auto shift=fixed_width::byte_shift(dst.reg.value);
            const auto mask=fixed_width::low(dst.size)<<shift;
            const auto write=dst.size==32 ? UINT64_MAX : mask;
            const auto used=live[reg]&write;
            if (!used) continue;
            if (j || reg==4 || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins.operand_count_visible!=2 ||
                (op.ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return false;
            auto detail=" ; bits "+register_ranges(used);
            const auto &src=op.op[1];
            const auto m=op.ins.mnemonic;
            live[reg]&=~used;
            if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX) &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.actions==ZYDIS_OPERAND_ACTION_READ) {
                const auto input=gpr_number(src.reg.value);
                if (input<0 || input==4 || src.size>dst.size) return false;
                const auto payload=mask&(fixed_width::low(src.size)<<shift);
                live[input]|=((used&payload)>>shift)<<fixed_width::byte_shift(src.reg.value);
                if (used&~payload) detail+=" ; bits "+register_ranges(used&~payload)+" zeroed";
            } else if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (used&~mask) detail+=" ; bits "+register_ranges(used&~mask)+" zeroed";
            } else if (!direct_gpr_literal(op.ins,op.op)) return false;
            const auto text=rows.empty() ? out.lines.back().text : decoder.format(op,image.pe.image_base+ip);
            rows.push_back({ip,text+detail});
            // Supported copies cannot write another GPR. In particular,
            // a self-copy reads its input before changing the output.
            break;
        }
    }
    if (rows.empty() || rows.front().rva!=out.lines.back().rva) return false;
    for (unsigned i=0;i<live.size();++i) {
        const auto mask=live[i];
        if (!mask) continue;
        const bool high=i<4 && mask==0xff00;
        const auto size=high || mask<=UINT8_MAX ? 8u : mask<=UINT16_MAX ? 16u : mask<=UINT32_MAX ? 32u : 64u;
        const auto part=register_part(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+i),size,high ? 1 : 0);
        if (part==ZYDIS_REGISTER_NONE) return false;
        auto text=entry_register(image,begin,part);
        if (text.empty()) return false;
        if (!high && mask!=fixed_width::low(size)) text+=" ; bits "+register_ranges(mask);
        rows.push_back({begin,std::move(text)});
    }
    out.scope+="; register parts";
    out.lines.back().text=std::move(rows.front().text);
    for (std::size_t i=1;i<rows.size();++i) append_input(out,std::move(rows[i]),limit);
    return true;
}

OriginCache::Data::Leaf register_effects(const Decoder &,const Image &,std::uint32_t,
                                         const ZydisDecodedInstruction &);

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
    unsigned mask_work=128;
    struct Spill { unsigned pos,lanes; ZydisRegister source; };
    std::vector<Spill> spills;
    std::optional<StackPath> stack;

    std::string part_name(XmmPart part) const {
        if (scan.xmm_bits && (part.lanes==1 || part.lanes==3))
            return "xmm"+std::to_string(part.id)+(part.lanes==1 ? ".lo32" : ".lo64");
        return xmm_part(part);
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
    void integer(unsigned pos,ZydisRegister reg,std::string_view label) {
        OriginScan child;
        if (trace_input(out,image,entry,path[pos],path.first(pos),reaches_entry,limit,label,reg,child,&scan)) {
            unknown("operand source unresolved");
            if (!reaches_entry) scan.needs_stack_path=true;
        }
    }
    void physical_integer(unsigned pos,unsigned id,unsigned width,std::string_view label) {
        if (id<16) {
            const auto reg=register_part(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id),width);
            if (reg!=ZYDIS_REGISTER_NONE) integer(pos,reg,label);
            else unknown("register source unresolved");
            return;
        }
        const auto name=apx_gpr_name(id,width);
        OriginScan child;
        if (name.empty() || trace_input(out,image,entry,path[pos],path.first(pos),reaches_entry,limit,
                                       label,ZYDIS_REGISTER_NONE,child,&scan,name.data())) {
            unknown("operand source unresolved");
            if (!reaches_entry) scan.needs_stack_path=true;
        }
    }
    void extended_writer(unsigned pos,unsigned id,const ApxAddress &mem) {
        const unsigned wanted=live[id];
        ApxVector write{id,wanted};
        std::string text;
        const auto ip=path[pos];
        decode_apx(image.at(ip,true),image.pe.image_base+ip,&text,nullptr,&write);
        if (!write.known) {
            consume(id,wanted);
            emit(ip,std::move(text));
            unknown("vector inputs unresolved");
            return;
        }
        if (!write.affected) return;
        consume(id,write.affected);
        if (write.affected!=15 && (wanted==15 || (write.affected!=1 && write.affected!=3)))
            text+=" ; "+part_name({id,write.affected});
        if (write.zero) text+=" ; "+part_name({id,write.zero})+" = 0";
        const auto row=out.lines.size();
        emit(ip,{});
        bool slot=false;
        if (write.memory_lanes && mem.base<32) {
            if (!stack) stack.emplace(decoder,image,path,true,true);
            const auto &frame=stack->at(pos);
            if (frame.memory!=Frame::unknown) {
                slot=true;
                if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
                if (!stack_source(pos,frame.memory,write.memory_lanes,text)) unknown("stack value unresolved");
            }
        }
        using Role=ApxVector::Role;
        for (const auto &input:write.inputs) {
            if (input.role==Role::None) break;
            if (input.role==Role::Vector) need(input.id,input.width);
            else if (slot && (input.role==Role::Base || input.role==Role::Index)) continue;
            else physical_integer(pos,input.id,input.width,
                    input.role==Role::Base ? "base: " : input.role==Role::Index ? "index: " : "value: ");
        }
        if (row<out.lines.size()) out.lines[row].text=std::move(text);
    }
    bool stack_source(unsigned pos,std::int64_t coordinate,unsigned slice,std::string &text,
                      std::span<int> immediate_writers={}) {
        const unsigned begin=std::countr_zero(slice);
        const unsigned length=(std::bit_width(slice)-begin)*4;
        const auto at=coordinate+begin*4;
        const auto def=stack->find(pos,at,length*8,reaches_entry && stack->at(pos).entry_coordinates);
        if (def.index>=0) {
            Instruction store;
            const auto &w=stack->writes[def.index];
            if (!decoder.read(image,path[def.index],store)) {
                const auto ip=path[def.index];
                ApxWrites effects;
                std::string formatted;
                if (!decode_apx_data(image.at(ip,true),image.pe.image_base+ip,&formatted,&effects).length ||
                    !effects.memory) return false;
                auto byte=static_cast<unsigned>(at-w.address);
                const auto move=effects.stored_part(byte);
                if (byte || move.bits<length*8) return false;
                if (move.vector<32) {
                    const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+move.vector);
                    spills.push_back({static_cast<unsigned>(def.index),slice>>begin,reg});
                    return true;
                }
                if (move.source>=32) return false;
                if (effects.stack_next<32) {
                    formatted+=" ; from ";
                    formatted+=apx_gpr_name(move.source,length*8);
                }
                emit(ip,"stack store: "+formatted);
                physical_integer(def.index,move.source,length*8,"value: ");
                return true;
            }
            const auto &src=store.op[w.source];
            const auto delta=static_cast<unsigned>(at-w.address);
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                // Within one lane fallback a single store may satisfy two
                // demands. Keep other reads and predecessor contexts separate.
                if (std::find(immediate_writers.begin(),immediate_writers.end(),def.index)
                    !=immediate_writers.end()) return true;
                if (auto slot=std::find(immediate_writers.begin(),immediate_writers.end(),-1);
                    slot!=immediate_writers.end()) *slot=def.index;
                emit(path[def.index],"stack store: "+decoder.format(store,image.pe.image_base+path[def.index]));
                return true;
            }
            if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || delta%4 || delta+length>16) return false;
            const auto reg=xmm_id(src.reg.value)>=0 ? src.reg.value : register_part(src.reg.value,length*8,delta);
            if (reg==ZYDIS_REGISTER_NONE) return false;
            spills.push_back({static_cast<unsigned>(def.index),(slice>>begin)<<(delta/4),reg});
            return true;
        }
        if (auto fill=stack->fill_line(path,def,at,length*8)) {
            text+=" ; "+fill->text+"@+0x"+hex_rva(fill->rva);
            return true;
        }
        if (def.argument) {text+=StackPath::argument_text(image,entry,def.argument,at,true); return true;}
        if (scan.xmm_stack_inputs && def.reached_start && stack->at(pos).entry_coordinates &&
            StackPath::incoming_slot(at,length*8)) {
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
        const auto coordinate=candidate ? stack->at(pos).memory : Frame::unknown;
        if (coordinate!=Frame::unknown || frame_slot(v,op.ins.address_width)) {
            const auto &frame=stack->at(pos);
            if (coordinate!=Frame::unknown) {
                if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
                if (stack_source(pos,coordinate,lanes,text)) return;
                if (lanes&(lanes-1)) {
                    bool complete=true;
                    std::array<int,4> immediate_writers{-1,-1,-1,-1};
                    for (unsigned i=first;i<last;++i)
                        if ((lanes&(1u<<i)) && !stack_source(pos,coordinate,1u<<i,text,immediate_writers)) complete=false;
                    if (complete) return;
                }
                if (reaches_entry && frame.entry_coordinates)
                    if (auto arg=stack->argument_slot(coordinate+first*4,bytes*8))
                        text+=StackPath::argument_text(image,entry,arg,coordinate+first*4,false);
            } else if (!reaches_entry) scan.needs_stack_path=true;
            // The local slice may start at a join, or inside a block visited
            // while tracing a live XMM lane. Use only one contiguous demand.
            if (scan.joined && !reaches_entry && bytes<=8 && std::popcount(lanes)==int(last-first) &&
                out.lines.size()<limit) {
                OriginAssumptions assumptions;
                bool incomplete=false;
                OriginScan::StackRead read{0,bytes*8,first*4,{},true};
                const auto start=static_cast<unsigned>(out.lines.size());
                if (scan.joined->stack(path[pos],read,limit-static_cast<unsigned>(out.lines.size()),
                                       text,out.lines,assumptions,incomplete)) {
                    if (scan.attachments && out.lines.size()>start)
                        scan.attachments->push_back({start,static_cast<unsigned>(out.lines.size())-start,path[pos]});
                    record_assumptions(image,out,&scan,assumptions);
                    if (incomplete) unknown("earlier source unresolved");
                    return;
                }
            }
            // A compiler may keep an object pointer in RBP. A proven
            // frame slot, including one recovered across a join, wins.
            // Otherwise trace the base as it stood at the load.
            if (coordinate==Frame::unknown && v.mem.base==ZYDIS_REGISTER_RBP) {
                const bool missing=trace_input(out,image,entry,path[pos],path.first(pos),reaches_entry,
                                               limit,"base: ",v.mem.base,OriginScan{},&scan,nullptr,false);
                // The address can reach us through a different block than
                // the load. Its definition alone cannot close a stack read.
                if (missing || !reaches_entry || !frame.entry_coordinates || frame.sp==Frame::unknown)
                    unknown("memory value unresolved");
            } else unknown("stack value unresolved");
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
        std::optional<OriginCache::Data::Leaf> preserved;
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
            // A no-write proof also applies while replaying individual
            // predecessors. It does not expand or recurse into returns.
            if (effect==CallEffect::Unproved && !site.invalid_store && id<16) {
                if (!preserved) preserved=register_effects(decoder,image,path[pos],op.ins);
                if (preserved->untouched&(1u<<(id+16))) {
                    if (preserved->stores) record_assumptions(image,out,&scan,{.normal_return=true});
                    continue;
                }
            }
            if (effect==CallEffect::Unproved && (lanes&(lanes-1)) && op.ins.raw.imm[0].is_relative) {
                for (unsigned mask=lanes;mask;mask&=mask-1) {
                    const auto lane=mask&(~mask+1);
                    classify(lane,lookup(lane));
                }
            } else classify(lanes,effect);
            if (!(defined|unproved)) continue;
            consume(id,defined|unproved);
            if (text.empty()) text=decoder.format(op,image.pe.image_base+path[pos]);
            text+=" ; "+part_name({id,defined|unproved})+" after call";
            if (!scan.xmm_bits && id==0 && defined && !(defined&~3u))
                text+=image.sysv_abi() ? " (SysV FP return register)" : " (Win64 FP return register)";
            if (unproved) unknown("callee result unresolved");
            if (id==0 && effect==CallEffect::DefinedReturn && site.ret && !scan.first_write_only) {
                OriginScan source(&scan);
                source.xmm_lanes=defined;
                source.xmm_bits=scan.xmm_bits;
                source.callee_entry=true;
                source.operand_inputs=&integer_inputs;
                source.xmm_stack_inputs=&vector_slots;
                auto value=origin_query(image,site.path.front(),site.path[site.ret],"xmm0",limit,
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
            const auto &frame=stack->at(pos);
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
                const auto &frame=stack->at(pos);
                const auto start=frame.sp==Frame::unknown ? 0 : frame.sp-8+input.slot.offset;
                const auto def=frame.sp==Frame::unknown ? StackPath::Definition{} :
                    stack->find(pos,start,input.slot.bits,reaches_entry && frame.entry_coordinates);
                if (frame.assumes_call_frame) record_assumptions(image,out,&scan,{.call_frame=true});
                stack_operand_input(out,decoder,image,entry,path,pos,reaches_entry,limit,*stack,std::move(input),start,def,&scan);
            }
        }
        // These lanes are live before the call, even if the leaf also writes them.
        for (auto part:inputs) need(part.id,part.lanes);
    }
    void spill_inputs(unsigned pos,const Instruction *op) {
        bool noted=false;
        for (auto it=spills.begin();it!=spills.end();) {
            if (it->pos!=pos) {++it;continue;}
            if (!noted) {
                const auto ip=path[pos];
                std::string text;
                if (op) text=decoder.format(*op,image.pe.image_base+ip);
                else decode_apx_data(image.at(ip,true),image.pe.image_base+ip,&text);
                emit(ip,"stack store: "+text);
                noted=true;
            }
            const auto id=xmm_id(it->source);
            if (id>=0) need(id,it->lanes);
            else integer(pos,it->source,"value: ");
            it=spills.erase(it);
        }
    }
    // Inspect the exact definition reaching the mask use. Never follow
    // a transfer, an unmodelled restore, or a conditional overwrite.
    std::optional<unsigned> previous_write(unsigned &pos,ZydisRegister reg,Instruction &op) {
        const auto wanted=gpr_number(reg);
        while (pos && mask_work) {
            --pos;
            --mask_work;
            if (!decoder.read(image,path[pos],op) || opaque(op.ins) ||
                fixed_width::literal_barrier(op.ins,image.pe.subsystem) || restores_vector_state(op.ins.mnemonic))
                return {};
            for (unsigned i=0;i<op.ins.operand_count;++i) {
                const auto &v=op.op[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (wanted<0 ? v.reg.value==reg : gpr_number(v.reg.value)==wanted) &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return i;
            }
        }
        return {};
    }
    std::optional<std::uint64_t> writemask(unsigned pos,ZydisRegister mask) {
        Instruction move;
        std::uint64_t kept=UINT64_MAX;
        while (pos && mask_work) {
            const auto found=previous_write(pos,mask,move);
            if (!found || *found || move.op[0].reg.value!=mask ||
                move.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE) break;
            const auto m=move.ins.mnemonic;
            switch (m) {
            case ZYDIS_MNEMONIC_KMOVB: case ZYDIS_MNEMONIC_KXORB: case ZYDIS_MNEMONIC_KXNORB:
                kept&=UINT8_MAX; break;
            case ZYDIS_MNEMONIC_KMOVW: case ZYDIS_MNEMONIC_KXORW: case ZYDIS_MNEMONIC_KXNORW:
                kept&=UINT16_MAX; break;
            case ZYDIS_MNEMONIC_KMOVD: case ZYDIS_MNEMONIC_KXORD: case ZYDIS_MNEMONIC_KXNORD:
                kept&=UINT32_MAX; break;
            case ZYDIS_MNEMONIC_KMOVQ: case ZYDIS_MNEMONIC_KXORQ: case ZYDIS_MNEMONIC_KXNORQ: break;
            default: unknown("mask value unresolved"); return {};
            }
            if (move.op[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || move.op[1].actions!=ZYDIS_OPERAND_ACTION_READ)
                break;
            const auto src=move.op[1].reg.value;
            emit(path[pos],"writemask: "+decoder.format(move,image.pe.image_base+path[pos]));
            if (move.ins.operand_count_visible==3) {
                if (move.op[2].type!=ZYDIS_OPERAND_TYPE_REGISTER || move.op[2].reg.value!=src) break;
                const bool ones=m==ZYDIS_MNEMONIC_KXNORB || m==ZYDIS_MNEMONIC_KXNORW ||
                                m==ZYDIS_MNEMONIC_KXNORD || m==ZYDIS_MNEMONIC_KXNORQ;
                return ones ? kept : 0;
            }
            if (move.ins.operand_count_visible!=2) break;
            if (ZydisRegisterGetClass(src)==ZYDIS_REGCLASS_MASK) { mask=src; continue; }
            if (gpr_number(src)<0) break;
            integer(pos,src,"mask input: ");
            const auto literal=previous_write(pos,src,move);
            if (literal && !*literal && image.loader_unchanged(path[pos],move.ins.length))
                if (auto value=direct_gpr_literal(move.ins,move.op)) return *value&kept;
            return {};
        }
        unknown("mask value unresolved");
        return {};
    }
    void writer(unsigned pos,const Instruction &op,unsigned operand,unsigned id) {
        const unsigned wanted=live[id];
        auto write=operand==0 ? xmm_write(op.ins,op.op,wanted) : XmmWrite{};
        if (!write.known) write.affected=wanted;
        if (!write.affected) return;
        consume(id,write.affected);
        auto text=decoder.format(op,image.pe.image_base+path[pos]);
        if (write.affected!=15 && (wanted==15 || (write.affected!=1 && write.affected!=3)))
            text+=" ; "+part_name({id,write.affected});
        if (!write.known) {emit(path[pos],std::move(text));unknown("vector inputs unresolved");return;}
        const auto row=out.lines.size();
        emit(path[pos],{});
        if (write.masked)
            if (const auto known=writemask(pos,op.ins.avx.mask.reg)) xmm_copy_mask(op.ins,op.op,*known,write);
        if (write.zero) text+=" ; "+part_name({id,write.zero})+" = 0";
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            auto lanes=write.inputs[i];
            if (!lanes) continue;
            const auto &src=op.op[i];
            if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) memory(pos,op,src,lanes,text);
            if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto src_id=xmm_id(src.reg.value);
            if (src_id>=0) need(static_cast<unsigned>(src_id),lanes);
            else if (src.reg.value>=ZYDIS_REGISTER_AL && src.reg.value<=ZYDIS_REGISTER_R15) integer(pos,src.reg.value,"value: ");
            else unknown("register source unresolved");
        }
        if (row<out.lines.size()) out.lines[row].text=std::move(text);
    }
public:
    XmmTrace(const Decoder &decoder,const Image &image,std::uint32_t entry,std::span<const std::uint32_t> path,
             bool reaches_entry,unsigned limit,OriginScan &scan)
        :decoder(decoder),image(image),entry(entry),path(path),reaches_entry(reaches_entry),limit(limit),scan(scan) {}
    NativeAnswer run(XmmPart part,std::string scope) {
        out.scope=part_name(part)+"; "+scope;
        need(part.id,part.lanes);
        for (unsigned pos=static_cast<unsigned>(path.size());pos && (active || !spills.empty());) {
            --pos;
            Instruction op;
            if (!decoder.read(image,path[pos],op)) {
                ApxWrites effects;
                if (decode_apx_data(image.at(path[pos],true),0,nullptr,&effects).length) {
                    for (auto mask=active&effects.vectors;mask;mask&=mask-1)
                        extended_writer(pos,std::countr_zero(mask),effects.address);
                    if (!spills.empty()) spill_inputs(pos,nullptr);
                    continue;
                }
                unknown("earlier vector sources unresolved");active=0;break;
            }
            if (opaque(op.ins)) {unknown("earlier vector sources unresolved");active=0;break;}
            const auto m=op.ins.mnemonic;
            if (restores_vector_state(m)) {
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
            if (!spills.empty()) spill_inputs(pos,&op);
        }
        std::string incoming;
        for (;active;active&=active-1) {
            const unsigned id=std::countr_zero(active);
            if (!reaches_entry) {scan.xmm_pending.push_back({id,live[id]});continue;}
            if (!incoming.empty()) incoming+=", ";
            incoming+=part_name({id,live[id]});
            if (scan.xmm_bits) continue;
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
// Possible flags on normal completion. An input-independent result does
// not erase the actual read, write, fault or any other use of the operand.
static std::uint32_t producer_states(const Instruction &op) {
    using namespace xref::conditions;
    const auto &ins=op.ins;
    const auto &effects=*ins.cpu_flags;
    auto possible=matching(effects.set_0|effects.set_1,effects.set_1);
    if (ins.mnemonic==ZYDIS_MNEMONIC_NEG) return possible&(cf^zf);
    if (ins.mnemonic==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
        op.op[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.op[2].imm.value.u<=1) return possible&~(of|cf);
    if (ins.operand_count_visible!=2) return possible;
    const auto &a=op.op[0],&b=op.op[1];
    const bool same=a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
        a.reg.value==b.reg.value;
    const auto m=ins.mnemonic;
    if (scalar_compare_width(m)) {
        // A self-comparison can still be unordered, setting CF, PF and ZF.
        const auto ordered=~pf & (same ? zf&~cf : ~(zf&cf));
        return possible & ~(of|sf) & (ordered|(cf&pf&zf));
    }
    const unsigned width=a.size;
    if (width!=8 && width!=16 && width!=32 && width!=64) return possible;
    if (b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
        (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR)) {
        const auto value=b.imm.value.u&fixed_width::low(width);
        return possible & branch::produced(m,width,branch::Facts{}.slice(width),branch::Facts::exact(value),false);
    }
    return binary_states(possible,m,width,b,same);
}

ZyanU32 BranchFlags::scan(const Image &image,std::uint32_t ip,ZyanU32 pending,std::uint32_t *states,
                          const MicroIR *program,const FunctionCode *leaf) {
    const Decoder decoder(nullptr,program,leaf);
    Instruction op;
    if (!decoder.read(image,ip,op)) {
        std::string text;
        const auto apx=decode_apx_data(image.at(ip,true),image.pe.image_base+ip,&text);
        if (!apx.length) { unresolved|=pending; return 0; }
        const auto changed=pending&apx.flags_written;
        const auto established=changed&apx.flags_defined;
        unresolved|=changed&~established;
        if (established) {
            // Preserve the machine writer, including a CCMP predicate
            // and its default flags. It cannot certify a legacy comparison.
            auto it=std::find_if(writers.begin(),writers.end(),[&](const auto &w){return w.line.rva==ip;});
            if (states) *states&=xref::conditions::forget(apx.possible_flags,~established);
            if (it==writers.end()) writers.push_back({{ip,std::move(text)},established,ZYDIS_MNEMONIC_INVALID,apx.enhanced_compare});
            else it->mask|=established;
        }
        return pending&~changed;
    }
    if (opaque(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
        op.ins.meta.category==ZYDIS_CATEGORY_RET || op.ins.meta.category==ZYDIS_CATEGORY_SYSRET) {
        unresolved|=pending;
        return 0;
    }
    const auto &ins=op.ins;
    if (!ins.cpu_flags) return pending;
    const auto flags=MicroOp{&ins,std::span(op.op).first(ins.operand_count),{}}.flags();
    const auto changed=pending&flags.written;
    if (!changed) return pending;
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
    const auto m=ins.mnemonic;
    defined|=shift_or_rotate(m) || carry_rotate(m) || funnel_shift(m);
    const auto established=defined ? changed & flags.replaced & ~flags.undefined : 0u;
    unresolved|=changed&~established;
    if (established) {
        if (states) *states&=xref::conditions::forget(producer_states(op),~established);
        auto it=std::find_if(writers.begin(),writers.end(),[&](const auto &w){return w.line.rva==ip;});
        if (it==writers.end()) writers.push_back({{ip,decoder.format(op,image.pe.image_base+ip)},established,ins.mnemonic});
        else it->mask|=established;
    }
    return pending & ~changed;
}

NativeLine BranchFlags::describe(const Image &image,const Writer &writer,const FloatOperands &values) const {
    auto line=writer.line;
    if (writer.mask!=required) {
        std::string names;
        for (const auto &[bit,name]:{std::pair{ZYDIS_CPUFLAG_CF,"CF"}, {ZYDIS_CPUFLAG_PF,"PF"},
                                    {ZYDIS_CPUFLAG_ZF,"ZF"}, {ZYDIS_CPUFLAG_SF,"SF"}, {ZYDIS_CPUFLAG_OF,"OF"}}) {
            if (!(writer.mask&bit)) continue;
            if (!names.empty()) names+="/";
            names+=name;
        }
        if (!names.empty()) line.text=names+": "+line.text;
    } else if (writers.size()==1 && !unresolved) {
        if (writer.enhanced_compare) {
            if (const auto condition=enhanced_predicate(consumer);!condition.empty())
                line.text+=" ; taken when "+std::string(condition);
        } else if (scalar_compare_width(writer.mnemonic)) {
            const auto cond=float_branch_condition(image,line.rva,consumer,values);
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

namespace {
// The actual caller offsets are inputs to this proof, never properties of
// the callee alone. Merging different addresses forgets the alias and a
// later store through it becomes a barrier. Different stack depths or BP
// save locations cannot establish even a common coordinate system.
struct FrameInput {
    StackTransfer::State state;
    std::int64_t save=Frame::unknown;
    bool valid=true;
    bool merge(const FrameInput &rhs) {
        if (!valid) return false;
        const auto change=state.merge(rhs.state);
        valid=rhs.valid && save==rhs.save && change!=StackTransfer::State::Merge::Incompatible;
        return !valid || change!=StackTransfer::State::Merge::Same;
    }
};

// The union includes the return address and every possible local write.
// Keep the gap before an independently verified caller output disjoint.
// A repeated block can only enlarge the region already charged to it.
std::optional<StackTransfer::FrameEffect> closed_call_frame(const Decoder &outer,const Image &image,
        CalleeProjection &projection,std::uint32_t ip,const ZydisDecodedInstruction &call,
        const StackRegisters *caller,std::int64_t caller_sp) {
    auto &work=projection.work;
    const auto *leaf=projection.read(image,ip,call);
    if (!work.spend(1+(leaf ? static_cast<unsigned>(leaf->ops.size()) : 0)) ||
        !leaf || !projection.complete) return {};
    const auto entry=leaf->ops.begin()->first;
    const auto &cfg=function_cfg(image,*leaf);
    if (cfg.blocks.empty() || cfg.has_extra_entry(entry)) return {};
    const auto &abi=abi_at(image,entry);
    constexpr auto word=std::int64_t(AbiDescriptor::word);
    std::int64_t low=0,high=word,first_out=INT64_MAX,ceiling=abi.entry_stack();
    FrameInput initial;
    if (caller) {
        if (abi.id==AbiId::Unknown || caller_sp==Frame::unknown || caller_sp>0) return {};
        ceiling=word-caller_sp;
        for (const auto id:abi.gprs) {
            const auto &value=caller->values[id];
            if (value.slot()!=Frame::unknown) initial.state.regs.values[id]=value.shifted(word-caller_sp);
        }
    }
    auto decoder=outer;
    decoder.leaf=leaf;
    bool returns=false;
    const auto transfer=[&](unsigned id,FrameInput &input) {
        const auto &block=cfg.blocks[id];
        if (!input.valid || !work.spend(block.last-block.first+1)) return false;
        auto &state=input.state;
        auto &save=input.save;
        auto &sp=state.frame.sp;
        for (unsigned pos=block.first;pos<=block.last;++pos) {
            const auto &line=cfg.instructions[pos];
            Instruction op;
            const auto &ins=op.ins;
            if (!decoder.read(image,line.ip,op) || ins.length!=line.length || opaque(ins)) return false;
            const auto m=ins.mnemonic;
            if (line.flow==Flow::Stop) {
                if (m!=ZYDIS_MNEMONIC_RET || sp || save!=Frame::unknown || ins.operand_count_visible ||
                    ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return false;
                returns=true;
                return true;
            }
            if (line.flow==Flow::Jump || line.flow==Flow::Conditional) {
                if (!ins.raw.imm[0].is_relative || (line.flow==Flow::Conditional && predicate(m).empty()))
                    return false;
                continue;
            }
            if (line.flow!=Flow::Next || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                terminal_instruction(ins,image.pe.subsystem)) return false;
            const bool bp=ins.operand_count_visible && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                          op.op[0].reg.value==ZYDIS_REGISTER_RBP;
            const bool restoring=bp && m==ZYDIS_MNEMONIC_POP;
            if (restoring && (sp!=save || ins.operand_width!=64)) return false;
            const MicroOp micro{&ins,std::span(op.op).first(ins.operand_count),{}};
            if (save==Frame::unknown && micro.gpr(5).written) return false;
            const auto before=sp;
            const auto write=StackTransfer::apply(decoder,image,line.ip,op,state,false,false,nullptr,false);
            if (sp==Frame::unknown || sp>0 || write.bytes<0) return false;
            if (write.bytes) {
                const auto end=write.address+write.bytes;
                const bool own=write.address>=std::min(before,sp)-abi.red_zone && end<=0;
                if (!own) {
                    if (write.address<word || end>ceiling) return false;
                    first_out=std::min(first_out,write.address);
                }
                if (save!=Frame::unknown && write.overlaps(save,save+word)) return false;
                low=std::min(low,write.address);
                high=std::max(high,end);
            }
            if (restoring) save=Frame::unknown;
            if (bp && m==ZYDIS_MNEMONIC_PUSH) {
                if (save!=Frame::unknown || ins.operand_width!=64) return false;
                save=sp;
            }
            if (save!=Frame::unknown && sp>save) return false;
        }
        return block.exit==FunctionCFG::Exit::None;
    };
    const auto count=static_cast<unsigned>(cfg.blocks.size());
    if (count==1 && !cfg.may_repeat) {
        if (!transfer(0,initial)) return {};
    } else {
        bool rejected=false;
        const auto run=[&](unsigned block,FrameInput &input) {
            if (transfer(block,input)) return true;
            rejected=true;
            return false;
        };
        if (!abi_inputs(cfg,0,count,initial,work.remaining,run)) {
            if (!rejected) projection.cacheable=false; // interrupted graph solve
            return {};
        }
    }
    if (!returns) return {};
    using Effect=StackTransfer::FrameEffect;
    Effect result{Effect::Private,low-word,high-low};
    if (first_out>word && first_out!=INT64_MAX && first_out-low<=UINT32_MAX) {
        result.gap_start=static_cast<std::uint32_t>(word-low);
        result.gap_end=static_cast<std::uint32_t>(first_out-low);
    }
    return result;
}
} // namespace

bool win64_private_inputs_safe(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    static const Decoder decoder;
    CalleeProjection projection;
    return !image.sysv_abi() && closed_call_frame(decoder,image,projection,ip,call).has_value();
}

std::optional<OriginScan::StackRead> stack_operand(std::string_view name) {
    if (!name.starts_with("mem") || !name.ends_with("]")) return {};
    name.remove_prefix(3);
    name.remove_suffix(1);
    unsigned bits=0;
    const auto end=name.data()+name.size();
    const auto [bracket,ec]=std::from_chars(name.data(),end,bits);
    if (ec!=std::errc{} || (bits!=8 && bits!=16 && bits!=32 && bits!=64)) return {};
    name.remove_prefix(bracket-name.data());
    const bool frame=name.starts_with("[rbp");
    if (!frame && !name.starts_with("[rsp")) return {};
    name.remove_prefix(4);
    std::int32_t offset=0;
    if (!name.empty()) {
        const bool negative=name.front()=='-';
        if (!negative && name.front()!='+') return {};
        name.remove_prefix(1);
        const bool hex=name.starts_with("0x");
        if (hex) name.remove_prefix(2);
        std::uint32_t value=0;
        const auto [pos,error]=std::from_chars(name.data(),end,value,hex ? 16 : 10);
        if (error!=std::errc{} || pos!=end || value>std::uint32_t(INT32_MAX)+negative) return {};
        offset=static_cast<std::int32_t>(negative ? -std::int64_t(value) : value);
    }
    return OriginScan::StackRead{0,bits,0,offset,false,frame ? ZYDIS_REGISTER_RBP : ZYDIS_REGISTER_RSP};
}

namespace {
std::string stack_bits(std::uint64_t value,unsigned bits) {
    if (bits<64) value&=(UINT64_C(1)<<bits)-1;
    return "u"+std::to_string(bits)+"("+(value<1000 ? std::to_string(value) : "0x"+hex_rva(value))+")";
}

// Follow exact copies on the selected store's own history.
// An implicit, partial or conditional replacement ends the search too.
std::optional<StackOrigin::Store::Literal> stored_literal(
        const Decoder &decoder,const Image &image,std::span<const std::uint32_t> path,
        ZydisRegister reg,unsigned bits,unsigned byte=0,unsigned lanes=0,unsigned extended=32,
        bool field=false) {
    StoredLiteral source{reg,bits};
    const auto requested_lanes=lanes;
    std::optional<std::uint32_t> upper_zero;
    while (!path.empty()) {
        const auto ip=path.back();
        path=path.first(path.size()-1);
        Instruction op;
        if (!decoder.read(image,ip,op)) {
            ApxWrites effects;
            const auto ins=decode_apx_data(image.at(ip,true),image.pe.image_base+ip,nullptr,&effects);
            if (!ins.length) break;
            if (const auto x=xmm_id(source.reg);x>=0) {
                if (!(effects.vectors&(1u<<x))) continue;
                const auto &move=effects.move;
                if (lanes || move.source>=32 || source.bits>64) break;
                if (byte*8>=move.bits) return StackOrigin::Store::Literal{ip,0};
                source.bits=std::min(source.bits,move.bits);
                extended=move.source<16 ? 32 : move.source;
                source.reg=extended<32 ? ZYDIS_REGISTER_NONE :
                    static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+move.source);
                continue;
            }
            const unsigned id=extended<32 ? extended : gpr_number(source.reg);
            if (id>=32) break;
            if (!effects.writes(id)) continue;
            const auto &move=effects.move;
            if (source.reg>=ZYDIS_REGISTER_AH && source.reg<=ZYDIS_REGISTER_BH) {
                if (effects.bits==8 && !effects.zero_upper) continue;
                if (byte || source.bits!=8) break;
                // An EGPR has no name for byte 1. Follow the low word and
                // select its second byte only at the eventual definition.
                source.bits=16;
                byte=1;
            }
            if (!effects.conditional && (effects.zero_upper || effects.bits==32) && byte*8>=effects.bits)
                return StackOrigin::Store::Literal{ip,0};
            if (effects.zero_result && (effects.zero_upper || effects.bits>=32 || effects.bits>=source.bits))
                return StackOrigin::Store::Literal{ip,0};
            if (!move.bits || source.bits>64 || (move.bits<source.bits && move.bits<32)) break;
            source.bits=std::min(source.bits,move.bits);
            if (move.vector<32) {
                source.reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+move.vector);
                extended=32;
                continue;
            }
            if (move.source<32) {
                extended=move.source<16 ? 32 : move.source;
                source.reg=extended<32 ? ZYDIS_REGISTER_NONE :
                    static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+move.source);
                continue;
            }
            auto value=move.immediate;
            if (ins.reference)
                if (const auto rva=image.from_va(*ins.reference)) value=image.fixed_word(*rva,move.bits);
            if (value) return StackOrigin::Store::Literal{ip,(*value&fixed_width::low(source.bits))>>(byte*8)};
            break;
        }
        if (extended<32) {
            if (preserves_extended(op.ins)) continue;
            break;
        }
        if (opaque(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
            op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(op.ins.mnemonic)) break;
        // A high slice of a full vector spill needs its own lane proof.
        // A scalar assignment can preserve those lanes or clear them.
        if (lanes) {
            for (unsigned i=0;i<op.ins.operand_count;++i) {
                const auto &dst=op.op[i];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(dst.reg.value)!=xmm_id(reg) ||
                    !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (i || !op.ins.operand_count_visible || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
                const auto effect=xmm_write(op.ins,op.op,lanes);
                // A split store can supply an unaligned slice of an
                // immutable vector. A later zeroed lane would make the
                // old bytes stale, so require the entire slice here.
                if (bits<=64 && byte*8+bits<=128 && lanes==requested_lanes &&
                    effect.known && !effect.masked && effect.affected==lanes &&
                    xmm_full_copy(op.ins) && xmm_load_copy(op.ins,op.op) &&
                    op.op[1].size==128 && op.op[1].mem.base==ZYDIS_REGISTER_RIP) {
                    const auto addr=xref::static_address(image,ip,op.ins,op.op[1]);
                    if (!addr || *addr>UINT32_MAX-15 || !image.readonly_section(*addr,16)) return {};
                    // Keep the checked word inside the original load,
                    // including a slice ending at its final byte.
                    const unsigned at=std::min(byte,8u);
                    if (const auto value=image.fixed_word(*addr+at,64))
                        return StackOrigin::Store::Literal{ip,*value>>((byte-at)*8)};
                    return {};
                }
                if (!effect.known || effect.masked || (effect.affected&~effect.zero)) return {};
                lanes&=~effect.zero;
                if (!lanes) return StackOrigin::Store::Literal{ip,0};
            }
            continue;
        }
        // A 32-bit copy can define the entire requested high field even
        // when its low input is dynamic. Prefer any existing exact proof
        // and keep this writer only as a fallback for explicit queries.
        if (field && byte>=4 && !upper_zero && op.ins.operand_count_visible==2 &&
            (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || op.ins.mnemonic==ZYDIS_MNEMONIC_MOVZX ||
             op.ins.mnemonic==ZYDIS_MNEMONIC_MOVSX || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA) &&
            op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.op[0].size==32 &&
            op.op[0].actions==ZYDIS_OPERAND_ACTION_WRITE && gpr_number(source.reg)>=0 &&
            gpr_number(op.op[0].reg.value)==gpr_number(source.reg)) upper_zero=ip;
        if (source.trace(image,ip,op.ins,{op.op,op.ins.operand_count})) continue;
        if (source.value) return StackOrigin::Store::Literal{ip,*source.value>>(byte*8)};
        break;
    }
    if (upper_zero) return StackOrigin::Store::Literal{*upper_zero,0};
    return {};
}

// Report the bytes actually queried, including a slice of a wider
// immediate or the sign-extended imm32 of a qword write.
std::optional<StackOrigin::Store> describe_store(const Decoder &decoder,const Image &image,std::uint32_t ip,
    const MemoryDef &w,std::int64_t start,const OriginScan::StackRead &read) {
    if (const auto filled=w.filled(start,read.bits)) {
        const auto value=*filled;
        auto text=stack_bits(value,read.bits)+" ; "+w.fill_name();
        if (!read.offset) text.insert(0,"stack store: ");
        return StackOrigin::Store{{ip,std::move(text)},ZYDIS_REGISTER_NONE,StackOrigin::Store::Literal{ip,value}};
    }
    if (w.source<0) return {};
    auto byte=static_cast<unsigned>(start-w.address);
    Instruction op;
    if (!decoder.read(image,ip,op)) {
        ApxWrites effects;
        std::string text;
        if (!decode_apx_data(image.at(ip,true),image.pe.image_base+ip,&text,&effects).length ||
            !effects.memory) return {};
        const auto move=effects.stored_part(byte);
        if (!move.bits || byte*8+read.bits>move.bits) return {};
        StackOrigin::Store store{{ip,{}},ZYDIS_REGISTER_NONE,{}};
        if (move.immediate) {
            const auto value=(*move.immediate>>(byte*8))&fixed_width::low(read.bits);
            store.literal={{ip,value}};
            if (read.offset) text=stack_bits(value,read.bits);
        } else if (move.vector<32 && read.offset && !byte && (read.bits==32 || read.bits==64)) {
            store.reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+move.vector);
            store.vector_lanes=read.bits==32 ? 1u : 3u;
        } else if (move.source<16) {
            store.reg=register_part(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+move.source),read.bits,byte);
        } else if (move.source<32 && !byte) store.extended=apx_gpr_name(move.source,read.bits);
        // The same PUSH2 address supplies two slots. Name the selected
        // half even if neither incoming register has a known definition.
        if (effects.stack_next<32) {
            text+=" ; from ";
            const bool slice=byte || !std::has_single_bit(read.bits);
            text+=apx_gpr_name(move.source,slice ? 64 : read.bits);
            if (slice) text+="["+std::to_string(byte*8)+".."+std::to_string(byte*8+read.bits-1)+"]";
        }
        if (!read.offset) text.insert(0,"stack store: ");
        store.line.text=std::move(text);
        return store;
    }
    const auto &v=op.op[w.source];
    const bool imm=v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
    if (!imm && v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
    auto reg=imm ? ZYDIS_REGISTER_NONE : register_part(v.reg.value,read.bits,byte);
    unsigned vector_lanes=0;
    std::string text;
    std::optional<StackOrigin::Store::Literal> literal;
    if (imm) {
        if (byte>=8 || !read.bits || read.bits>64) return {};
        literal={{ip,(v.imm.value.u>>(byte*8))&fixed_width::low(read.bits)}};
    }
    if (read.offset && imm) {
        text=stack_bits(literal->value,read.bits);
    } else {
        if ((read.offset || read.vector_load) && !imm && !byte && (read.bits==32 || read.bits==64) &&
            xmm_id(v.reg.value)>=0 && stack_vector_source(op)==w.source) {
            reg=v.reg.value;
            vector_lanes=read.bits==32 ? 1u : 3u;
        }
        text=decoder.format(op,image.pe.image_base+ip);
        if (!read.offset) text.insert(0,"stack store: ");
    }
    return StackOrigin::Store{{ip,std::move(text)},reg,literal,vector_lanes};
}
} // namespace

// Prove the RBP/RSP relation at a history boundary separately from
// proving a stack value. A call may preserve the relation and still
// overwrite memory. No value or register alias is imported from here.
BaseRelation::Step BaseRelation::scan(const Image &image,std::span<const FlowInstruction> code,OriginCache &cache) {
    const Decoder decoder(&cache);
    offset=0;
    bool need_probe=false;
    for (auto it=code.rbegin();it!=code.rend();++it) {
        Instruction op;
        if (!decoder.read(image,it->ip,op)) {
            if (need_probe) return Step::Unknown;
            ApxWrites effects;
            if (decode_apx_data(image.at(it->ip,true),0,nullptr,&effects).length!=it->length ||
                effects.writes(4) || effects.writes(5)) return Step::Unknown;
            continue;
        }
        const auto &ins=op.ins;
        if (ins.length!=it->length || opaque(ins)) return Step::Unknown;
        if (need_probe) {
            // A single block guarantees no jump can bypass this call.
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                const auto target=std::int64_t(it->ip)+ins.length+ins.raw.imm[0].value.s;
                if (!ins.raw.imm[0].is_relative || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_width!=64 || target<=0 || target>UINT32_MAX ||
                    !verified_stack_descent(image,static_cast<std::uint32_t>(target))) return Step::Unknown;
                need_probe=false;
            } else for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=op.op[i];
                if (writes(v,ZYDIS_REGISTER_RAX) || writes(v,ZYDIS_REGISTER_RSP) ||
                    writes(v,ZYDIS_REGISTER_RBP)) return Step::Unknown;
            }
            continue;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (call_to_next(ins)) return Step::Unknown;
            CalleeProjection projection;
            const auto effect=StackTransfer::frame_effect(decoder,image,it->ip,op,Frame{0,0},projection);
            if (effect.kind==StackTransfer::FrameEffect::Private) continue;
            if (effect.kind!=StackTransfer::FrameEffect::Convention) return Step::Unknown;
            assumes_call_frame=true;
            continue;
        }
        if (ins.operand_count_visible==2 && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.op[0].reg.value==ZYDIS_REGISTER_RSP) {
            const auto &src=op.op[1];
            if (ins.mnemonic==ZYDIS_MNEMONIC_AND && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                std::has_single_bit(0-src.imm.value.u)) {
                lower_bound=true;
                continue;
            }
            if (!image.sysv_abi() && ins.mnemonic==ZYDIS_MNEMONIC_SUB &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_RAX) {
                lower_bound=need_probe=true;
                continue;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                src.reg.value==ZYDIS_REGISTER_RBP) return Step::Established;
            if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && stack_address_operand(op,src) &&
                src.mem.base==ZYDIS_REGISTER_RBP && src.mem.index==ZYDIS_REGISTER_NONE) {
                offset-=src.mem.disp.value;
                return Step::Established;
            }
        }
        // RBP can be established before nonvolatile saves and a fixed
        // allocation. Work backwards in coordinates at the block end.
        if (const auto change=fixed_sp_change(op,ZYDIS_REGISTER_RBP)) {
            offset-=*change;
            continue;
        }
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &dst=op.op[i];
            if (writes(dst,ZYDIS_REGISTER_RSP)) return Step::Unknown;
            if (!writes(dst,ZYDIS_REGISTER_RBP)) continue;
            if (i || dst.reg.value!=ZYDIS_REGISTER_RBP || ins.operand_count_visible!=2 ||
                dst.actions!=ZYDIS_OPERAND_ACTION_WRITE) return Step::Unknown;
            const auto &src=op.op[1];
            std::int64_t delta;
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                src.reg.value==ZYDIS_REGISTER_RSP) delta=0;
            else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && stack_address_operand(op,src) &&
                     src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE)
                delta=src.mem.disp.value;
            else if ((ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==64) ||
                     (ins.mnemonic==ZYDIS_MNEMONIC_LEA && stack_address_operand(op,src) &&
                      src.mem.index==ZYDIS_REGISTER_NONE)) {
                // The prologue can save RSP in a scratch register before
                // pushing nonvolatile registers. Reuse only the frame
                // difference proved inside this block, through this MOV/LEA.
                StackTransfer::State state;
                for (const auto &item:code.first(it.base()-code.begin()))
                    StackTransfer::advance(decoder,image,item.ip,state,false,false);
                if (state.frame.sp==Frame::unknown || state.frame.bp==Frame::unknown) return Step::Unknown;
                delta=state.frame.bp-state.frame.sp;
            } else return Step::Unknown;
            offset+=delta;
            return Step::Established;
        }
    }
    return need_probe ? Step::Unknown : Step::Earlier;
}

std::optional<FrameStore> frame_store(const Image &image,std::span<const std::uint32_t> path,
        const OriginScan::StackRead &read,OriginCache &cache) {
    if (read.base!=ZYDIS_REGISTER_RSP || !read.offset || !read.bits || read.bits>64 ||
        read.bits%8 || path.empty()) return {};
    const Decoder decoder(&cache);
    const auto start=std::int64_t(*read.offset),end=start+read.bits/8;
    auto minimum=INT64_MIN;
    for (auto n=static_cast<unsigned>(path.size());n;--n) {
        Instruction op;
        if (!decoder.read(image,path[n-1],op) || opaque(op.ins) ||
            op.ins.meta.category==ZYDIS_CATEGORY_CALL) return {};
        for (unsigned i=0;i<op.ins.operand_count;++i) {
            const auto &v=op.op[i];
            if (writes(v,ZYDIS_REGISTER_RSP) || writes(v,ZYDIS_REGISTER_RBP)) return {};
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (i || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                !frame_slot(v,op.ins.address_width) || !v.size || v.size>64 || v.size%8) return {};
            const auto at=v.mem.disp.value;
            if (v.mem.base==ZYDIS_REGISTER_RBP) {
                minimum=std::max(minimum,end-at);
            } else if (at<end && at+v.size/8>start) {
                if (at>start || at+v.size/8<end || minimum==INT64_MIN) return {};
                return FrameStore{n-1,minimum};
            }
        }
    }
    return {};
}

struct StoreView { bool split=false,fields=false; };
static std::optional<StackOrigin::Store> path_store(const Decoder &decoder,const Image &image,
        std::span<const std::uint32_t> path,const MemoryDef &write,int index,
        std::int64_t start,const OriginScan::StackRead &read,StoreView view={}) {
    auto store=describe_store(decoder,image,path[index],write,start,read);
    if (!store) return {};
    if (store->reg!=ZYDIS_REGISTER_NONE)
        store->literal=stored_literal(decoder,image,path.first(index),store->reg,read.bits);
    else if (!store->extended.empty())
        store->literal=stored_literal(decoder,image,path.first(index),ZYDIS_REGISTER_NONE,read.bits,0,0,
                                      extended_part(store->extended).id);
    const bool unnamed=store->reg==ZYDIS_REGISTER_NONE && store->extended.empty();
    if (!store->literal && write.source>=0 && (unnamed || read.bits<32 || (view.split && store->vector_lanes))) {
        // A whole register can prove a range with no name. A split
        // read can also use part of a wider immutable vector load.
        Instruction op;
        auto byte=unsigned(start-write.address);
        // A high dword of a GPR has no standalone register name. After
        // literal evaluation, trace its container at the store, retaining
        // the exact bit interval. For an XMM, request only touched lanes.
        auto container=[&](ZydisRegister reg) {
            if (!view.fields || !unnamed || store->literal) return;
            if (reg>=ZYDIS_REGISTER_XMM0 && reg<=ZYDIS_REGISTER_XMM31 && byte*8+read.bits<=128) {
                store->vector_lanes=(1u<<((byte*8+read.bits+31)/32))-(1u<<(byte/4));
                store->reg=reg;
            } else if (gpr_number(reg)>=0) store->reg=reg;
        };
        if (!decoder.read(image,path[index],op)) {
            ApxWrites effects;
            if (!decode_apx_data(image.at(path[index],true),0,nullptr,&effects).length) return {};
            const auto move=effects.stored_part(byte);
            if (byte*8+read.bits>move.bits) return {};
            if (move.vector<32) {
                const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+move.vector);
                store->literal=stored_literal(decoder,image,path.first(index),reg,move.bits,byte);
                container(reg);
            } else if (move.source<32) {
                const auto reg=move.source<16 ? static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+move.source) : ZYDIS_REGISTER_NONE;
                store->literal=stored_literal(decoder,image,path.first(index),reg,move.bits,byte,0,
                                              move.source<16 ? 32 : move.source,view.fields);
                if (move.source<16) container(register_part(reg,move.bits));
                else if (view.fields && unnamed && !store->literal) store->extended=apx_gpr_name(move.source,move.bits);
            } else return {};
        } else if (const auto &src=op.op[write.source];
                   src.type==ZYDIS_OPERAND_TYPE_REGISTER && byte*8+read.bits<=src.size) {
            if ((op.op[0].size==32 || op.op[0].size==64) && stack_vector_source(op)==write.source &&
                byte*8+read.bits<=op.op[0].size) {
                store->literal=stored_literal(decoder,image,path.first(index),src.reg.value,op.op[0].size,byte);
            } else if (write.vector_slice && src.size==128 && xmm_id(src.reg.value)>=0) {
                const auto first=byte/4,last=(byte*8+read.bits+31)/32;
                store->literal=stored_literal(decoder,image,path.first(index),src.reg.value,view.split ? read.bits : src.size,byte,
                                              (1u<<last)-(1u<<first));
            } else if (src.size<=64 && gpr_number(src.reg.value)>=0)
                store->literal=stored_literal(decoder,image,path.first(index),src.reg.value,src.size,byte,0,32,view.fields);
            container(src.reg.value);
        }
    }
    if (store->literal && store->literal->ip!=path[index]) {
        store->literal->value&=fixed_width::low(read.bits);
        store->line.text=stack_bits(store->literal->value,read.bits)+" ; from +0x"+hex_rva(store->literal->ip);
    } else if (view.fields && !store->literal && write.bytes>read.bits/8 && (view.split || unnamed) &&
               !(write.source==0 && write.bytes==16)) { // PUSH2 already names its selected source slice.
        const auto offset=(start-write.address)*8;
        store->line.text+=" ; store bits "+std::to_string(offset)+".."+std::to_string(offset+read.bits-1);
    }
    return store;
}

struct StorePart { int pos; unsigned mask; std::uint32_t source; bool update=false; };

// These operations act independently on each byte. A range of
// possible destination addresses cannot stand for a definite write.
static bool stack_bit_update(const Instruction &op,const MemoryDef &write) {
    const auto m=op.ins.mnemonic;
    return (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR) &&
        !(op.ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) && op.ins.operand_count_visible==2 &&
        op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.op[0].actions==ZYDIS_OPERAND_ACTION_READWRITE &&
        write.bytes>0 && write.bytes<=8 && op.op[0].size==8*write.bytes &&
        op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
}

// The requested word has no single literal. Describe each contiguous
// range of live bytes at its own writer. An intervening patch can leave
// two disjoint ranges of one store, with different source bit offsets.
static std::vector<StackOrigin::Store> store_fields(const Decoder &decoder,const Image &image,
        std::span<const std::uint32_t> path,const StackPath &history,std::span<const StorePart> parts,
        std::int64_t start,unsigned bits) {
    std::vector<StackOrigin::Store> fields;
    for (unsigned first=0;first<bits/8;) {
        const auto at=std::ranges::find_if(parts,[&](const auto &part){return part.mask&(1u<<first);});
        if (at==parts.end()) return {};
        const unsigned bytes=std::countr_one(at->mask>>first);
        const unsigned width=bytes*8;
        const OriginScan::StackRead read{0,width,0,static_cast<std::int32_t>(first)};
        auto write=history.writes[at->pos];
        if (write.vector_source) write.source=write.vector_source;
        auto field=path_store(decoder,image,path,write,at->pos,start+first,read,{.split=true,.fields=true});
        if (!field) return {};
        auto &text=field->line.text;
        if (!first) text.insert(0,"low"+std::to_string(width)+": ");
        else if (first*8+width==bits) text.insert(0,"high"+std::to_string(width)+": ");
        else text.insert(0,"bits "+std::to_string(first*8)+".."+std::to_string(first*8+width-1)+": ");
        fields.push_back(std::move(*field));
        first+=bytes;
    }
    return fields;
}

// A wide read may cover several independent stores, or an older store
// patched in the middle. Walk the existing path once, considering only
// still-needed bytes. No write from another predecessor can fill a hole.
static std::optional<StackOrigin::Store> assembled_store(const Decoder &decoder,const Image &image,
        std::span<const std::uint32_t> path,const StackPath &history,int last,
        std::int64_t start,unsigned bits,std::vector<StackOrigin::Store> *fields=nullptr) {
    std::vector<StorePart> parts;
    bool updates=false;
    Instruction op;
    const auto consume=[&](const MemoryTrace::Entry &entry,unsigned take) -> std::optional<unsigned> {
        const auto pos=static_cast<int>(entry.position);
        const auto &write=entry.write;
        if (write.source>=0 || write.vector_source) {
            parts.push_back({pos,take,0});
            return take;
        }
        // A mask leaves the prior byte live unless it fixes every bit.
        if (!fields || !decoder.read(image,path[pos],op) || !stack_bit_update(op,write)) return {};
        parts.push_back({pos,take,0,true});
        updates=true;
        unsigned covered=0;
        for (auto left=take;left;left&=left-1) {
            const auto i=std::countr_zero(left);
            const auto byte=(op.op[1].imm.value.u>>(8*(start+i-write.address)))&255;
            if ((op.ins.mnemonic==ZYDIS_MNEMONIC_AND && !byte) ||
                (op.ins.mnemonic==ZYDIS_MNEMONIC_OR && byte==255)) covered|=1u<<i;
        }
        return covered;
    };
    const MemoryUse use{start,bits,history.at(last).epoch};
    if (!history.writes.cover(last+1,use,consume) || (parts.size()<2 && !updates)) return {};
    // The forward transfer recorded calls and undecodable instructions.
    // A split reload and a direct slot query need the same clean suffix.
    if (!history.call_free(parts.back().pos+1,path.size())) return {};
    // Prove coverage before resolving any registers. An isolated low
    // store (common at call sites) takes the original partial path.
    std::uint64_t value=0;
    for (auto &part:parts) {
        if (part.update) continue;
        const auto first=std::countr_zero(part.mask);
        // Resolve every piece as a direct memory read, even when
        // the original query asked for the destination register.
        const OriginScan::StackRead read{0,8u*(std::bit_width(part.mask)-first),0,first};
        auto write=history.writes[part.pos];
        if (write.vector_source) write.source=write.vector_source;
        const auto store=path_store(decoder,image,path,write,part.pos,start+first,read,{.split=true,.fields=fields!=nullptr});
        if (!store || !store->literal) {
            if (fields && !updates)
                *fields=store_fields(decoder,image,path,history,parts,start,bits);
            return {};
        }
        part.source=store->literal->ip;
        const auto word=store->literal->value<<(8*first);
        for (auto left=part.mask;left;left&=left-1)
            value|=word & (UINT64_C(255)<<(8*std::countr_zero(left)));
    }
    std::string stores;
    auto count=parts.size();
    while (count) {
        const auto &part=parts[--count];
        const auto ip=path[part.pos];
        stores+="+0x"+hex_rva(ip);
        if (part.update) {
            if (!decoder.read(image,ip,op)) return {};
            // Replay in execution order, excluding bytes overwritten
            // by later stores. The read may start inside the operand.
            for (auto left=part.mask;left;left&=left-1) {
                const auto i=std::countr_zero(left);
                const auto offset=start+i-history.writes[part.pos].address;
                const auto mask=UINT64_C(255)<<(8*i);
                const auto operand=((op.op[1].imm.value.u>>(8*offset))&255)<<(8*i);
                if (op.ins.mnemonic==ZYDIS_MNEMONIC_AND) value&=operand|~mask;
                else if (op.ins.mnemonic==ZYDIS_MNEMONIC_OR) value|=operand;
                else value^=operand;
            }
            stores+=" ("+decoder.format(op,image.pe.image_base+ip)+")";
        } else if (part.source!=ip) stores+=" from +0x"+hex_rva(part.source);
        if (count) stores+=",";
    }
    auto text=stack_bits(value,bits)+" ; stores "+stores;
    const auto ip=path[parts.front().pos];
    return StackOrigin::Store{{ip,std::move(text)},ZYDIS_REGISTER_NONE,StackOrigin::Store::Literal{ip,value}};
}

std::optional<StackOrigin> stack_path_origin(const Image &image,std::span<const std::uint32_t> path,
        const OriginScan::StackRead &request,OriginCache &cache,std::int64_t initial_bp,
        StackPortion *portion) {
    auto read=request;
    if (!read.offset || !read.bits || read.bits>64 || path.empty()) return {};
    const Decoder decoder(&cache);
    Frame finish;
    const StackPath history(decoder,image,path,false,true,&finish,initial_bp);
    if (finish.value(read.base)==Frame::unknown) return {};
    const auto start=finish.value(read.base)+*read.offset;
    const auto def=history.find(static_cast<unsigned>(path.size()),start,read.bits,false);
    int index=def.index;
    if (index<0) {
        if (!portion || def.blocking<0) return {};
        index=def.blocking;
        StackOrigin result;
        if (auto whole=assembled_store(decoder,image,path,history,index,start,read.bits,&result.stores)) {
            result.stores.push_back(std::move(*whole));
            return result;
        }
        if (!result.stores.empty()) {
            portion->split=true;
            return result;
        }
        // If the other bytes are unknown, retain the last low part only.
        // A narrow memory store never zeroes its high neighbours.
        const auto &part=history.writes[index];
        if (part.address!=start || (part.bytes!=1 && part.bytes!=2 && part.bytes!=4) ||
            part.bytes*8>read.bits) return {};
        if (part.source<0) {
            Instruction op;
            const auto ip=path[index];
            if (part.bytes!=1 || !decoder.read(image,ip,op) ||
                op.ins.meta.category!=ZYDIS_CATEGORY_SETCC || op.ins.operand_count_visible!=1 ||
                op.op[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.op[0].size!=8 ||
                op.op[0].actions!=ZYDIS_OPERAND_ACTION_WRITE) return {};
            portion->bits=8;
            portion->predicate=true;
            portion->flags=flag_producer(decoder,image,op.ins,path.first(index));
            result.stores.push_back({{ip,decoder.format(op,image.pe.image_base+ip)},ZYDIS_REGISTER_NONE,{}});
            return result;
        }
        read.bits=static_cast<unsigned>(part.bytes)*8;
    }
    auto store=path_store(decoder,image,path,history.writes[index],index,start,read,{.fields=portion!=nullptr});
    if (!store) return {};
    if (portion && read.bits<request.bits) portion->bits=read.bits;
    StackOrigin result;
    result.stores.push_back(std::move(*store));
    return result;
}

// A proved memory definition can be rendered using the instructions
// before it in its own block only. No bytes from other predecessor arms
// are used to infer a constant at the store.
static bool record_store(const Decoder &decoder,const Image &image,std::span<const FlowInstruction> code,
                         unsigned pos,const MemoryDef &write,std::int64_t start,
                         const OriginScan::StackRead &read,StackOrigin &result) {
    if (write.source<0 && !write.fill_width) return false;
    std::optional<StackOrigin::Store> store;
    if (read.offset && pos && write.source>=0) {
        std::vector<std::uint32_t> local;
        local.reserve(pos+1);
        for (const auto &item:code.first(pos+1)) local.push_back(item.ip);
        store=path_store(decoder,image,local,write,static_cast<int>(pos),start,read);
    } else store=describe_store(decoder,image,code[pos].ip,write,start,read);
    if (!store) return false;
    result.stores.push_back(std::move(*store));
    return true;
}

// All paths reaching the same write must agree on the queried part.
// A back edge may visit the load block both as a prefix and in full.
bool StackOrigin::normalize_stores() {
    std::sort(stores.begin(),stores.end(),[](const Store &a,const Store &b) {return a.line.rva<b.line.rva;});
    for (std::size_t i=1;i<stores.size();++i) {
        const auto &a=stores[i-1],&b=stores[i];
        if (a.line.rva==b.line.rva && (a.line.text!=b.line.text || a.reg!=b.reg || a.extended!=b.extended ||
            a.vector_lanes!=b.vector_lanes)) return false;
    }
    stores.erase(std::unique(stores.begin(),stores.end(),[](const Store &a,const Store &b) {
        return a.line.rva==b.line.rva;
    }),stores.end());
    return true;
}

StackOrigin::Step StackOrigin::preceding(const Image &image,std::span<const FlowInstruction> code,
        const FlowInstruction *load,const OriginScan::StackRead &read,OriginCache &cache,std::int64_t &slot) {
    // RSP is zero at *this* block's entry. No register alias, frame
    // pointer or assumption about a function argument is inherited.
    const Decoder decoder(&cache);
    StackPrefix prefix;
    StackTransfer::State state;
    prefix.extend(decoder,image,code,state,{true,read.offset || read.vector_load,StackPrefix::Mode::Path});
    const auto &frame=prefix.after;
    assumes_call_frame|=frame.assumes_call_frame;
    if (load && !read.offset) {
        slot=Frame::unknown;
        StackTransfer::advance(decoder,image,load->ip,state,true,read.vector_load,&slot);
        if (slot==Frame::unknown) return Step::Unknown;
        slot+=read.byte;
    } else {
        const auto base=frame.value(load ? read.base : ZYDIS_REGISTER_RSP);
        if (base==Frame::unknown) return Step::Unknown;
        slot=base+(load ? *read.offset+std::int64_t(read.byte) : slot);
    }
    const auto &writes=prefix.writes;
    const auto match=writes.reaching(static_cast<unsigned>(code.size()),{slot,read.bits,frame.epoch});
    if (match.overlap==AliasClass::NoAlias)
        return frame.entry_coordinates ? Step::Earlier : Step::Unknown;
    if (match.overlap!=AliasClass::MustAlias) return Step::Unknown;
    return record_store(decoder,image,code,match.position,writes[match.position],slot,read,*this)
        ? Step::Stored : Step::Unknown;
}

// A normal lookup borrows the graph, including its predecessor lists and
// instruction IDs. Single paths and exceptional prefixes supply explicit
// block slices. An unwind prefix never appears in a normal lookup.
struct StackRegion {
    const FunctionCFG *cfg;
    std::span<const StackBlock> prefixes;
    unsigned use,load;
    std::span<const FlowInstruction> code(unsigned id) const {
        if (!cfg) return prefixes[id].code;
        const auto &b=cfg->blocks[id];
        return cfg->instructions.subspan(b.first,b.last+1-b.first);
    }
    std::span<const unsigned> parents(unsigned id) const {
        return cfg ? cfg->predecessors(id) : std::span(prefixes[id].parents);
    }
    bool unwinds(unsigned id) const { return !cfg && prefixes[id].unwinds; }
};

// Only the evidence view may look behind an unknown alias. A known
// overlap, including a partial overwrite, still stops that path.
static bool earlier_barrier(const Decoder &decoder,const Image &image,const FlowInstruction &op,
        const MemoryDef &write,bool unwinds,std::int64_t start,EarlierStackWrites &earlier,bool &crossed) {
    if (op.flow==Flow::Call) {
        if (unwinds) {
            const auto &abi=image.sysv_abi() ? sysv64_abi : win64_abi;
            if (start<write.address+abi.shadow) return false;
            crossed=true;
        }
        earlier.calls.push_back(op.ip);
        return true;
    }
    Instruction ins;
    if (!decoder.read(image,op.ip,ins)) return false;
    for (unsigned k=0;k<ins.ins.operand_count_visible;++k) {
        if (ins.op[k].type!=ZYDIS_OPERAND_TYPE_MEMORY || !(ins.op[k].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
            continue;
        earlier.aliases.push_back({op.ip,"may alias: "+decoder.format(ins,image.pe.image_base+op.ip)});
        return true;
    }
    return false;
}

// One plan per demanded block and input mode. The CFG owns every
// persistent plan. Retain indices, offsets and sparse definitions only,
// so neither decoded data nor pointers into a caller's graph escape.
struct StackPlan : StackPrefix {
    struct Range {
        unsigned block,first,end;
    };
    struct Definition {
        unsigned block;
        MemoryTrace::Entry effect;
    };
    unsigned initial=FunctionCFG::absent;
    unsigned cost=0;
    bool cycle=false;
    std::vector<Range> ranges;
    std::vector<Definition> definitions;
    // Acyclic use blocks extend only through the latest demanded
    // instruction. Cyclic use blocks also supply their full exit.
    State tail;
    std::size_t heap_bytes() const {
        return ranges.capacity()*sizeof(Range)+definitions.capacity()*sizeof(Definition)+
            writes.heap_bytes()+coordinates.capacity()*sizeof(Coordinate)+cuts.capacity()*sizeof(unsigned)+
            tail.regs.extended.capacity()*sizeof(StackValue);
    }
    static bool charge(unsigned &remaining,std::size_t amount) {
        if (amount>remaining) { remaining=0; return false; }
        remaining-=static_cast<unsigned>(amount);
        return true;
    }

    bool prepare(const Decoder &decoder,const Image &image,std::uint32_t entry,const StackRegion &region,
                 bool vectors,bool earlier,unsigned &remaining) {
        const auto budget=remaining;
        struct Node {
            unsigned id;
            std::span<const FlowInstruction> code;
            std::vector<unsigned> children;
            MemoryTrace writes;
            bool seen=false,queued=false;
        };
        // Select the predecessor closure without copying predecessor lists.
        std::vector<Node> nodes;
        std::unordered_map<unsigned,unsigned> indices;
        const auto select=[&](unsigned id) {
            const auto [it,fresh]=indices.try_emplace(id,static_cast<unsigned>(nodes.size()));
            if (fresh) nodes.push_back({id,region.code(id)});
            return it->second;
        };
        select(region.use);
        std::size_t prior=0;
        for (unsigned i=0;i<nodes.size();++i) {
            const auto id=nodes[i].id;
            const auto code=nodes[i].code;
            if (code.empty() || (region.unwinds(id) && (!earlier || !i || code.back().flow!=Flow::Call))) return false;
            if (code.front().ip==entry) initial=id;
            const auto parents=region.parents(id);
            if (region.cfg) {
                if (region.cfg->external(id) || region.cfg->call_entry(id,entry)) return false;
                if (!charge(remaining,parents.size()+1)) return false;
            }
            if (i) prior+=code.size();
            if (prior>remaining) { remaining=0; return false; }
            for (auto p:parents) {
                if (!region.cfg && p>=region.prefixes.size()) return false;
                const auto source=select(p);
                nodes[source].children.push_back(i);
            }
        }
        cycle=!nodes.front().children.empty();
        if (prior+(cycle ? nodes.front().code.size() : region.load+1)>remaining) {
            remaining=0;
            return false;
        }
        if (initial==FunctionCFG::absent) return false;

        // Joins can only lose a frame pointer or register alias. Replays
        // replace the sparse definitions and pay the full instruction cost.
        std::priority_queue<unsigned> pending;
        const auto enqueue=[&](unsigned i) {
            if (!nodes[i].queued && (i || cycle)) {
                nodes[i].queued=true;
                pending.push(i);
            }
            nodes[i].seen=true;
        };
        for (unsigned i=0;i<nodes.size();++i)
            if (nodes[i].code.front().ip==entry) enqueue(i);
        std::vector<State> inputs(nodes.size());
        while (!pending.empty()) {
            const auto i=pending.top();
            pending.pop();
            auto &node=nodes[i];
            node.queued=false;
            node.writes.clear();
            auto state=inputs[i];
            if (!charge(remaining,node.code.size()+node.children.size())) return false;
            if (!i) {
                tail=state;
                through=0;
                coordinates.clear();
                writes.clear();
                extend(decoder,image,node.code,tail,{true,vectors,earlier ? Mode::Unwind : Mode::Graph});
                if (!valid) return false;
                state=tail;
            } else for (unsigned n=0;n<node.code.size();++n) {
                if (region.unwinds(node.id) && n+1==node.code.size()) {
                    // Keep only the hypothetical caller RSP. Normal-return
                    // summaries and register aliases do not survive unwind.
                    state.regs={};
                    state.frame.bp=Frame::unknown;
                    state.frame.assumes_call_frame=true;
                    node.writes.append(n,{state.frame.sp,-1});
                } else if (!transfer(decoder,image,node.code[n].ip,n,state,node.writes,
                                     {true,vectors,earlier ? Mode::Unwind : Mode::Graph})) return false;
            }
            for (auto child:node.children) {
                if (!nodes[child].seen) {
                    inputs[child]=state;
                    enqueue(child);
                    continue;
                }
                const auto change=inputs[child].merge(state);
                if (change==State::Merge::Incompatible) return false;
                if (change==State::Merge::Changed) enqueue(child);
            }
        }
        if (!nodes.front().seen) return false;
        if (!cycle) tail=std::move(inputs.front());
        for (unsigned i=1;i<nodes.size();++i) {
            const auto &node=nodes[i];
            if (!node.seen) return false;
            const auto first=static_cast<unsigned>(definitions.size());
            for (const auto &item:node.writes.entries()) definitions.push_back({node.id,item});
            ranges.push_back({node.id,first,static_cast<unsigned>(definitions.size())});
        }
        std::ranges::sort(ranges,{},&Range::block);
        cost=budget-remaining;
        return true;
    }
    std::optional<StackOrigin> query(const Decoder &decoder,const Image &image,std::uint32_t entry,
            const StackRegion &region,const OriginScan::StackRead &read,bool vectors,
            unsigned &remaining,EarlierStackWrites *earlier) {
        if (!cycle) {
            // Charge the original prefix even for an earlier use served
            // entirely by a warm plan. Do not inspect an undemanded suffix.
            if (!charge(remaining,region.load+1)) return {};
            extend(decoder,image,region.code(region.use).first(region.load+!read.offset),tail,
                   {true,vectors,earlier ? Mode::Unwind : Mode::Graph});
            if (!valid && region.load>=through) return {};
        }
        const auto frame=at(region.load);
        const auto base=read.offset ? frame.value(read.base) : frame.memory;
        if (base==Frame::unknown) return {};
        const MemoryUse use{base+read.offset.value_or(0)+read.byte,read.bits,frame.epoch};
        if (earlier && (use.end()>0 || read.bits>64)) return {};

        // A use sees only writes in its prefix. A back edge sees the
        // entire block. The sparse transfer visits no register-only ops.
        const auto first=static_cast<unsigned>(definitions.size());
        const auto effect=[&](unsigned pos) -> std::pair<unsigned,const MemoryTrace::Entry &> {
            if (pos<first) return {definitions[pos].block,definitions[pos].effect};
            return {region.use,writes.entries()[pos-first]};
        };
        const BraunSSA::View projection{
            region.use,first+static_cast<unsigned>(writes.before(region.load).size()),initial,
            [&](unsigned id) {
                if (id==region.use) return std::pair{first,first+static_cast<unsigned>(writes.entries().size())};
                const auto it=std::ranges::lower_bound(ranges,id,{},&Range::block);
                return std::pair{it->first,it->end};
            },
            [&](unsigned id){ return region.parents(id); },
            // Distinct exceptional prefixes may start at the same entry.
            [&](unsigned id){ return !region.cfg && id!=initial && region.code(id).front().ip==entry; }
        };
        bool crossed=false;
        const MemorySSA ssa(projection,remaining,use,[&](unsigned pos) -> MemoryDef {
            const auto [id,item]=effect(pos);
            if (earlier && item.write.bytes<0) {
                const auto code=region.code(id);
                if (earlier_barrier(decoder,image,code[item.position],item.write,
                                    region.unwinds(id) && item.position+1==code.size(),
                                    use.address,*earlier,crossed)) return {};
            }
            return item.write;
        });
        if (ssa.bounded() || (earlier && !crossed)) return {};
        const auto sources=ssa.sources();
        if (sources.unresolved) return {};
        StackOrigin result;
        result.assumes_call_frame=frame.assumes_call_frame;
        if (sources.from_entry) {
            if (earlier || use.epoch || !sources.writers.empty()) return {};
            const auto arg=StackPath::argument_slot(use.address,read.bits,image.sysv_abi());
            if (!arg) return {};
            result.incoming=StackPath::argument_text(image,entry,arg,use.address,true);
            result.incoming_address=use.address;
        } else {
            for (auto pos:sources.writers) {
                const auto [id,item]=effect(pos);
                if (!record_store(decoder,image,region.code(id),item.position,item.write,use.address,read,result)) return {};
            }
            if (result.stores.empty() || !result.normalize_stores()) return {};
        }
        return result;
    }
};

// Evict by retained bytes as well as recency. An oversized plan still
// answers its current query. Entries never retain an Image or graph span.
struct StackCache {
    struct Key {
        std::uint32_t entry;
        unsigned block;
        bool vectors;
        bool operator==(const Key &) const=default;
    };
    struct Entry {
        Key key;
        StackPlan plan;
        std::size_t bytes() const { return sizeof(*this)+2*sizeof(void *)+plan.heap_bytes(); }
    };
    std::list<Entry> recent;
    std::size_t bytes=0;
    // Detach an active plan. A nested lookup can neither move it to a
    // different key nor evict it while the prefix is being extended.
    bool take(Key key,std::list<Entry> &active) {
        auto it=std::ranges::find(recent,key,&Entry::key);
        if (it==recent.end()) return false;
        bytes-=it->bytes();
        active.splice(active.begin(),recent,it);
        return true;
    }
    void retain(std::list<Entry> &active) {
        recent.splice(recent.begin(),active);
        bytes+=recent.front().bytes();
        while (bytes>1024*1024 || recent.size()>64) {
            bytes-=recent.back().bytes();
            recent.pop_back();
        }
    }
};

StackCache &FunctionCFG::stack_cache() const {
    if (!stack) stack=std::make_shared<StackCache>();
    return *stack;
}
std::size_t FunctionCFG::stack_bytes() const {
    return stack ? sizeof(StackCache)+stack->bytes+2*sizeof(void *) : 0;
}

static std::optional<StackOrigin> stack_definitions(const Image &image,std::uint32_t entry,const StackRegion &region,
        const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache,EarlierStackWrites *earlier=nullptr) {
    if ((!region.cfg && region.prefixes.empty()) || !read.bits || read.bits%8 ||
        region.load>=region.code(region.use).size()) return {};
    const Decoder decoder(&cache,region.cfg ? &region.cfg->micro_ir() : nullptr);
    const bool vectors=read.offset || read.vector_load;
    if (!region.cfg) {
        // Exceptional evidence and caller-supplied paths have no frozen
        // graph owner and never participate in a normal plan's cache.
        StackPlan local;
        if (!local.prepare(decoder,image,entry,region,vectors,earlier!=nullptr,remaining)) return {};
        return local.query(decoder,image,entry,region,read,vectors,remaining,earlier);
    }

    auto &owner=region.cfg->stack_cache();
    const StackCache::Key key{entry,region.use,vectors};
    std::list<StackCache::Entry> active;
    if (owner.take(key,active)) {
        if (!StackPlan::charge(remaining,active.front().plan.cost)) { owner.retain(active); return {}; }
    } else {
        active.push_back({key,{}});
        if (!active.front().plan.prepare(decoder,image,entry,region,vectors,false,remaining)) return {};
    }
    auto result=active.front().plan.query(decoder,image,entry,region,read,vectors,remaining,nullptr);
    owner.retain(active);
    return result;
}

std::optional<StackOrigin> stack_origin(const Image &image,const FunctionCFG &cfg,std::uint32_t entry,
        std::uint32_t ip,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache) {
    const auto pos=cfg.index_at(ip);
    if (pos==FunctionCFG::absent) return {};
    const auto block=cfg.owner[pos];
    return stack_definitions(image,entry,{&cfg,{},block,pos-cfg.blocks[block].first},read,remaining,cache);
}

std::optional<StackOrigin> stack_origin(const Image &image,std::uint32_t entry,std::span<const StackBlock> blocks,
                                        unsigned load,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache) {
    return stack_definitions(image,entry,{nullptr,blocks,0,load},read,remaining,cache);
}

std::optional<EarlierStackWrites> earlier_stack_writes(const Image &image,std::uint32_t entry,
        std::span<const StackBlock> blocks,unsigned load,const OriginScan::StackRead &read,
        unsigned &remaining,OriginCache &cache) {
    EarlierStackWrites out;
    auto trace=stack_definitions(image,entry,{nullptr,blocks,0,load},read,remaining,cache,&out);
    if (!trace || trace->stores.empty()) return {};
    out.stores=std::move(trace->stores);
    std::ranges::sort(out.aliases,{},&NativeLine::rva);
    out.aliases.erase(std::unique(out.aliases.begin(),out.aliases.end(),
        [](const auto &a,const auto &b){return a.rva==b.rva;}),out.aliases.end());
    std::ranges::sort(out.calls);
    out.calls.erase(std::unique(out.calls.begin(),out.calls.end()),out.calls.end());
    return out;
}

bool direct_call_preserves(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,ZydisRegister reg,
                           bool allow_abi) {
    static const Decoder decoder;
    const auto effect=call_effect(decoder,image,ip,call,reg,0,nullptr,nullptr,0,allow_abi);
    return effect==CallEffect::Preserved || (allow_abi && effect==CallEffect::Convention);
}

std::optional<LoopEffect> induction_effect(const Image &image,const FunctionCFG &cfg,
        std::uint32_t entry,unsigned header,std::string_view reg,unsigned &remaining) {
    static const Decoder decoder;
    const auto wanted=gpr(reg),root=parent(wanted);
    const auto width=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
    const unsigned id=gpr_number(root);
    if (root==ZYDIS_REGISTER_RSP || id>=16 || (width!=32 && width!=64)) return {};
    const SSARegister key{SSARegister::Bank::Gpr,id,fixed_width::low(width)};
    const auto &ir=cfg.micro_ir();
    const auto proof=BraunSSA::recurrence(cfg,entry,header,remaining,[&](unsigned pos){
        const auto &item=cfg.instructions[pos];
        const auto op=ir.read(image,item.ip,item.length);
        using Step=BraunSSA::Step;
        if (!op || micro::opaque(*op.ins)) return Step::Barrier;
        if (item.flow==Flow::Call)
            return call_to_next(*op.ins) || call_effect(decoder,image,item.ip,*op.ins,root)==CallEffect::Preserved
                ? Step::Pass : Step::Barrier;
        return key.access(op).written ? Step::Write : Step::Pass;
    });
    if (!proof) return {};
    LoopEffect effect{proof->header,proof->initial,{}};
    if (proof->position==FunctionCFG::absent) return effect;
    const auto &item=cfg.instructions[proof->position];
    const auto op=ir.read(image,item.ip,item.length);
    if (!op || op.operands.empty()) return {};
    const auto operands=op.operands;
    if (!writes(operands[0],root) || operands[0].reg.value!=wanted ||
        (operands[0].actions & ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
    for (const auto &extra:operands.subspan(1)) if (writes(extra,root)) return {};
    const auto m=op.ins->mnemonic;
    if (m!=ZYDIS_MNEMONIC_INC && m!=ZYDIS_MNEMONIC_DEC && operands.size()<2) return {};
    std::int64_t stride;
    std::string expr(reg);
    if ((m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SHL) && operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto count=operands[1].imm.value.u & (width==64 ? 63 : 31);
        expr+=(m==ZYDIS_MNEMONIC_SHR ? " >>= " : " <<= ")+std::to_string(count);
    } else {
        if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) stride=m==ZYDIS_MNEMONIC_INC ? 1 : -1;
        else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            stride=static_cast<std::int32_t>(operands[1].imm.value.u);
            if (m==ZYDIS_MNEMONIC_SUB) stride=-stride;
        } else if (m==ZYDIS_MNEMONIC_LEA && op.ins->address_width>=width &&
                   operands[1].type==ZYDIS_OPERAND_TYPE_MEMORY && parent(operands[1].mem.base)==root &&
                   operands[1].mem.index==ZYDIS_REGISTER_NONE) stride=operands[1].mem.disp.value;
        else return {};
        expr+=(stride<0 ? " -= " : " += ")+std::to_string(stride<0 ? -stride : stride);
    }
    effect.update=NativeLine{item.ip,std::move(expr)};
    return effect;
}

namespace {
// Require all reachable normal blocks to agree on frame depth. A
// successful effect says what can change on return, never that every
// path terminates or that any particular value was stored.
static constexpr unsigned leaf_byte_limit=16384;
struct StackBounds {
    static constexpr unsigned levels=3;
    std::array<std::uint32_t,levels> active{};
    unsigned budget=256;
    unsigned depth=0,top=8;
    bool all_below=false;
    bool require_readonly=false;
};

enum class EffectUse { Inputs, Origin, Selector, Exit, Stack, Private };
struct EffectQuery {
    EffectUse use;
    StackBounds *bounds=nullptr;
    unsigned level=0;
    unsigned *cost=nullptr,*unused_vectors=nullptr;
    const FunctionCode *frozen=nullptr;
    unsigned credit() const {
        if (bounds) return bounds->budget;
        return use==EffectUse::Origin ? 4096u : DirectLeafCache::max_work-1;
    }
    bool tables() const {return use==EffectUse::Selector || use==EffectUse::Stack;}
};

using LeafEffect=OriginCache::Data::Leaf;
static LeafEffect local_effects(const Decoder &,const Image &,DirectBody,EffectQuery);
struct CallFootprint {
    const Decoder &decoder;
    const Image &image;
    DirectBody body;
    EffectQuery query;
    unsigned changed=1u<<4,unused=15,calls=0;
    bool returns=false,stores=false,stack_address=false;
    struct Depth {
        int value=0;
        bool merge(Depth source) {
            if (value<0 || value==source.value) return false;
            value=-1;
            return true;
        }
    };
    bool nested(std::uint32_t ip,const Instruction &op,int depth,bool tail) {
        const auto &ins=op.ins;
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
            (!tail && (call_to_next(ins) || second_return(image,ip,ins)))) return false;
        auto *bounds=query.bounds;
        if (!bounds) {
            const auto &abi=image.sysv_abi() ? sysv64_abi : win64_abi;
            if (tail || query.use!=EffectUse::Selector || ++calls>4 || !abi.call_frame(-std::int64_t(depth)) ||
                !ins.raw.imm[0].is_relative) return false;
            const auto kept=direct_leaf_untouched(image,ip,ins);
            if (!kept) return false;
            changed|=~kept;
            stores=true;
            return true;
        }
        // A sibling reuses the return slot. A nested CALL requires its
        // own homes and pushes a separate return address.
        if (tail ? depth!=0 : !win64_abi.call_frame(-std::int64_t(depth))) return false;
        auto child=*bounds;
        child.depth=0;
        child.top=8;
        if (runtime_write(decoder,image,ip,op,bounds->require_readonly)==RuntimeWrite::Read) {
            child.top=win64_abi.entry_stack();
            child.all_below=true;
            changed|=win64_abi.volatile_gpr|(win64_abi.volatile_xmm<<16);
        } else {
            const auto callee=direct_body(image,ip,ins,leaf_byte_limit);
            if (!callee || image.go_code(callee->start) || (tail && !image.function_range(callee->start))) return false;
            const auto effect=local_effects(decoder,image,*callee,{EffectUse::Stack,&child,query.level+1});
            if (!effect.untouched || effect.stores) return false;
            changed|=~effect.untouched;
        }
        bounds->budget=child.budget;
        bounds->all_below|=child.all_below;
        if (tail) {
            bounds->top=std::max(bounds->top,child.top);
            bounds->depth=std::max(bounds->depth,child.depth);
            returns=true;
        } else {
            if (child.top>unsigned(depth)+8) return false;
            bounds->depth=std::max(bounds->depth,unsigned(depth)+8+child.depth);
        }
        return true;
    }
    bool data(std::uint32_t ip,const Instruction &op,int &depth) {
        const auto cat=op.ins.meta.category;
        const bool tail_exit=query.use==EffectUse::Exit;
        auto *bounds=query.bounds;
        if (const auto delta=fixed_sp_change(op,ZYDIS_REGISTER_NONE)) {
            if (tail_exit || depth-*delta<0 || depth-*delta>4096) return false;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_POP)
                changed|=1u<<(op.op[0].reg.value-ZYDIS_REGISTER_RAX);
            depth=static_cast<int>(depth-*delta);
            return true;
        }
        // REP STOS has hidden register operands and a possible store
        // through RDI. The full decoder supplies these to the same checks
        // as explicit memory writes, even if the count could be zero.
        const auto m=op.ins.mnemonic;
        const bool fill=op.ins.address_width==64 && (op.ins.attributes&ZYDIS_ATTRIB_HAS_REP) &&
            (m==ZYDIS_MNEMONIC_STOSB || m==ZYDIS_MNEMONIC_STOSW ||
             m==ZYDIS_MNEMONIC_STOSD || m==ZYDIS_MNEMONIC_STOSQ);
        // For an exit we check only register and memory effects, never
        // model lane values or propagate a callee's vector arguments.
        const bool vector_exit=tail_exit && (cat==ZYDIS_CATEGORY_AVX512 || cat==ZYDIS_CATEGORY_KMASK ||
            cat==ZYDIS_CATEGORY_BROADCAST || cat==ZYDIS_CATEGORY_VEX);
        // The footprint does not require a defined numerical result
        // (e.g. BSF on zero). Still inspect every implicit destination,
        // including both outputs of MULX. Never treat indexed bit-string
        // updates as ordinary writes of their nominal operand size.
        const bool bits=cat==ZYDIS_CATEGORY_BMI1 || cat==ZYDIS_CATEGORY_BMI2 ||
            cat==ZYDIS_CATEGORY_LZCNT || cat==ZYDIS_CATEGORY_TBM || m==ZYDIS_MNEMONIC_BT ||
            m==ZYDIS_MNEMONIC_BSF || m==ZYDIS_MNEMONIC_BSR;
        if (restores_vector_state(m) || (!tracked_leaf_op(op.ins,false) && !vector_exit && !bits &&
            cat!=ZYDIS_CATEGORY_PREFETCH && cat!=ZYDIS_CATEGORY_PREFETCHWT1 && !fill))
            return false;
        const MicroOp micro{&op.ins,std::span(op.op).first(op.ins.operand_count),{}};
        const auto gprs=micro.gprs();
        if (gprs.written&(1u<<4)) return false;
        changed|=gprs.written;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) changed|=0xffff0000u;
        for (unsigned j=0;j<op.ins.operand_count;++j) {
            const auto &v=op.op[j];
            if (query.unused_vectors && unused && (v.type==ZYDIS_OPERAND_TYPE_REGISTER ||
                                              v.type==ZYDIS_OPERAND_TYPE_MEMORY)) {
                const auto id=xmm_id(v.type==ZYDIS_OPERAND_TYPE_REGISTER ? v.reg.value : v.mem.index);
                if (id>=0 && id<4) unused&=~(1u<<id);
            }
            const auto write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (parent(v.reg.value)==ZYDIS_REGISTER_RSP) stack_address=true;
                if (write) {
                    const auto id=xmm_id(v.reg.value);
                    if (id>=0 && id<16) changed|=1u<<(16+id);
                }
            } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (tail_exit && write) return false;
                if (write && local_frame_write(op,v,-depth)) continue;
                if (bounds && write) {
                    if (fixed_data_write(image,ip,op,v)) continue;
                    if (v.mem.base!=ZYDIS_REGISTER_RSP || !frame_slot(v,op.ins.address_width) ||
                        !v.size || (v.size&7) || (m!=ZYDIS_MNEMONIC_MOV && !fixed_memory_update(op.ins) &&
                        !xmm_store_copy(op.ins,op.op))) return false;
                    const auto slot=v.mem.disp.value-depth;
                    if (slot<AbiDescriptor::word || slot+v.size/8>win64_abi.entry_stack()) return false;
                    bounds->top=std::max(bounds->top,static_cast<unsigned>(slot+v.size/8));
                    continue;
                }
                if (parent(v.mem.base)==ZYDIS_REGISTER_RSP && (write || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA))
                    stack_address=true;
                if (!write || fixed_data_write(image,ip,op,v)) continue;
                if (v.mem.base<ZYDIS_REGISTER_RAX || v.mem.base>ZYDIS_REGISTER_R15 ||
                    v.mem.base==ZYDIS_REGISTER_RBP || op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) return false;
                stores=true;
            }
        }
        return true;
    }
    bool transfer(const FunctionCFG &cfg,unsigned id,Depth &state) {
        const auto &b=cfg.blocks[id];
        auto &depth=state.value;
        if (depth<0) return false;
        for (unsigned i=b.first;i<=b.last;++i) {
            const auto &line=cfg.instructions[i];
            const auto ip=line.ip;
            if (query.bounds) query.bounds->depth=std::max(query.bounds->depth,unsigned(depth));
            Instruction op;
            if (!decoder.read(image,ip,op) || opaque(op.ins) || op.ins.length!=line.length) return false;
            const auto &ins=op.ins;
            const auto cat=ins.meta.category;
            const auto &rel=ins.raw.imm[0];
            if (line.flow==Flow::Stop) {
                if (depth || ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_count_visible || ins.operand_width!=64) return false;
                returns=true;
                return true;
            }
            if (line.flow==Flow::Call) {
                if (cat!=ZYDIS_CATEGORY_CALL || !nested(ip,op,depth,false)) return false;
                continue;
            }
            if (line.flow==Flow::Jump || line.flow==Flow::Conditional) {
                if (!rel.is_relative || std::int64_t(ip)+line.length+rel.value.s!=line.target) return false;
                if (line.flow==Flow::Conditional) {
                    if (cat!=ZYDIS_CATEGORY_COND_BR || !b.split() || predicate(ins.mnemonic).empty()) return false;
                } else {
                    if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP) return false;
                    if (b.taken==FunctionCFG::absent)
                        return b.exit==FunctionCFG::Exit::Tail && nested(ip,op,depth,true);
                }
                continue;
            }
            if (line.flow==Flow::IndirectJump) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || rel.is_relative) return false;
                if (b.exit==FunctionCFG::Exit::None) return query.tables();
                return op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.op[0].mem.base==ZYDIS_REGISTER_RIP &&
                    nested(ip,op,depth,true);
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || terminal_instruction(ins,image.pe.subsystem) ||
                !data(ip,op,depth)) return false;
        }
        return b.exit==FunctionCFG::Exit::None;
    }
    LeafEffect solve(const FunctionCFG &cfg,unsigned credit) {
        if (cfg.blocks.empty() || cfg.has_extra_entry(body.start) || cfg.instructions.front().ip!=body.start ||
            std::uint64_t(cfg.instructions.back().ip)+cfg.instructions.back().length>body.start+body.size) return {};
        // The only meet is equality. An input can only become invalid,
        // so every successful transfer is performed once, including in
        // a non-returning cycle. An incompatible join aborts the proof.
        const auto count=static_cast<unsigned>(cfg.blocks.size());
        unsigned visited=0;
        const auto run=[&](unsigned id,Depth &state) {
            ++visited;
            return transfer(cfg,id,state);
        };
        if (count==1 && !cfg.may_repeat) {
            Depth initial;
            if (!run(0,initial)) return {};
        } else if (!abi_inputs(cfg,0,count,Depth{},credit,run)) return {};
        if (visited!=count || !returns ||
            (stores && (stack_address || !image.readonly_section(body.start,body.size,true)))) return {};
        if (query.unused_vectors) *query.unused_vectors=unused;
        return {~changed,stores};
    }
};

static LeafEffect local_effects(const Decoder &decoder,const Image &image,DirectBody body,EffectQuery query) {
    const auto credit=query.credit();
    if (!credit || !body.size || body.size>leaf_byte_limit || body.extra_entry) return {};
    if (auto *bounds=query.bounds) {
        if (query.level>=StackBounds::levels) return {};
        if (bounds->require_readonly && !image.readonly_section(body.start,body.size,true)) return {};
        for (unsigned i=0;i<query.level;++i) if (bounds->active[i]==body.start) return {};
        bounds->active[query.level]=body.start;
    }
    // One unit per physical instruction, including a decoded but rejected
    // prefix. A cached summary or borrowed CFG owes the same cost.
    const auto charge=[&](unsigned size) {
        const auto cost=std::min(credit,std::max(1u,size));
        if (query.cost) *query.cost+=cost;
        if (query.bounds) query.bounds->budget-=cost;
        return size && size<=credit;
    };
    const auto end=body.start+static_cast<std::uint32_t>(body.size);
    if (const auto *code=query.frozen;code && code->bound==end && !code->ops.empty() &&
        code->ops.begin()->first==body.start && !code->overlap && code->partial.empty()) {
        if (!charge(unsigned(code->ops.size())) || code->cfg_eh) return {};
        auto borrowed=decoder;
        borrowed.leaf=code;
        return CallFootprint{borrowed,image,body,query}.solve(function_cfg(image,*code),credit);
    }
    const FlowRange range{body.start,end};
    // A private runtime tail may be an indirect import. The listing
    // leaves its unresolved exit visible for the contract check above.
    const auto tables=query.tables() ? 4u : query.bounds ? 1u : 0u;
    const auto kind=query.bounds || query.use==EffectUse::Selector ? LocalBody::Direct : LocalBody::Leaf;
    auto listing=discover_local_body(image,range,credit,tables,kind);
    if (!charge(unsigned(listing.ops.size())) || listing.overlapping || listing.apx || listing.resume ||
        !listing.partial.empty() || !listing.jumps.empty() || !listing.transfers.empty() ||
        !listing.call_entries.empty() || (!query.tables() && !listing.switches.empty())) return {};
    if (!listing.switches.empty()) {
        // A later edge into the dispatch can bypass its local guard.
        // Recheck *all* entries at the actual table load. A stack query
        // can recover a separate guard on the same selector. A selector
        // query itself cannot recursively request another closure.
        for (const auto target:listing.labels) note_switch_entry(listing.switches,target);
        const bool nested=query.use==EffectUse::Selector;
        for (const auto &[jump,table]:listing.switches)
            if (!input_switch_local(table,body.start,end,nested) || table.targets.size()>256 ||
                table.proof_start<body.start || table.proof_start>jump) return {};
        if (!close_input_switches(image,listing.switches,body.start,nested)) return {};
    }
    const FunctionCFG cfg(listing,nullptr,range);
    return CallFootprint{decoder,image,body,query}.solve(cfg,credit);
}

std::optional<OriginCache::Data::FrameEffect> bounded_stack_effect(const Decoder &decoder,const Image &image,
        std::uint32_t ip,const ZydisDecodedInstruction &call,bool has_bp,const FunctionCode *frozen) {
    using Effect=OriginCache::Data::FrameEffect;
    if (call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64 ||
        image.go_code(ip) || !call.raw.imm[0].value.s) return {};
    const auto body=direct_body(image,ip,call,leaf_byte_limit);
    if (!body || image.go_code(body->start)) return {};
    StackBounds bounds;
    const auto leaf=local_effects(decoder,image,*body,{.use=EffectUse::Stack,.bounds=&bounds,.frozen=frozen});
    if (!leaf.untouched || leaf.stores) return {};
    auto kind=bounds.all_below ? Effect::Convention : Effect::Private;
    if (has_bp && !(leaf.untouched&(1u<<5))) {
        const auto preserved=call_effect(decoder,image,ip,call,ZYDIS_REGISTER_RBP);
        if (preserved==CallEffect::Unproved) kind=Effect::DropBase;
        else if (preserved==CallEffect::Convention) kind=Effect::Convention;
    }
    return Effect{kind,-8-std::int64_t(bounds.depth),std::int64_t(bounds.depth)+bounds.top,
                  RuntimeWrite::Unknown,bounds.all_below};
}

LeafEffect register_effects(const Decoder &decoder,const Image &image,std::uint32_t ip,
                            const ZydisDecodedInstruction &call) {
    if (call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || call.operand_width!=64 ||
        image.go_code(ip) || second_return(image,ip,call)) return {};
    const auto body=direct_body(image,ip,call,leaf_byte_limit);
    if (!body || image.go_code(body->start)) return {};
    const AbiTarget key{body->start,abi_at(image,body->start).id};
    EffectQuery query{EffectUse::Origin};
    unsigned cost=1,work=query.credit()+1;
    const auto limit=static_cast<unsigned>(body->size);
    if (decoder.cache)
        if (const auto *memo=decoder.cache->leaves.find(key,limit,work)) return *memo;
    query.cost=&cost;
    const auto result=local_effects(decoder,image,*body,query);
    if (decoder.cache && (cost<work || (result.untouched && cost==work)))
        decoder.cache->leaves.store(key,limit,cost,result);
    return result;
}
} // namespace

unsigned direct_leaf_untouched(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                               unsigned *unused_vectors) {
    if (unused_vectors) *unused_vectors=0;
    static const Decoder decoder;
    const auto body=direct_body(image,ip,call,leaf_byte_limit);
    if (!body || image.go_code(ip) || image.go_code(body->start) ||
        !image.readonly_section(body->start,body->size,true)) return 0;
    return local_effects(decoder,image,*body,{.use=EffectUse::Inputs,.unused_vectors=unused_vectors}).untouched;
}

bool win64_frame_data(const ZydisDecodedInstruction &ins) {
    return !opaque(ins) && tracked_leaf_op(ins,false) && !restores_vector_state(ins.mnemonic);
}

unsigned win64_private_call_mask(const Image &image,std::uint32_t ip,unsigned &work) {
    if (!work || image.sysv_abi() || image.go_code(ip)) return 0;
    --work;
    static const Decoder decoder;
    Instruction op;
    if (!decoder.read(image,ip,op) || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_width!=64 ||
        !image.readonly_section(ip,op.ins.length,true) || !image.loader_unchanged(ip,op.ins.length))
        return 0;
    if (runtime_write(decoder,image,ip,op,true)==RuntimeWrite::Read)
        return ~(win64_abi.volatile_gpr|(win64_abi.volatile_xmm<<16));
    if (!work || !op.ins.raw.imm[0].is_relative || !op.ins.raw.imm[0].value.s) return 0;
    const auto body=direct_body(image,ip,op.ins,leaf_byte_limit);
    if (!body || image.go_code(body->start)) return 0;
    StackBounds bounds;
    bounds.require_readonly=true;
    bounds.budget=std::min(bounds.budget,work);
    work-=bounds.budget;
    const auto leaf=local_effects(decoder,image,*body,{EffectUse::Private,&bounds});
    if (!leaf.untouched || leaf.stores || bounds.top>win64_abi.entry_stack()) return 0;
    work+=bounds.budget;
    return leaf.untouched;
}

unsigned DirectLeafCache::lookup(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,
                                 unsigned &work) {
    if (!work || call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.operand_width!=64 || !call.raw.imm[0].is_relative || !call.raw.imm[0].value.s ||
        image.go_code(ip)) return 0;
    const auto target=std::int64_t(ip)+call.length+call.raw.imm[0].value.s;
    if (target<=0 || target>=image.pe.image_size) return 0;
    const auto key=static_cast<std::uint32_t>(target);
    auto &row=slots[(key*0x9e3779b9u)>>26];
    if (row.target!=key) {
        row={key,0,1};
        const auto body=direct_body(image,ip,call,leaf_byte_limit);
        if (body && !image.go_code(key) && image.readonly_section(key,body->size,true)) {
            static const Decoder decoder;
            row.untouched=local_effects(decoder,image,*body,{.use=EffectUse::Inputs,.cost=&row.cost}).untouched;
        }
    }
    if (work<row.cost) {
        work=0;
        return 0;
    }
    work-=row.cost;
    return row.untouched;
}

bool win64_leaf_exit(const Image &image,std::uint32_t entry) {
    if (image.sysv_abi() || image.go_code(entry) || image.runtime_piece(entry)) return false;
    const auto limit=std::min<std::size_t>(leaf_byte_limit,image.at(entry,true).size());
    const auto length=image.inferred_length(entry,limit);
    if (!length || !image.contiguous_code(entry,length) || !image.readonly_section(entry,length,true) ||
        !image.loader_unchanged(entry,static_cast<unsigned>(length))) return false;
    static const Decoder decoder;
    const auto kept=local_effects(decoder,image,{entry,length},{EffectUse::Exit}).untouched;
    constexpr auto required=win64_abi.preserved_gpr()|(win64_abi.preserved_xmm()<<16);
    return (kept&required)==required;
}

unsigned direct_selector_untouched(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    // Reading a helper's own table can ask for another selector proof.
    // Only the outer walk is allowed to expand a nested dispatch.
    static thread_local bool active=false;
    if (active) return 0;
    static const Decoder decoder;
    const auto body=direct_body(image,ip,call,leaf_byte_limit);
    if (!body || image.go_code(body->start) || !image.readonly_section(body->start,body->size,true)) return 0;
    struct Guard { ~Guard() { active=false; } } guard;
    active=true;
    return local_effects(decoder,image,*body,{EffectUse::Selector}).untouched;
}

namespace {
// A complete forward leaf supplies one physical producer for each guard
// and a definition for every requested result byte at every RET. The
// remaining paths are a display projection only. A failed sibling never
// upgrades another return to a definite call result.
struct ReturnProjection {
    static constexpr auto absent=FunctionCFG::absent;
    enum class Stop : std::uint8_t { Next, Returned, Opaque };
    enum class Tail : std::uint8_t { Pass, Reset, Clear, SetAl };
    struct Block {
        NativeLine guard;
        Stop stop=Stop::Next;
        unsigned paths=0;
        bool emitted=false;
    };
    const FunctionCFG &cfg;
    AbiBudget &work;
    std::vector<Block> blocks;
    std::vector<Tail> tails;
    bool partial=false;
    ReturnProjection(const FunctionCFG &cfg,AbiBudget &work)
        :cfg(cfg),work(work),blocks(cfg.blocks.size()),tails(cfg.instructions.size()) {}

    static Tail update(const MicroOp &op) {
        const auto dest=op.gpr(0);
        if (!dest.written) return Tail::Pass;
        if (dest.operand!=0 || dest.implicit || dest.replaced!=dest.written) return Tail::Reset;
        const auto dst=op.operands.front().reg.value;
        if (dst==ZYDIS_REGISTER_EAX && op.ins->mnemonic==ZYDIS_MNEMONIC_XOR &&
            op.ins->operand_count_visible==2 && op.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.operands[1].reg.value==dst) return Tail::Clear;
        if (dst==ZYDIS_REGISTER_AL && op.ins->meta.category==ZYDIS_CATEGORY_SETCC) return Tail::SetAl;
        return Tail::Reset;
    }
    bool prove(const Image &image,const FunctionCode &code,ZydisRegister reg,bool allow_partial) {
        const auto entry=code.ops.begin()->first;
        const auto bytes=accumulator_bytes(reg);
        if (!bytes || !code.bound || blocks.empty() || cfg.has_extra_entry(entry) || cfg.may_repeat ||
            cfg.instructions.size()!=code.ops.size() || cfg.instructions.front().ip!=entry ||
            !work.spend(static_cast<unsigned>(2*code.ops.size()+blocks.size()+cfg.parents.size()))) return false;
        ScalarCoverage coverage(cfg,work.remaining);
        // Populate sparse definition indices in *physical* order, even
        // when the topological schedule visits a cold arm first.
        unsigned pos=0;
        for (const auto &[ip,item]:code.ops) {
            const auto &ins=item.ins;
            if (cfg.instructions[pos].ip!=ip || std::uint64_t(ip)+ins.length>*code.bound ||
                opaque(ins) || ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
            const auto id=cfg.owner[pos];
            auto &block=blocks[id];
            const auto &b=cfg.blocks[id];
            if (block.stop==Stop::Opaque) { ++pos;continue; }
            const auto flow=cfg.instructions[pos].flow;
            if (flow==Flow::Stop) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_count_visible || ins.operand_width!=64 || b.exit!=FunctionCFG::Exit::Stop) return false;
                block.stop=Stop::Returned;
            } else if (flow==Flow::Conditional || flow==Flow::Jump) {
                if (!item.direct || !ins.raw.imm[0].is_relative) return false;
                if (flow==Flow::Jump && b.taken==absent) {
                    const auto range=image.function_range(entry);
                    if (!allow_partial || !range || range->second!=*code.bound ||
                        b.exit!=FunctionCFG::Exit::Tail || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR)
                        return false;
                    block.stop=Stop::Opaque;
                } else if (ins.raw.imm[0].value.s<=0 || b.taken==absent ||
                           (flow==Flow::Conditional && (!b.split() || predicate(ins.mnemonic).empty()))) return false;
            } else {
                if (flow!=Flow::Next) return false;
                const auto op=micro_op(image,code,ip,item);
                if (!op) return false;
                if (op.gpr(4).written || op.memory().writes) {
                    if (!allow_partial || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
                    block.stop=Stop::Opaque;
                } else {
                    if (!tracked_leaf_op(ins,false)) return false;
                    if (reg==ZYDIS_REGISTER_EAX) tails[pos]=update(op);
                    coverage.define(pos,op);
                }
            }
            ++pos;
        }
        const auto order=cfg.acyclic_order(0);
        if (order.empty()) return false;
        unsigned returned=0,opaque_exits=0;
        blocks.front().paths=1;
        for (auto id:order) {
            auto &block=blocks[id];
            const auto &b=cfg.blocks[id];
            if (!block.paths) continue;
            if (block.stop==Stop::Opaque) {opaque_exits+=block.paths;continue;}
            if (block.stop==Stop::Returned) {
                for (unsigned bits=bytes;bits;bits&=bits-1)
                    if (!coverage.written(b.last,0,UINT64_C(255)<<(8*std::countr_zero(bits)))) return false;
                returned+=block.paths;
                continue;
            }
            if (b.exit!=FunctionCFG::Exit::None) return false;
            if (b.split()) {
                const auto ip=cfg.instructions[b.last].ip;
                const auto &op=code.ops.at(ip);
                BranchFlags flags(op.ins);
                const auto writer=coverage.flag_writer(b.last,flags.required);
                if (!writer || !work.spend() ||
                    flags.scan(image,cfg.instructions[*writer].ip,flags.required,nullptr,&cfg.micro_ir(),&code) ||
                    flags.unresolved || flags.writers.size()!=1) return false;
                const auto source=flags.describe(image,flags.writers.front());
                auto text=std::string(ZydisMnemonicGetString(op.ins.mnemonic))+" +0x"+hex_rva(*op.direct)
                    +" ; +0x"+hex_rva(source.rva)+" "+source.text;
                block.guard={ip,std::move(text),entry};
            }
            // A physical join can have at most four different histories.
            // Separate exits consume evidence work but never multiply
            // each other. Reject excess histories before constructing any.
            for (auto dst:{b.fall,b.taken})
                if (dst!=absent && (blocks[dst].paths+=block.paths)>4) return false;
        }
        partial=opaque_exits!=0;
        if (partial) return opaque_exits==1 && returned==1 && cfg.branches.size()==1;
        return returned>=2;
    }
    struct Choice { unsigned id;bool taken; };
    // The two stacks hold one shared prefix. Only an unvisited sibling
    // needs a cursor, with fall-through evidence always emitted first.
    bool emit(unsigned caller_cost,const auto &accept) {
        struct Cursor {
            unsigned id,length=0,depth=0,guard=absent;
            bool taken=false;
            Tail state=Tail::Reset;
        };
        std::vector<Cursor> pending{{0}};
        std::vector<std::uint32_t> path;
        std::vector<Choice> choices;
        while (!pending.empty()) {
            auto cursor=pending.back();
            pending.pop_back();
            path.resize(cursor.length);
            choices.resize(cursor.depth);
            if (cursor.guard!=absent) choices.push_back({cursor.guard,cursor.taken});
            const auto &b=cfg.blocks[cursor.id];
            const auto &block=blocks[cursor.id];
            if (!work.spend(b.last-b.first+1)) return false;
            for (unsigned i=b.first;i<=b.last;++i) {
                path.push_back(cfg.instructions[i].ip);
                if (tails[i]==Tail::SetAl && cursor.state==Tail::Reset) continue;
                if (tails[i]!=Tail::Pass) cursor.state=tails[i];
            }
            if (block.stop!=Stop::Next) {
                if (choices.empty() || (partial && path.size()>48)) return false;
                if (block.stop==Stop::Opaque) continue;
                if (!work.spend(caller_cost) || !work.spend(static_cast<unsigned>(path.size()+choices.size())) ||
                    !accept(path,choices,cursor.state==Tail::SetAl)) return false;
                continue;
            }
            const auto guard=b.split() ? cursor.id : absent;
            auto follow=[&](unsigned next,bool taken) {
                if (next!=absent) pending.push_back({next,static_cast<unsigned>(path.size()),
                    static_cast<unsigned>(choices.size()),guard,taken,cursor.state});
            };
            follow(b.taken,true);
            follow(b.fall,false);
        }
        return true;
    }
};
} // namespace

static std::optional<NativeAnswer> returned_candidates(const Image &image,std::uint32_t begin,std::uint32_t use,
        std::span<const std::uint32_t> through_call,bool reaches_entry,ZydisRegister reg,OriginScan &parent_scan,
        const CallSite &site,bool allow_partial,bool &partial) {
    if (!site.projection.complete) return {};
    const auto &code=*site.projection.code();
    const auto caller=static_cast<unsigned>(through_call.size());
    AbiBudget work{65536u+4*std::min(caller,65536u)};
    ReturnProjection returns(function_cfg(image,code),work);
    if (!returns.prove(image,code,reg,allow_partial)) return {};
    NativeAnswer result;
    OriginAssumptions assumptions;
    std::vector<NativeLine> values;
    struct BaseChain {std::size_t start,size;};
    std::vector<BaseChain> bases;
    std::vector<std::uint32_t> caller_ips;
    auto accept=[&](std::span<const std::uint32_t> path,std::span<const ReturnProjection::Choice> choices,
                    bool zero_extend_al) {
        const BoundReturn selected{code,path,zero_extend_al};
        OriginScan arm(&parent_scan);
        arm.returned=&selected;
        auto value=origin_query(image,begin,use,ZydisRegisterGetString(reg),
                               64,through_call,reaches_entry,&arm);
        if (value.lines.size()<2 || value.limited || !value.error.empty() || arm.uncertain ||
            arm.partial_comparison || !arm.pending.empty() || arm.needs_operand_paths || arm.needs_stack_path ||
            !work.spend(static_cast<unsigned>(value.lines.size()))) return false;
        assumptions.merge(arm.assumptions);
        if (result.lines.empty()) result.lines.push_back(std::move(value.lines.front()));
        std::string prefix="return if ";
        for (const auto &choice:choices) {
            auto &block=returns.blocks[choice.id];
            if (&choice!=choices.data()) prefix+=", ";
            prefix+="+0x"+hex_rva(block.guard.rva)+(choice.taken ? " taken" : " fall-through");
            if (!block.emitted) {
                result.lines.push_back(block.guard);
                block.emitted=true;
            }
        }
        auto &first=value.lines[1].text;
        if (zero_extend_al) prefix+=" (EAX = zero_extend(AL))";
        first.replace(0,first.starts_with("callee: ") ? 8 : 0,prefix+": ");
        // Several fields can share the same caller-side pointer chain.
        // Keep every distinct instruction address and link each use to the
        // first load, even when the definition falls on another page.
        const auto chain=std::span(value.lines).subspan(2);
        if (!chain.empty() && std::all_of(chain.begin(),chain.end(),[&](const NativeLine &row) {
            if (!row.text.starts_with("base: ")) return false;
            if (caller_ips.empty()) {
                caller_ips.assign(through_call.begin(),through_call.end());
                std::sort(caller_ips.begin(),caller_ips.end());
            }
            return std::binary_search(caller_ips.begin(),caller_ips.end(),row.rva);
        })) {
            if (!work.spend(static_cast<unsigned>(bases.size()*chain.size()))) return false;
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
        return true;
    };
    if (!returns.emit(caller,accept)) return {};
    for (auto &row:values) result.lines.push_back(std::move(row));
    parent_scan.assumptions.merge(assumptions);
    partial=returns.partial;
    return result;
}

unsigned origin_join_work(const FunctionCFG &cfg) {
    const auto cost=cfg.instructions.size()*2+cfg.blocks.size()*2+cfg.parents.size();
    return static_cast<unsigned>(std::clamp<std::size_t>(cost,512,65536));
}

OriginDefinitions origin_definitions(const FunctionCFG &cfg,OriginCache &cache,const Image &image,
        unsigned before,std::uint32_t entry,std::string_view reg,bool known_entry,unsigned &remaining) {
    OriginDefinitions result;
    const auto wanted=gpr(reg);
    const auto ext=wanted==ZYDIS_REGISTER_NONE ? extended_part(reg) : ExtendedPart{};
    const unsigned id=ext ? ext.id : gpr_number(wanted);
    if (before>=cfg.instructions.size() || id>=32) { result.unknown=true; return result; }
    const auto width=ext ? ext.bits : ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
    const auto bits=fixed_width::low(width)<<fixed_width::byte_shift(wanted);
    const SSARegister key{SSARegister::Bank::Gpr,id,bits};
    const auto use=cfg.instructions[before].ip;
    const auto &program=cfg.micro_ir();
    // Keep the actual CALL-site prefix for proofs about caller locals.
    // Earlier register definitions are read by the SSA builder only.
    std::vector<std::uint32_t> prefix;
    unsigned saved=FunctionCFG::absent;
    const auto observe=[&](unsigned pos,bool call) {
        const auto &op=cfg.instructions[pos];
        std::span<const std::uint32_t> path(&op.ip,1);
        if (call) {
            const auto block=cfg.owner[pos],first=cfg.blocks[block].first;
            if (saved!=block || prefix.size()<pos-first+1) {
                if (pos-first>remaining) {
                    remaining=0;
                    result.bounded=true;
                    return BraunSSA::Step::Barrier;
                }
                remaining-=pos-first;
                saved=block;
                prefix.clear();
                for (auto i=first;i<=pos;++i) prefix.push_back(cfg.instructions[i].ip);
            }
            path=std::span(prefix).first(pos-first+1);
        }
        OriginScan scan(cache);
        scan.context.program=&program;
        scan.only_call=call;
        scan.first_write_only=true;
        auto answer=origin_query(image,entry,use,reg,1,path,false,&scan);
        result.assumptions.merge(scan.assumptions);
        result.unknown|=scan.uncertain || !answer.error.empty();
        if (!answer.lines.empty()) {
            result.lines.push_back(std::move(answer.lines.front()));
            if (!scan.pending.empty()) result.unknown=true;
            return BraunSSA::Step::Write;
        }
        return !scan.uncertain && scan.pending==reg ? BraunSSA::Step::Pass : BraunSSA::Step::Barrier;
    };
    std::vector<unsigned> special;
    const BraunSSA ssa(cfg,entry,before,remaining,image,key,[&](unsigned pos,const MicroOp &op) {
        if (op && ext) return preserves_extended(*op.ins) ? BraunSSA::Step::Pass : BraunSSA::Step::Barrier;
        const auto step=observe(pos,cfg.instructions[pos].flow==Flow::Call);
        if (step==BraunSSA::Step::Write) special.push_back(pos);
        return step;
    });
    auto sources=ssa.sources();
    result.bounded|=ssa.bounded();
    result.unknown|=sources.unresolved;
    if (sources.from_entry) {
        if (known_entry && !ext) {
            if (auto text=entry_register(image,entry,wanted);!text.empty()) {
                result.lines.push_back({entry,std::move(text)});
                result.incoming=true;
            } else result.unknown=true;
        } else result.unknown=true;
    }
    std::ranges::sort(special);
    for (auto pos:sources.writers) {
        if (std::binary_search(special.begin(),special.end(),pos)) continue;
        if (observe(pos,false)!=BraunSSA::Step::Write) result.unknown=true;
    }
    auto &lines=result.lines;
    std::sort(lines.begin(),lines.end(),[](const auto &a,const auto &b) {
        return a.rva!=b.rva ? a.rva<b.rva : a.text<b.text;
    });
    lines.erase(std::unique(lines.begin(),lines.end(),[](const auto &a,const auto &b) {
        return a.rva==b.rva && a.text==b.text;
    }),lines.end());
    return result;
}

bool valid_origin_operand(std::string_view name) {
    if (name.starts_with("mem")) return stack_operand(name).has_value();
    if (name.starts_with("xmm")) return xmm_query(name).has_value();
    return gpr(name)!=ZYDIS_REGISTER_NONE || extended_part(name);
}

NativeAnswer branch_instruction(const Image &image,std::uint32_t ip,bool compact,ZydisDecodedInstruction *decoded) {
    NativeAnswer out;
    const Decoder decoder;
    Instruction current;
    const auto &ins=current.ins;
    if (!decoder.read(image,ip,current)) {
        out.error="invalid instruction at query address";
        return out;
    }
    if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR) {
        out.error="address is not a conditional branch";
        return out;
    }
    if (decoded) *decoded=ins;
    // Plain Jcc already specifies the flag predicate. Preserve prefixes,
    // other counter-based branches and destinations outside this image.
    if (compact && xref::conditions::flag_branch(ins) && !ins.raw.prefix_count) {
        const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (target>=0 && target<image.pe.image_size) {
            out.lines.push_back({ip,std::string(ZydisMnemonicGetString(ins.mnemonic))+
                                    " +0x"+hex_rva(static_cast<std::uint32_t>(target))});
            return out;
        }
    }
    auto text=decoder.format(current,image.pe.image_base+ip);
    if (const auto pred=predicate(ins.mnemonic);!pred.empty())
        text+="  (taken when "+std::string(pred)+")";
    out.lines.push_back({ip,std::move(text)});
    return out;
}

NativeAnswer origin_query(const Image &image, std::uint32_t begin, std::uint32_t use,
                         std::string_view reg, std::uint32_t limit,
                         std::optional<std::span<const std::uint32_t>> path, bool reaches_entry,OriginScan *origin) {
    NativeAnswer out;
    const Decoder decoder(origin ? origin->context.cache : nullptr,origin ? origin->context.program : nullptr,
                          origin ? origin->context.leaf : nullptr);
    Instruction current;
    const bool legacy=decoder.read(image,use,current);
    if (!legacy && !decode_apx(image.at(use,true)).length) {
        out.error = "invalid instruction at query address";
        return out;
    }
    const auto vector=reg.starts_with("xmm") ? xmm_query(reg) : std::nullopt;
    auto wanted = !vector ? gpr(reg) : ZYDIS_REGISTER_NONE;
    auto extended=wanted==ZYDIS_REGISTER_NONE ? extended_part(reg) : ExtendedPart{};
    if (wanted == ZYDIS_REGISTER_NONE && !vector && !extended) {
        if (stack_operand(reg)) out.scope=std::string(reg)+"; stack value unresolved";
        else out.error = "expected a lowercase GPR, xmm0..xmm31[.f32|.f64|.lo32|.lo64|.u128] or mem32[rsp+offset]";
        return out;
    }
    // The flow graph supplies the predecessor path. Nested operand queries
    // can use the same instruction addresses without copying or re-decoding it.
    const auto history=path.value_or(std::span<const std::uint32_t>{});
    const auto seen=static_cast<unsigned>(history.size());
    out.scope = path ? "known predecessor path" : "local fall-through definitions only";
    if (origin && origin->complete_return && reaches_entry && legacy)
        if (auto result=arithmetic_return(decoder,image,begin,history,use,current,wanted,limit)) return std::move(*result);
    if (vector) {
        OriginScan scratch;
        auto &scan=origin ? *origin : scratch;
        auto part=*vector;
        if (scan.xmm_lanes) part.lanes=scan.xmm_lanes;
        if (!part.lanes) {
            if (legacy) part.lanes=xmm_use_lanes(current.ins,current.op,part.id);
            else {
                ApxVector read{part.id,0};
                decode_apx(image.at(use,true),0,nullptr,nullptr,&read);
                part.lanes=read.lanes ? read.lanes : 15;
            }
        }
        XmmTrace trace(decoder,image,begin,history,reaches_entry,limit,scan);
        return trace.run(part,std::move(out.scope));
    }
    std::optional<StackPath> stack;
    auto frame_at=[&](unsigned pos) {
        if (!stack) stack.emplace(decoder,image,history.first(pos+1),true);
        return stack->at(pos);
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
    auto evidence=[&](std::uint32_t address,std::string text) {
        if (next_is_base) { text.insert(0,"base: "); next_is_base=false; }
        out.lines.push_back({address,std::move(text)});
    };
    auto store_source=[&](int index,std::int64_t start,unsigned bits,ExtendedPart *egpr=nullptr) {
        const auto &w=stack->writes[index];
        Instruction store;
        const auto ip=history[index];
        if (out.lines.size()==limit) {out.limited=true; return ZYDIS_REGISTER_NONE;}
        if (!decoder.read(image,ip,store)) {
            auto row=describe_store(decoder,image,ip,w,start,{0,bits,0});
            if (!row) {
                if (origin) origin->uncertain=true;
                out.scope+="; stack value unresolved";
                return ZYDIS_REGISTER_NONE;
            }
            evidence(ip,std::move(row->line.text));
            if (egpr && !row->extended.empty()) *egpr=extended_part(row->extended);
            else if (origin && row->reg==ZYDIS_REGISTER_NONE && !row->literal) origin->uncertain=true;
            return row->reg;
        }
        evidence(ip,"stack store: "+decoder.format(store,image.pe.image_base+ip));
        const auto &value=store.op[w.source];
        if (value.type!=ZYDIS_OPERAND_TYPE_REGISTER) return ZYDIS_REGISTER_NONE;
        return register_part(value.reg.value,bits,static_cast<unsigned>(start-w.address));
    };
    auto split_load=[&](unsigned pos,const StackPath::Definition &def,std::int64_t start,unsigned bits) {
        if (def.blocking<0 || !origin || origin->callee_entry || origin->first_write_only) return false;
        auto *fields=origin->stack_fields ? &origin->stack_fields->stores : nullptr;
        auto whole=assembled_store(decoder,image,history.first(pos),*stack,def.blocking,start,bits,fields);
        if (!whole) return fields && !fields->empty();
        whole->line.text.insert(0,"stack value: ");
        append_input(out,std::move(whole->line),limit);
        return true;
    };
    auto caller_slot=[&](unsigned pos,OriginScan::StackInput input,std::int64_t &start) {
        const auto &frame=frame_at(pos);
        if (frame.sp==Frame::unknown) return StackPath::Definition{};
        start=frame.sp-8+input.offset;
        if (frame.assumes_call_frame) note_frame();
        return stack->find(pos,start,input.bits,reaches_entry && frame.entry_coordinates);
    };
    auto forward_slot=[&](unsigned pos,const StackPath::Definition &def,std::int64_t start,unsigned bits) {
        return origin && origin->callee_entry && origin->stack_operands && def.reached_start &&
               stack->at(pos).entry_coordinates && StackPath::incoming_slot(start,bits);
    };
    auto missing_slot=[&](const StackPath::Definition &def) {
        if (origin) {
            origin->uncertain=true;
            if (def.reached_start && !reaches_entry) origin->needs_stack_path=true;
        }
        if (out.scope.find("caller stack value unresolved")==out.scope.npos) out.scope+="; caller stack value unresolved";
    };
    for (unsigned nback = 0; nback < seen; ++nback) {
        if (nback && origin && origin->only_call) break;
        const auto pos=seen-1-nback;
        const auto previous = history[pos];
        Instruction item;
        if (!decoder.read(image,previous,item)) {
            ApxWrites effects;
            const auto bytes=image.at(previous,true);
            const auto va=image.pe.image_base+previous;
            if (decode_apx_data(bytes,va,nullptr,&effects).length) {
                const unsigned id=extended ? extended.id : gpr_number(wanted);
                if (!effects.writes(id)) continue;
                const auto width=extended ? extended.bits : ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
                const bool high=wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH;
                const auto bits=id==4 && effects.stack_adjust ? 64u : effects.bits;
                if (high && bits==8 && !effects.zero_upper) continue;
                if (out.lines.size()==limit) {out.limited=true;return out;}
                std::string text;
                decode_apx(bytes,va,&text);
                const bool partial=bits<width && bits<32 && !effects.zero_upper;
                if (effects.conditional) text+=" (conditional write)";
                else if (partial) text+=" (partial register write)";
                if (effects.stack_adjust==16 && id!=4)
                    text+=id==effects.stack_next ? " ; slot [rsp+8]" : " ; slot [rsp]";
                evidence(previous,std::move(text));
                if (effects.conditional || partial) {
                    if (origin) origin->uncertain=true;
                    out.scope+="; additional sources unresolved";
                    return out;
                }
                if (origin && origin->first_write_only) return out;
                if (origin && !origin->uncertain && !origin->expand_operands)
                    origin->defined_prefix=static_cast<unsigned>(out.lines.size());
                const auto &move=effects.move;
                const auto copy=std::min(width,bits);
                const auto &mem=effects.address;
                const bool pop=effects.stack_adjust>0 && id!=4;
                if (pop || (move.bits && mem.base<32)) {
                    const auto &frame=frame_at(pos);
                    const auto slot=pop ? frame.sp : frame.memory;
                    if (slot!=Frame::unknown) {
                        if (frame.assumes_call_frame) note_frame();
                        const auto start=slot+(pop && id==effects.stack_next ? 8 : 0)+unsigned(high);
                        const auto def=stack->find(pos,start,copy,reaches_entry && frame.entry_coordinates);
                        if (auto fill=stack->fill_line(history,def,start,copy)) {
                            append_input(out,std::move(*fill),limit);
                            return out;
                        }
                        if (def.index>=0) {
                            extended={};
                            wanted=store_source(def.index,start,copy,&extended);
                            if (wanted==ZYDIS_REGISTER_NONE && !extended) return out;
                            nback=seen-1-def.index;
                            continue;
                        }
                        if (!pop && !high && move.bits==copy && split_load(pos,def,start,copy)) return out;
                        if (def.argument)
                            out.lines.back().text+=StackPath::argument_text(image,begin,def.argument,start,true);
                        else {
                            if (origin) {
                                origin->uncertain=true;
                                if (!pop && !reaches_entry && (def.reached_start ||
                                    (origin->stack_fields && def.through_alias))) {
                                    origin->needs_stack_path|=def.reached_start;
                                    origin->stack_read=OriginScan::StackRead{
                                        static_cast<unsigned>(out.lines.size()-1),copy,unsigned(high)};
                                }
                            }
                            out.scope+="; stack value unresolved";
                        }
                        return out;
                    }
                    if (pop || mem.base==4) {
                        if (origin) origin->uncertain=true;
                        out.scope+="; stack frame unresolved";
                        return out;
                    }
                }
                if (move.bits && mem.base<32 && mem.index>=32) next_is_base=true;
                else if (move.source>=32) return out;
                if (!high || next_is_base) {
                    const auto from=next_is_base ? mem.base : move.source;
                    const auto size=next_is_base ? 64u : copy;
                    extended=from<16 ? ExtendedPart{} : ExtendedPart{from,size};
                    wanted=from<16 ? register_part(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+from),size) :
                        ZYDIS_REGISTER_NONE;
                    continue;
                }
            }
            if (origin) origin->uncertain=true;
            out.scope+="; earlier source unresolved";
            return out;
        }
        if (extended) {
            if (preserves_extended(item.ins)) continue;
            if (origin) origin->uncertain=true;
            out.scope+="; earlier source unresolved";
            return out;
        }
        const auto root=parent(wanted);
        if (item.ins.meta.category == ZYDIS_CATEGORY_CALL) {
            if (call_to_next(item.ins)) {
                if (root!=ZYDIS_REGISTER_RSP) continue;
                if (out.lines.size()==limit) out.limited=true;
                else evidence(previous,decoder.format(item,image.pe.image_base+previous)+" (push return address)");
                return out;
            }
            if (second_return(image,previous,item.ins)) {
                if (origin) origin->uncertain=true;
                out.scope+="; setjmp returns twice; earlier source unresolved";
                if (out.lines.size()==limit) out.limited=true;
                else evidence(previous,decoder.format(item,image.pe.image_base+previous)+" (returns twice)");
                return out;
            }
            CallSite site(history.first(pos),previous,reaches_entry,origin && origin->callee_entry);
            if (origin && !nback) site.selected=origin->returned;
            site.project=origin && origin->expand_returns && !origin->returned && root==ZYDIS_REGISTER_RAX;
            CallEffect effect;
            if (site.selected) {
                // The bound exit was proved against this exact CALL and
                // register before requesting its operand evidence.
                site.ret=static_cast<unsigned>(site.selected->path.size()-1);
                site.returned=true;
                effect=CallEffect::DefinedReturn;
            } else effect=call_effect(decoder,image,previous,item.ins,root,accumulator_bytes(wanted),&site);
            if (effect==CallEffect::Unproved && !site.invalid_store && origin && (origin->expand_returns || origin->first_write_only) &&
                root>ZYDIS_REGISTER_RAX && root<=ZYDIS_REGISTER_R15 && root!=ZYDIS_REGISTER_RSP &&
                !nonvolatile_gpr(root,image.sysv_abi())) {
                const auto kept=register_effects(decoder,image,previous,item.ins);
                if (kept.untouched&(1u<<(root-ZYDIS_REGISTER_RAX))) {
                    if (kept.stores) record_assumptions(image,out,origin,{.normal_return=true});
                    continue;
                }
            }
            std::optional<NativeAnswer> partial_returns;
            if (site.conditional && origin && origin->expand_returns && root==ZYDIS_REGISTER_RAX) {
                bool partial=false;
                const bool allow_partial=origin->report_partial_returns && wanted==ZYDIS_REGISTER_EAX && !nback &&
                    !origin->callee_entry && !origin->first_write_only && !origin->returned;
                auto candidates=returned_candidates(image,begin,use,history.first(pos+1),reaches_entry,wanted,*origin,
                                                    site,allow_partial,partial);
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
            if (root==ZYDIS_REGISTER_RAX) {
                if (effect!=CallEffect::DefinedReturn) {
                    if (origin) origin->possible_return=origin->uncertain=true;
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
                    const auto callee_reg=wanted==ZYDIS_REGISTER_EAX && site.selected && site.selected->zero_extend_al
                        ? ZYDIS_REGISTER_AL : wanted;
                    const auto steps=site.steps();
                    source.context.leaf=site.leaf();
                    auto value=origin_query(image,steps.front(),steps[site.ret],ZydisRegisterGetString(callee_reg),
                                           limit,steps.first(site.ret),false,&source);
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
                    if (site.selected) for (auto &row:value.lines) row.reader_entry=steps.front();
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
                    if (source.partial_comparison) partial_input(out,origin);
                    out.limited|=value.limited;
                    if (out.limited || incomplete) return out;
                    if (source.pointer_load && source.pointer_load->base==input && stack_operands.empty()) {
                        // The callee dereferenced a caller-supplied pointer before any
                        // store could change it. Look up the value at CALL, including
                        // intervening stores since the caller took its address.
                        const auto load=*source.pointer_load;
                        StackTransfer::State args;
                        for (auto ip:site.caller) StackTransfer::advance(decoder,image,ip,args,true,false);
                        const auto address=args.regs.get(args.frame,input).slot();
                        if (address!=Frame::unknown && args.frame.sp!=Frame::unknown && address+load.displacement>=args.frame.sp) {
                            const auto start=address+load.displacement;
                            const auto &frame=frame_at(pos);
                            const auto def=stack->find(pos,start,load.bits,reaches_entry && frame.entry_coordinates);
                            if (def.index>=0) {
                                OriginScan arm; arm.expand_operands=false; arm.expand_select=false;
                                trace_input(out,image,begin,previous,history.first(pos),reaches_entry,limit,"base: ",input,arm,origin);
                                wanted=store_source(def.index,start,load.bits,&extended);
                                if (wanted==ZYDIS_REGISTER_NONE && !extended) return out;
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
                            append_input(out,{previous,"stack input"+StackPath::argument_text(image,begin,def.argument,start,true)},limit);
                        } else if (forward_slot(pos,def,start,operand.bits)) {
                            origin->stack_operands->push_back({start,operand.bits});
                        } else missing_slot(def);
                        if (out.limited) return out;
                    }
                    if (source.entry_stack) {
                        std::int64_t start=0;
                        const auto def=caller_slot(pos,*source.entry_stack,start);
                        if (def.index>=0) {
                            wanted=store_source(def.index,start,source.entry_stack->bits,&extended);
                            if (wanted==ZYDIS_REGISTER_NONE && !extended) return out;
                            nback=seen-1-def.index;
                            continue;
                        }
                        if (def.argument) {
                            auto text=StackPath::argument_text(image,begin,def.argument,start,true);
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
            if (exhausted_counter(item.ins,op.reg.value)) {
                evidence(previous,std::move(text)+" ; rcx = 0");
                return out;
            }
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
                    shifted_inputs(out, decoder, image, item, begin, previous, history.first(pos),
                                   reaches_entry, limit, origin);
                return out;
            }
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE)
                text += " (conditional write)";
            else if (op.size < width && op.size != 32)
                text += " (partial register write)";
            const bool supplies_base=next_is_base;
            evidence(previous,std::move(text));
            // POP reads the old top of stack. Use the same reaching
            // store and slice as a load, before advancing RSP.
            if (!n && m==ZYDIS_MNEMONIC_POP && op.size==64 && root!=ZYDIS_REGISTER_RSP &&
                (!origin || !origin->first_write_only)) {
                const auto &frame=frame_at(pos);
                if (frame.sp==Frame::unknown) return out;
                const auto start=frame.sp+(wanted>=ZYDIS_REGISTER_AH && wanted<=ZYDIS_REGISTER_BH ? 1 : 0);
                const auto def=stack->find(pos,start,width,false);
                if (def.index<0) return out;
                if (frame.assumes_call_frame) note_frame();
                wanted=store_source(def.index,start,width,&extended);
                if (wanted==ZYDIS_REGISTER_NONE && !extended) return out;
                nback=seen-1-def.index;
                break;
            }
            // Continue on the prefix ending at the transfer, before any
            // later reuse of the XMM register. The remaining lanes belong
            // to this same history's entry, so its predecessor walk can
            // complete them without sampling the register at the GPR use.
            if (origin && origin->follow_xmm && !supplies_base && !n &&
                (width==32 || width==64) && (op.size==32 || op.size==64) &&
                op.actions==ZYDIS_OPERAND_ACTION_WRITE && item.ins.operand_count_visible==2 &&
                item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER && item.op[1].actions==ZYDIS_OPERAND_ACTION_READ &&
                item.op[1].reg.value>=ZYDIS_REGISTER_XMM0 && item.op[1].reg.value<=ZYDIS_REGISTER_XMM31) {
                const auto id=unsigned(item.op[1].reg.value-ZYDIS_REGISTER_XMM0);
                const auto lanes=xmm_use_lanes(item.ins,item.op,id);
                const bool copy=m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_VMOVD ||
                                m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ;
                if ((lanes==1 || lanes==3) && (copy || xmm_numeric_source_bits(item.ins))) {
                    origin->xmm_bits=copy;
                    origin->joined=origin->xmm_joined;
                    XmmTrace input(decoder,image,begin,history.first(pos),reaches_entry,
                                   limit-static_cast<unsigned>(out.lines.size()),*origin);
                    // A narrow read of MOVQ only needs a dword. Either
                    // integer width of CVT(T)SD2SI consumes both lanes.
                    auto source=input.run({id,copy && width==32 ? 1u : lanes},std::move(out.scope));
                    out.scope=std::move(source.scope);
                    out.limited=source.limited;
                    for (auto &line:source.lines) out.lines.push_back(std::move(line));
                    return out;
                }
            }
            if (op.actions & ZYDIS_OPERAND_ACTION_CONDWRITE || (op.size<width && op.size!=32)) {
                if (origin && !origin->first_write_only && !origin->callee_entry && reaches_entry &&
                    !supplies_base && !n && m==ZYDIS_MNEMONIC_MOV && (op.size==8 || op.size==16) &&
                    register_parts(decoder,image,begin,history.first(pos+1),wanted,width,out,limit))
                    return out;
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
                return out;
            }
            if (origin && origin->first_write_only) return out;
            if (origin && !n && !origin->uncertain && (op.size>=width || op.size==32) &&
                item.ins.operand_count_visible && !origin->expand_operands)
                origin->defined_prefix=static_cast<unsigned>(out.lines.size());
            if (item.ins.meta.category==ZYDIS_CATEGORY_SETCC) {
                if (auto flags=flag_producer(decoder,image,item.ins,history.first(pos))) {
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
                            const bool coordinates=stack->at(at).entry_coordinates;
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
                wanted = ext.source;
                break;
            }
            if (implicit_integer_math(item.ins)) {
                implicit_math_sources(out, decoder, image, item, n, wanted, begin, history.first(pos + 1),
                                      reaches_entry, limit, origin);
                return out;
            }
            const bool full_result=!n && (wanted==op.reg.value || (width==64 && op.size==32));
            const bool carry=full_result && (m==ZYDIS_MNEMONIC_ADC || m==ZYDIS_MNEMONIC_SBB);
            if (carry) {
                if (auto writer=flag_producer(decoder,image,item.ins,history.first(pos))) {
                    out.lines.back().text+=" ; carry from +0x"+hex_rva(writer->rva)+" "+writer->text;
                } else {
                    if (origin) origin->uncertain=true;
                    out.scope+="; carry source unresolved";
                }
                if (m==ZYDIS_MNEMONIC_SBB && item.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.reg.value==item.op[1].reg.value) return out;
            }
            if (full_result && item.ins.operand_count_visible==1 &&
                (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_NEG ||
                 m==ZYDIS_MNEMONIC_NOT || m==ZYDIS_MNEMONIC_BSWAP)) {
                wanted=op.reg.value;
                break;
            }
            const bool covers_slice=full_result || (!n && width<op.size);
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
                if (stack_address_operand(item,src)) {
                    const auto slot=slot_at(pos,item,src);
                    if (slot!=Frame::unknown && stack->at(pos).entry_coordinates &&
                        (reaches_entry || (origin && origin->stack_operands))) {
                        const auto arg=stack->argument_slot(slot,src.size);
                        if (arg && reaches_entry) {
                            const auto def=stack->find(pos,slot,src.size,true);
                            out.lines.back().text+=StackPath::argument_text(image,begin,arg,slot,def.argument!=0);
                            if (!def.argument && out.scope.find("stack value unresolved")==out.scope.npos) out.scope+="; stack value unresolved";
                        } else if (origin && origin->stack_operands && StackPath::incoming_slot(slot,src.size)) {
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
                if (!origin || origin->expand_operands)
                    operand_sources(out,image,begin,previous,history.first(pos),reaches_entry,limit,origin,
                                    op.reg.value,shift ? "value: " : "lhs: ",item.op[1].reg.value,shift ? "count: " : "rhs: ");
                else origin->uncertain=true;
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
                        if (reaches_entry && stack->at(pos).entry_coordinates)
                            out.lines.back().text+=" ; entry rsp"+std::string(slot<0 ? "-" : "+")+
                            std::to_string(slot<0 ? -slot : slot);
                        return out;
                    }
                    const auto start=slot+byte;
                    const bool vector_slice=origin && origin->report_vector_stack_slice &&
                        m==ZYDIS_MNEMONIC_MOV && bits==64 && !byte && reaches_entry &&
                        stack->at(pos).entry_coordinates;
                    const auto def=stack->find(pos,start,bits,reaches_entry && stack->at(pos).entry_coordinates,vector_slice);
                    if (auto fill=stack->fill_line(history,def,start,bits)) {
                        append_input(out,std::move(*fill),limit);
                        return out;
                    }
                    if (def.index>=0) {
                        const auto &w=stack->writes[def.index];
                        if (vector_slice && w.vector_slice) {
                            const auto ip=history[def.index];
                            Instruction store;
                            if (!decoder.read(image,ip,store)) return out;
                            if (out.lines.size()==limit) {out.limited=true; return out;}
                            auto label=std::string(ZydisRegisterGetString(store.op[1].reg.value))+
                                (start==w.address ? "[0..63]" : "[64..127]");
                            evidence(ip,"stack store: "+decoder.format(store,image.pe.image_base+ip)+
                                     " ; source: "+label+" at store");
                            return out;
                        }
                        wanted=store_source(def.index,start,bits,&extended);
                        if (wanted==ZYDIS_REGISTER_NONE && !extended) return out;
                        nback=seen-1-def.index;
                        break;
                    }
                    if (def.argument) {
                        out.lines.back().text+=StackPath::argument_text(image,begin,def.argument,start,true);
                        return out;
                    }
                    if (reaches_entry && stack->at(pos).entry_coordinates) {
                        if (const auto arg=stack->argument_slot(start,bits))
                            out.lines.back().text+=StackPath::argument_text(image,begin,arg,start,false);
                    }
                    if (!product && !byte && bits==src.size && split_load(pos,def,start,bits)) return out;
                    if (origin) {
                        if (origin->stack_operands && def.reached_start && !reaches_entry &&
                            stack->at(pos).entry_coordinates && StackPath::incoming_slot(start,bits)) {
                            origin->entry_stack=OriginScan::StackInput{start,bits};
                            return out;
                        }
                        origin->uncertain=true;
                        origin->needs_stack_path|=def.reached_start && !reaches_entry;
                        if (def.reached_start || (origin->stack_fields && def.through_alias)) defer_load();
                    }
                    out.scope+="; stack value unresolved";
                    return out;
                }
                if (src.mem.base==ZYDIS_REGISTER_RSP) {
                    if (address) {out.scope+="; address relative to local rsp"; return out;}
                    if (origin) origin->uncertain=true;
                    out.scope+="; stack frame unresolved";
                    return out;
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
    if (extended) {
        // Keep the physical number at a join. Do not assign an ABI
        // argument to a still-live extended register at the entry.
        if (origin && !reaches_entry && !origin->callee_entry) {
            origin->pending=apx_gpr_name(extended.id,extended.bits);
            origin->pending_base=next_is_base;
        } else if (origin) origin->uncertain=true;
        out.scope+="; earlier source unresolved";
        return out;
    }
    if (reaches_entry) {
        if (auto text=entry_register(image,begin,wanted);!text.empty()) {
            if (out.lines.empty()) out.lines.push_back({begin,text});
            else out.lines.back().text += (next_is_base ? " ; base: " : " ; ")+text;
            return out;
        }
    }
    if (origin) {
        origin->pending=ZydisRegisterGetString(wanted);
        origin->pending_base=next_is_base;
    }
    out.scope += "; earlier source unresolved";
    return out;
}
} // namespace dfa::native
