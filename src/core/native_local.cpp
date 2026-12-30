#include "native_local.hpp"
#include "native_micro_ir.hpp"
#include "native_register_ssa.hpp"
#include "native_input_ssa.hpp"
#include "native_known_query.hpp"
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
#include "native_frame.hpp"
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
#include <set>
#include <unordered_map>


namespace dfa::native {
// One externally proved exit. The view and its frozen function are
// borrowed only by the synchronous operand formatter for this CALL.
struct BoundReturn {
    const FunctionCode &code;
    std::span<const std::uint32_t> path;
    bool zero_extend_al=false;
};
enum class CallEffect { Preserved, Convention, DefinedReturn, Unproved };
// One mask per physical low vector lane. A possible write ends a
// preservation proof. It supplies a result only when the instruction
// definitely replaces that lane. A later overwrite can repair the lane.
struct LaneWrites {
    std::uint8_t changed=0,defined=0;
    void append(unsigned touched,unsigned full) {
        changed|=static_cast<std::uint8_t>(touched);
        defined=static_cast<std::uint8_t>((defined&~touched)|full);
    }
    void append(const LaneWrites &next) { append(next.changed,next.defined); }
    CallEffect effect(unsigned wanted) const {
        if (!(changed&wanted)) return CallEffect::Preserved;
        return (defined&wanted)==wanted ? CallEffect::DefinedReturn : CallEffect::Unproved;
    }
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
        bool stores=false,verified=false;
    };
    AbiSummaryCache<Leaf,5> leaves;
    struct SavedEffect {
        CallEffect result;
        LaneWrites lanes;
        bool balanced=false;
    };
    using Saved=AbiSummaryCache<SavedEffect,5>;
    std::unique_ptr<Saved> saved;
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
    std::int64_t address(const OriginScan::StackRead &read) const {
        const auto base=read.offset ? value(read.base) : memory;
        return base==unknown ? unknown : base+read.offset.value_or(0)+read.byte;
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
    MemoryDef footprint(unsigned bytes,int source=-1) const {
        if (kind!=Offset || !bytes) return MemoryDef::barrier();
        MemoryDef write{low,high-low+bytes,source};
        if (low!=high && stride_shift<63 && (UINT64_C(1)<<stride_shift)>bytes) {
            write.element_bytes=bytes;
            write.stride_shift=static_cast<std::uint8_t>(stride_shift);
        }
        return write;
    }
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
    StackValue address(const Frame &frame,const Instruction &op,const ZydisDecodedOperand &v,
                       const StackValue *resolved=nullptr) const {
        if (!stack_address_operand(op,v)) return {};
        auto base=get(frame,v.mem.base);
        if (base.kind==StackValue::Unknown) return {};
        if (v.mem.index!=ZYDIS_REGISTER_NONE) {
            const auto index=resolved ? *resolved : get(frame,v.mem.index);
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
        // A concrete induction variable can count down through zero.
        // Keep x86 truncation in the shared integer transfer. Ranges
        // and partial frame pointers are never literals.
        if (dst.size==32 && get(frame,dst.reg.value).kind==StackValue::Number) {
            const auto read=[&](ZydisRegister r,unsigned * =nullptr) {
                const auto value=get(frame,parent(r));
                return value.kind==StackValue::Number && value.low==value.high ?
                    fixed_width::Facts::exact(value.low) : fixed_width::Facts{};
            };
            const auto v=fixed_width::gpr_definition(op.ins,op.op,read);
            if (v.full() && v.value<=UINT32_MAX)
                return {StackValue::Number,std::int64_t(v.value),std::int64_t(v.value)};
        }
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
static constexpr unsigned leaf_byte_limit=16384;
struct DirectBody {
    std::uint32_t start;
    std::size_t size;
    bool extra_entry=false;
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
    std::optional<DirectBody> body;
    bool identified=false,requested=false,complete=false,cacheable=true;
    const DirectBody *target(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &);
    const FunctionCode *code() const {return view ? &view->code : nullptr;}
    const FunctionCode *read(const Image &,std::uint32_t ip,const ZydisDecodedInstruction &call);
};
struct CallSite {
    std::span<const std::uint32_t> caller;
    std::uint32_t ip;
    bool reaches_entry, frame_entry;
    bool needs_caller_path=false, assumes_frame=false, unwind_frame=false;
    std::vector<std::uint32_t> path,tails;
    unsigned ret=0;
    bool conditional=false,invalid_store=false,checked_store=false,assumes_return=false,assumes_bounds=false;
    const BoundReturn *selected=nullptr;
    CalleeProjection projection;
    const FunctionCFG *source=nullptr;
    const FunctionCFG *numbers=nullptr;
    bool project=false;
    bool show_candidates=false,possible_save=false;
    const IntegerPreservation *prior_counts=nullptr;
    const FunctionCode *leaf() const {
        return selected ? &selected->code : projection.code();
    }
    std::span<const std::uint32_t> steps() const {
        return selected ? selected->path : std::span<const std::uint32_t>(path);
    }
    CallSite(std::span<const std::uint32_t> prefix,std::uint32_t call,bool from_entry,bool known_frame=false)
        : caller(prefix),ip(call),reaches_entry(from_entry),frame_entry(from_entry || known_frame) {}
};
CallEffect preservation(const Decoder &,const Image &,std::uint32_t,const ZydisDecodedInstruction &,
                        ZydisRegister,bool strict=false,CallSite *site=nullptr,unsigned lanes=0,
                        LaneWrites *parts=nullptr,bool *balanced=nullptr,AbiBudget *budget=nullptr);
std::optional<unsigned> private_call_depth(const Decoder &,const Image &,std::uint32_t,
        const ZydisDecodedInstruction &,CalleeProjection &);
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
        // Empty means the two arrivals have incompatible stack coordinates.
        std::optional<bool> merge(const State &other,bool pairs=false) {
            if (frame.sp!=other.frame.sp || frame.epoch!=other.frame.epoch ||
                frame.entry_coordinates!=other.frame.entry_coordinates) return {};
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
                        // Preserve a two-way choice of exact field
                        // addresses for physical alias checks. A third
                        // value widens immediately, including on loops.
                        if (pairs && v.kind==StackValue::Offset && r<incoming.size() &&
                            incoming[r].kind==StackValue::Offset) {
                            const auto &b=incoming[r];
                            if (b.low==b.high && (v.low==b.low || v.high==b.low)) continue;
                            if (v.low==v.high && (v.low==b.low || v.low==b.high)) {
                                v=b;
                                changed=true;
                                continue;
                            }
                            if (v.low==v.high && b.low==b.high) {
                                v.low=std::min(v.low,b.low);
                                v.high=std::max(v.high,b.high);
                                v.stride_shift=std::countr_zero(std::uint64_t(v.high-v.low));
                                changed=true;
                                continue;
                            }
                        }
                        v={};
                        changed=true;
                    }
                }
            };
            weaken(regs.values,other.regs.values);
            weaken(regs.extended,other.regs.extended);
            return changed;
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
        if (const auto depth=private_call_depth(decoder,image,ip,ins,projection)) {
            const bool drop=has_bp && preservation(decoder,image,ip,ins,ZYDIS_REGISTER_RBP)!=CallEffect::Preserved;
            const auto bytes=std::int64_t(*depth)+AbiDescriptor::word;
            return {drop ? FrameEffect::DropBase : FrameEffect::Private,-bytes,bytes};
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
        if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            bool balanced=false;
            const auto bp=preservation(decoder,image,ip,ins,ZYDIS_REGISTER_RBP,false,nullptr,0,nullptr,&balanced);
            if (bp!=CallEffect::Unproved) fallback.kind=FrameEffect::Convention;
            else if (balanced) fallback.kind=FrameEffect::DropBase;
        }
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
    template<class Observe=std::nullptr_t>
    static Write advance(const Decoder &decoder,const Image &image,std::uint32_t ip,State &state,
                         bool allow_abi,bool vector_stores,std::int64_t *operand_slot=nullptr,bool verified_calls=false,
                         bool *split_barrier=nullptr,Observe observe=nullptr) {
        auto &[frame,regs]=state;
        Write w;
        Instruction op;
        if (decoder.read(image,ip,op)) {
            if (split_barrier) *split_barrier=op.ins.meta.category==ZYDIS_CATEGORY_CALL;
            if constexpr (!std::is_same_v<Observe,std::nullptr_t>) observe(&op);
            if (!opaque(op.ins)) return apply(decoder,image,ip,op,state,allow_abi,vector_stores,operand_slot,verified_calls);
        } else {
            if constexpr (!std::is_same_v<Observe,std::nullptr_t>) observe(nullptr);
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
            } else if ((effect.kind==FrameEffect::Convention || effect.kind==FrameEffect::DropBase) &&
                       frame.entry_coordinates) {
                // A verified normal RET can establish RSP even if RBP
                // was clobbered. Keep the memory barrier in both cases.
                if (effect.kind==FrameEffect::DropBase) frame.bp=Frame::unknown;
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
                    w=address.footprint(v.size/8,source && (m==ZYDIS_MNEMONIC_MOV || vector_stores) ? src : -1);
                    if (source && m!=ZYDIS_MNEMONIC_MOV) w.vector_source=static_cast<std::uint8_t>(src);
                    w.vector_slice=copy && xmm_full_copy(op.ins) && address.low==address.high &&
                        n==0 && v.size==128 && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                        op.ins.operand_count_visible==2 && op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        op.op[1].size==128 && xmm_id(op.op[1].reg.value)>=0;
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

    static std::uint32_t address(std::uint32_t ip) { return ip; }
    static std::uint32_t address(const FlowInstruction &op) { return op.ip; }
    void note(Frame before,bool cut) {
        const auto n=through++;
        if (cut) cuts.push_back(n);
        if (!coordinates.empty() && before.memory==Frame::unknown) {
            const auto &last=coordinates.back().frame;
            if (before.sp==last.sp && before.bp==last.bp && before.epoch==last.epoch &&
                before.entry_coordinates==last.entry_coordinates &&
                before.assumes_call_frame==last.assumes_call_frame) return;
        }
        coordinates.push_back({n,before});
    }
    // A predecessor needs just its sparse writes and output state. Only
    // a block containing a demand retains per-position frame coordinates.
    static bool transfer(const Decoder &decoder,const Image &image,const auto &code,State &state,
                         MemoryTrace &out,Options options,bool unwinds=false,StackPrefix *history=nullptr) {
        const bool graph=options.mode==Mode::Graph || options.mode==Mode::Unwind;
        const auto end=unsigned(code.size())-unwinds;
        for (unsigned n=history ? history->through : 0;n<end;++n) {
            const auto ip=address(code[n]);
            auto before=state.frame;
            bool cut=false;
            auto write=StackTransfer::advance(decoder,image,ip,state,options.abi,options.vectors,
                                              history ? &before.memory : nullptr,false,history && !graph ? &cut : nullptr);
            if (history) history->note(before,cut);
            if (graph) {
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
                state.restart(before.epoch+1);
                write=MemoryDef::barrier();
            } else state.frame.epoch=before.epoch;
            write.epoch=before.epoch;
            out.append(n,write);
        }
        if (unwinds) {
            // No normal-return summary or register alias survives unwind.
            state.regs={};
            state.frame.bp=Frame::unknown;
            state.frame.assumes_call_frame=true;
            out.append(end,{state.frame.sp,-1});
        }
        return true;
    }
    void extend(const Decoder &decoder,const Image &image,const auto &code,State &tail,Options options) {
        if (valid) valid=transfer(decoder,image,code,tail,writes,options,false,this);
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

// Physical bounds for writes in a called function. The private frame
// ends at the callee's return address. The caller's allocated region
// begins one word later and ends before its own return address.
enum class WriteRegion { Private, Caller, Outside };
static WriteRegion write_region(const MemoryDef &write,std::int64_t before,std::int64_t after,
                                std::int64_t entry,std::int64_t ceiling,unsigned red_zone) {
    const auto end=write.address+write.bytes;
    if (write.address>=std::min(before,after)-red_zone && end<=entry) return WriteRegion::Private;
    if (write.address>=entry+AbiDescriptor::word && end<=ceiling) return WriteRegion::Caller;
    return WriteRegion::Outside;
}

// A no-write result for a register cannot override an observed write
// through a pointer into either return address. Caller evidence belongs
// to this invocation only. A merge loses an exact address but remembers
// that the next indirect store could still use a stack pointer.
// REP STOS has no visible operands. Its conditional memory write and
// the implicit counter and destination changes still belong to the same
// instruction. Keep the store extent unknown even for a zero count.
static const ZydisDecodedOperand *repeat_destination(const Instruction &op) {
    const auto m=op.ins.mnemonic;
    if (op.ins.address_width!=64 || !(op.ins.attributes&ZYDIS_ATTRIB_HAS_REP) ||
        (op.ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_LOCK)) ||
        !(m==ZYDIS_MNEMONIC_STOSB || m==ZYDIS_MNEMONIC_STOSW ||
          m==ZYDIS_MNEMONIC_STOSD || m==ZYDIS_MNEMONIC_STOSQ)) return nullptr;
    for (const auto &v:std::span(op.op).first(op.ins.operand_count))
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
            v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.base==ZYDIS_REGISTER_RDI &&
            v.mem.index==ZYDIS_REGISTER_NONE) return &v;
    return nullptr;
}

// Limit the descent proof to the original direct, 64-bit page probe.
static bool stack_descent(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &ins) {
    const auto target=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
    return ins.raw.imm[0].is_relative && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
        ins.operand_width==64 && target>0 && target<=UINT32_MAX &&
        verified_stack_descent(image,static_cast<std::uint32_t>(target));
}
struct CallerWrites {
    struct Input {
        StackTransfer::State state;
        std::uint64_t aliases=1u<<4;
        unsigned supplied=0,reloaded=0;
        PointerSpills<StackValue> spills;
        bool escaped=false,valid=true;
        unsigned weight() const {return spills.size();}
        bool merge(const Input &rhs) {
            if (!valid) return false;
            const auto change=state.merge(rhs.state,true);
            valid=rhs.valid && change.has_value();
            const bool extra=(rhs.aliases&~aliases) || (rhs.escaped && !escaped) ||
                             (supplied&~rhs.supplied) || (reloaded&~rhs.reloaded);
            supplied&=rhs.supplied;
            reloaded&=rhs.reloaded;
            aliases|=rhs.aliases;
            escaped|=rhs.escaped;
            return spills.merge(rhs.spills) || extra || !valid || *change;
        }
        void note_stack() {
            if (state.frame.bp!=Frame::unknown) aliases|=1u<<5;
            for (unsigned i=0;i<state.regs.values.size();++i)
                if (state.regs.values[i].kind==StackValue::Offset) aliases|=1u<<i;
        }
        struct Reload {
            int dest=-1;
            StackValue value;
            void apply(StackTransfer::State &state) const {
                if (dest==5) state.frame.bp=value.slot();
                else if (dest>=0 && dest!=4) state.regs.values[dest]=value;
            }
        };
        // Evaluate addresses before applying any register effects. A write
        // of a pointer into a known stack cell only taints the bytes that
        // can carry it, including a partial reload or a joined predecessor.
        bool aliases_stack(const Instruction &op,Reload &reload,bool caller=false,
                           std::int64_t arguments=0,const ZydisDecodedOperand *isolated=nullptr,
                           bool tentative_store=false) {
            const MicroOp micro{&op.ins,std::span(op.op).first(op.ins.operand_count),{}};
            const auto regs=micro.gprs();
            const auto mem=micro.memory();
            const auto m=op.ins.mnemonic;
            const bool push=m==ZYDIS_MNEMONIC_PUSH,pop=m==ZYDIS_MNEMONIC_POP;
            std::uint64_t written=regs.written;
            bool to_stack=false,address=false,load=false;
            const ZydisDecodedOperand *dst=nullptr;
            for (const auto &v:micro.operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    bool stack=false;
                    for (auto r:{v.mem.base,v.mem.index})
                        if (const auto id=gpr_number(r);id>=0 && (aliases&(1u<<id))) stack=true;
                    to_stack|=stack;
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) dst=&v;
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) continue;
                    const auto area=state.regs.address(state.frame,op,v);
                    const auto at=pop ? state.frame.sp : area.slot();
                    if (at!=Frame::unknown && v.size && !(v.size&7)) {
                        load|=spills.reaches({at,v.size});
                        if (v.size==64 && (m==ZYDIS_MNEMONIC_MOV || pop) &&
                            op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.op[0].size==64) {
                            const auto pointer=spills.load(at);
                            if (pointer.kind==StackValue::Offset)
                                reload={gpr_number(op.op[0].reg.value),pointer};
                        }
                    } else if (!pop && area.kind==StackValue::Offset && v.size && !(v.size&7) &&
                               area.high-area.low<=(UINT32_MAX-v.size)/8) {
                        const auto span=unsigned(area.high-area.low)*8+v.size;
                        load|=spills.reaches({area.low,span});
                    } else load|=stack && !spills.empty() && &v!=isolated;
                    continue;
                }
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                if (const auto id=gpr_number(v.reg.value);id>=0) {
                    if (id==4 && v.visibility==ZYDIS_OPERAND_VISIBILITY_HIDDEN) continue;
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (regs.read&aliases&(1u<<id))) address=true;
                } else if (const auto id=xmm_id(v.reg.value);id>=0) {
                    const auto bit=UINT64_C(1)<<(16+id);
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && (aliases&bit)) address=true;
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) written|=bit;
                }
            }
            const bool derived=address || (mem.reads && (escaped || load)) ||
                               (m==ZYDIS_MNEMONIC_LEA && to_stack);
            reloaded&=~regs.written;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
                // Only the caller prefix receives the closed write span.
                if (!caller) spills.forget_values();
            } else if (mem.writes) {
                const bool copy=push || m==ZYDIS_MNEMONIC_MOV;
                auto at=Frame::unknown;
                StackValue range;
                if (dst && dst->size && !(dst->size&7) && dst->size<=512 &&
                    dst->mem.type==ZYDIS_MEMOP_TYPE_MEM) {
                    if (push && state.frame.sp!=Frame::unknown) at=state.frame.sp-dst->size/8;
                    else if (!pop && (copy || fixed_memory_update(op.ins) || stack_vector_source(op)>=0)) {
                        range=state.regs.address(state.frame,op,*dst);
                        at=range.slot();
                    }
                }
                if (at==Frame::unknown && range.kind==StackValue::Offset) {
                    // A family of indexed stores never kills every byte
                    // in its hull. Only possibly touched cells lose value.
                    spills.store(range.footprint(dst->size/8),false,{},false);
                    escaped|=derived;
                } else if (at==Frame::unknown) {
                    // A qualified normal-return projection can retain
                    // an unescaped argument or its private spill across
                    // stores to unrelated objects. Torn values and stores
                    // through any frame-derived address still kill it.
                    if (!tentative_store || derived || escaped)
                        spills.forget_values(to_stack || derived || escaped ? 0 : arguments);
                    escaped|=derived;
                } else {
                    StackValue source{};
                    const auto &src=op.op[push ? 0 : 1];
                    if (copy && dst->size==64 && src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==64) {
                        const auto value=state.regs.get(state.frame,src.reg.value);
                        if (value.kind==StackValue::Offset) source=value;
                    }
                    spills.store({at,dst->size/8},derived,source,copy);
                }
            }
            // A fully materialized operand can support a qualified
            // normal-return claim. Never turn a value merely live at
            // the start of a history into an actual object argument.
            const auto old=supplied;
            supplied&=~regs.written;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) supplied=0;
            const auto sum=caller && m==ZYDIS_MNEMONIC_ADD && op.ins.operand_count_visible==2 &&
                op.op[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
            // Aligning a supplied destination down to a power-of-two
            // boundary preserves its provenance. Never turn an integer
            // mask or a frame-derived pointer into a supplied object.
            if (!derived && !caller && m==ZYDIS_MNEMONIC_AND && op.ins.operand_count_visible==2 &&
                op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.op[0].size==64 &&
                op.op[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.op[1].imm.value.s<0 &&
                std::has_single_bit(UINT64_C(0)-op.op[1].imm.value.u))
                supplied|=old&regs.written;
            if (!derived && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA || sum) &&
                op.ins.operand_count_visible==2 && op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op.op[0].size==64 && op.op[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                (caller || (regs.read&old))) {
                if (auto id=gpr_number(op.op[0].reg.value);id>=0 && id!=4 &&
                    (op.op[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.op[0].reg.value!=op.op[1].reg.value))
                    supplied|=1u<<id;
            }
            if (derived) aliases|=written;
            else for (auto bits=aliases&written;bits;bits&=bits-1) {
                const auto reg=std::countr_zero(bits);
                const bool killed=reg<16 ? reg!=4 && micro.gpr(reg).replaced==UINT64_MAX :
                                          micro.low_vector(reg-16).replaced==15;
                if (killed) aliases&=~(UINT64_C(1)<<reg);
            }
            return to_stack;
        }
    };
    const Decoder &decoder;
    const Image &image;
    CallSite &site;
    Input initial;
    std::int64_t entry=Frame::unknown;
    bool known=false,unwind=false,assumed=false,prepared=false;
    // Every coordinate is relative to the caller's physical entry RSP,
    // including when the prefix starts inside an unwind-described frame.
    std::int64_t ceiling=0;
    std::uint32_t saved_home=0;
    std::optional<MemoryUse> protected_slot;
    bool caller_bounds=false;
    // Only the failed save check of an explicit origin may try this
    // projection. Nothing it derives is a call effect or a cache entry.
    bool tentative=false,unresolved=false;
    bool explicit_origin() const {return site.source && (!protected_slot || caller_bounds);}
    unsigned save=FunctionCFG::absent;
    std::span<const unsigned> checked_indexed;
    // A setup can dominate a loop rather than appear in its body.
    // Follow only an incoming pointer that the complete footprint leaves
    // untouched, including every prior iteration. Calls to other targets
    // and frame changes are hard boundaries for this projection.
    struct Seed {StackValue value; std::uint32_t at=UINT32_MAX; bool supplied=false,alias=false;};
    std::array<Seed,16> seeds{};
    unsigned untouched=0;
    std::uint32_t first=0,anchor=0,last=0;
    void prepare(Input &input,ZydisRegister reg,std::uint32_t ip,std::int64_t sp) {
        const auto id=gpr_number(reg);
        if (!site.source || !unwind || id<0 || id==4 || id==5) return;
        const auto bit=1u<<id;
        if (!(untouched&bit) || (input.aliases&bit) || (input.supplied&bit) ||
            input.state.regs.values[id].kind!=StackValue::Unknown) return;
        const auto &cfg=*site.source;
        if (cfg.instructions.empty() || cfg.instructions.front().ip!=first ||
            cfg.has_extra_entry(first)) return;
        auto &seed=seeds[id];
        if (seed.at!=ip) {
            seed={.at=ip};
            const auto use=cfg.index_at(ip),end=cfg.index_at(site.ip);
            if (use==FunctionCFG::absent || end==FunctionCFG::absent) return;
            const auto &call=cfg.instructions[end];
            if (call.flow!=Flow::Call || call.target==FunctionCFG::absent) return;
            auto &work=site.projection.work;
            using Step=BraunSSA::Step;
            const auto replay=[&](unsigned pos) {
                const auto &line=cfg.instructions[pos];
                if (line.ip<first || line.ip>=last || line.interrupt || line.no_return) return Step::Barrier;
                if (line.flow==Flow::Call)
                    return line.target==call.target ? Step::Pass : Step::Barrier;
                const auto view=cfg.micro_ir().read(image,line.ip,line.length);
                if (!view || micro::opaque(*view.ins)) return Step::Barrier;
                const auto defs=view.gprs().written;
                if (defs&(1u<<4)) return Step::Barrier;
                return defs&bit ? Step::Write : Step::Pass;
            };
            const BraunSSA ssa(cfg,first,use,work.remaining,replay);
            auto defs=ssa.sources();
            if (ssa.bounded() || defs.unresolved || defs.from_entry || defs.writers.empty()) return;
            std::optional<StackValue> address;
            bool all=true;
            for (auto pos:defs.writers) {
                if (!work.spend()) {seed.alias=true;return;}
                const auto &line=cfg.instructions[pos];
                const auto view=cfg.micro_ir().read(image,line.ip,line.length);
                if (!view || view.ins->operand_count_visible!=2 || view.operands[0].size!=64 ||
                    view.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    gpr_number(view.operands[0].reg.value)!=id) {all=false;continue;}
                const auto &src=view.operands[1];
                if (view.ins->mnemonic==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    src.mem.base==ZYDIS_REGISTER_RSP) {
                    seed.alias=true;
                    if (src.mem.index!=ZYDIS_REGISTER_NONE || view.ins->address_width!=64) {all=false;continue;}
                    const auto at=sp+src.mem.disp.value;
                    if (address && address->low!=at) all=false;
                    address=StackValue{StackValue::Offset,at,at};
                } else if (view.ins->mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                           src.mem.base!=ZYDIS_REGISTER_RSP && src.mem.base!=ZYDIS_REGISTER_RBP) {
                    seed.supplied=true;
                } else all=false;
            }
            if (!all || seed.alias) {
                if (all && address && !seed.supplied) seed.value=*address;
                seed.supplied=false;
            }
        }
        if (seed.alias) input.aliases|=bit;
        if (seed.supplied) input.supplied|=bit;
        if (seed.value.kind==StackValue::Offset) input.state.regs.values[id]=seed.value;
    }
    bool call_frame(const AbiDescriptor &abi) const {
        return abi.call_frame(entry+AbiDescriptor::word) && entry+abi.entry_stack()<=ceiling;
    }
    bool forward_fill(std::uint32_t ip) const {
        // DF is clear at a Win64 interface. A local STD or a flags
        // restore still takes precedence over that contract.
        const auto &cfg=*site.source;
        const auto pos=cfg.index_at(ip);
        if (pos==FunctionCFG::absent) return false;
        auto &budget=site.projection.work.remaining;
        const auto start=cfg.instructions.front().ip;
        const BraunSSA flags(cfg,start,pos,budget,[&](unsigned i) {
            using Step=BraunSSA::Step;
            const auto &item=cfg.instructions[i];
            const auto op=cfg.micro_ir().read(image,item.ip,item.length);
            if (!op || micro::opaque(*op.ins)) return Step::Barrier;
            if (item.flow==Flow::Call)
                return abi_at(image,item.ip).id==win64_abi.id ? Step::Write : Step::Barrier;
            if (!(op.flags().written&ZYDIS_CPUFLAG_DF)) return Step::Pass;
            return op.ins->mnemonic==ZYDIS_MNEMONIC_CLD ? Step::Write : Step::Barrier;
        });
        return flags.size() && !flags.bounded() && !flags.sources().unresolved &&
               abi_at(image,start).id==win64_abi.id;
    }
    // Unwind identifies a physical prefix. Every route to the use
    // must keep its SP (and, for a biased frame, its frame register).
    bool intact_frame(unsigned before,std::uint32_t start,std::uint32_t anchor,std::uint32_t end,bool based) {
        const auto &cfg=*site.source;
        const auto body=cfg.index_at(anchor);
        if (!body || body==FunctionCFG::absent || cfg.owner[body-1]!=0 ||
            cfg.instructions.front().ip!=start || cfg.has_extra_entry(start) || !cfg.predecessors(0).empty())
            return false;
        using Step=BraunSSA::Step;
        auto &work=site.projection.work;
        const BraunSSA ssa(cfg,start,before,work.remaining,[&](unsigned i) {
            if (i==body-1) return Step::Write;
            const auto &line=cfg.instructions[i];
            if (i<body || line.ip>=end || line.interrupt || line.no_return) return Step::Barrier;
            const auto op=cfg.micro_ir().read(image,line.ip,line.length);
            if (!op || micro::opaque(*op.ins)) return Step::Barrier;
            if (line.flow!=Flow::Call) {
                const auto &block=cfg.blocks[cfg.owner[i]];
                if (!based && i==block.last && block.exit==FunctionCFG::Exit::Unresolved) return Step::Barrier;
                return op.gprs().written&(based ? 0x30 : 0x10) ? Step::Barrier : Step::Pass;
            }
            if (call_to_next(*op.ins) || abi_at(image,line.ip).id!=AbiId::Win64) return Step::Barrier;
            if (!based) return second_return(image,line.ip,*op.ins) ? Step::Barrier : Step::Pass;
            const auto kept=preservation(decoder,image,line.ip,*op.ins,ZYDIS_REGISTER_RBP,
                                         true,nullptr,0,nullptr,nullptr,&work);
            return kept==CallEffect::Unproved ? Step::Barrier : Step::Pass;
        });
        return !ssa.bounded() && ssa.size() && ssa[ssa.root()].kind==BraunSSA::Kind::Write;
    }
    std::optional<Image::StackAllocation> biased_frame(unsigned &bias) {
        const auto row=image.runtime_piece(site.ip);
        if (!row || !row->win64_unwind || row->handler || row->begin!=row->entry ||
            row->end!=row->entry_end || abi_at(image,row->entry).id!=AbiId::Win64) return {};
        const auto &cfg=*site.source;
        const auto before=cfg.index_at(site.caller.empty() ? site.ip : site.caller.front());
        if (before==FunctionCFG::absent) return {};
        const auto fp=checked_pointer_frame(image,row->begin,row->end,nullptr,FrameAnchor::AnyVerified);
        if (!fp || fp->probe_call || fp->body>cfg.instructions[before].ip ||
            !site.projection.work.spend(fp->body-row->begin) ||
            !intact_frame(before,row->entry,fp->body,row->end,true)) return {};
        bias=fp->bias;
        return Image::StackAllocation{row->begin,fp->body,row->end,fp->bytes,0,fp->first_save,0,8*fp->count};
    }
    bool start(bool relative) {
        site.checked_store=true;
        auto &state=initial.state;
        auto &frame=state.frame;
        auto &work=site.projection.work;
        const auto win64=!image.sysv_abi();
        auto allocation=win64 ? image.fixed_stack_allocation(site.ip) : std::nullopt;
        unsigned bias=0;
        if (win64 && !allocation && caller_bounds && site.source && !site.frame_entry)
            allocation=biased_frame(bias);
        unsigned probe=FunctionCFG::absent;
        const auto advance=[&](std::uint32_t ip) {
            Input::Reload reload;
            bool save=false,descent=false,call=false;
            // A call invalidates memory copies, but a proved saved register
            // can still identify the exact local passed to a later callee.
            const auto sp=frame.sp;
            unsigned saved=0;
            std::optional<std::uint32_t> literal;
            MemoryDef clear;
            std::array<std::int64_t,16> offsets;
            const auto observe=[&](const Instruction *op) {
                if (!op || opaque(op->ins)) {
                    initial.aliases=UINT64_MAX;
                    initial.escaped=true;
                    initial.spills.forget_values();
                    return;
                }
                if (win64 && caller_bounds && site.source && (op->ins.attributes&ZYDIS_ATTRIB_HAS_REP)) {
                    const auto count=state.regs.values[1],value=state.regs.values[0];
                    const auto base=state.regs.values[7].slot();
                    if (const auto *dst=repeat_destination(*op);dst && sp!=Frame::unknown && base>=sp && base<0 &&
                        count.kind==StackValue::Number && count.low==count.high && count.low>1 &&
                        value.kind==StackValue::Number && !value.high && dst->size && !(dst->size&7)) {
                        const auto bytes=count.low*(dst->size/8);
                        if (base+bytes<=0 && bytes<=UINT32_MAX/8 && forward_fill(ip)) {
                            clear={base,bytes};
                            clear.element_bytes=dst->size/8;
                            clear.fill_width=1;
                        }
                    }
                }
                // A loop can repeatedly pass a local through a preserved
                // register. Query it at the MOV, before a later assignment
                // to that register could change the address at the call.
                if (unwind && caller_bounds && op->ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    op->op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op->op[0].size==64 &&
                    op->op[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op->op[1].size==64 &&
                    abi_at(image,site.ip).ordinal(gpr_number(op->op[0].reg.value))>=0)
                    prepare(initial,op->op[1].reg.value,ip,sp);
                initial.aliases_stack(*op,reload,true);
                call=op->ins.meta.category==ZYDIS_CATEGORY_CALL;
                if (tentative && bias && frame.bp!=Frame::unknown) {
                    const auto &cfg=*site.source;
                    const auto &ins=op->ins;
                    if (ins.meta.category==ZYDIS_CATEGORY_CALL) probe=cfg.index_at(ip);
                    else if (probe!=FunctionCFG::absent) {
                        if (ins.mnemonic==ZYDIS_MNEMONIC_SUB && ins.operand_count_visible==2 &&
                            op->op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op->op[0].reg.value==ZYDIS_REGISTER_RSP &&
                            op->op[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op->op[1].reg.value==ZYDIS_REGISTER_RAX) {
                            const auto &line=cfg.instructions[probe];
                            const auto pos=cfg.index_at(ip);
                            const auto info=cfg.micro_ir().read(image,line.ip,line.length);
                            descent=pos!=FunctionCFG::absent && probe<pos && cfg.owner[probe]==cfg.owner[pos] &&
                                info && work.spend(96) && stack_descent(image,line.ip,*info.ins);
                        }
                        if (MicroOp{&ins,std::span(op->op).first(ins.operand_count),{}}.gprs().written&0x31)
                            probe=FunctionCFG::absent;
                    }
                }
                // A raw, complete prefix can still expose a physical save
                // when there is no matching unwind row.
                if (win64 && site.frame_entry && !allocation) {
                    const bool push=op->ins.mnemonic==ZYDIS_MNEMONIC_PUSH;
                    const auto &src=op->op[push ? 0 : 1];
                    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (push || op->op[0].type==ZYDIS_OPERAND_TYPE_MEMORY)) {
                        const auto id=gpr_number(src.reg.value);
                        save=(push || op->ins.mnemonic==ZYDIS_MNEMONIC_MOV) && src.size==64 &&
                            id>=0 && (win64_abi.preserved_gpr()&(1u<<id));
                        if (xmm_store_copy(op->ins,op->op)) {
                            const auto id=xmm_id(src.reg.value);
                            save=id>=0 && id<16 && (win64_abi.preserved_xmm()&(1u<<id));
                        }
                    }
                }
                if (op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && op->ins.operand_count_visible==2 &&
                    op->op[0].size==32 && stack_address_operand(*op,op->op[0]) &&
                    op->op[0].mem.base==ZYDIS_REGISTER_RSP && op->op[0].mem.index==ZYDIS_REGISTER_NONE) {
                    const auto &src=op->op[1];
                    if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) literal=std::uint32_t(src.imm.value.u);
                    else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        const auto v=state.regs.get(frame,src.reg.value);
                        if (v.kind==StackValue::Number && v.low==v.high) literal=std::uint32_t(v.low);
                    }
                }
                if (op->ins.meta.category!=ZYDIS_CATEGORY_CALL || !frame.entry_coordinates ||
                    sp==Frame::unknown || second_return(image,ip,op->ins)) return;
                const auto &abi=abi_at(image,ip);
                if (abi.id==AbiId::Unknown) return;
                unsigned same=0;
                if (untouched && op->ins.raw.imm[0].is_relative && site.source) {
                    const auto pos=site.source->index_at(site.ip);
                    const auto dest=std::int64_t(ip)+op->ins.length+op->ins.raw.imm[0].value.s;
                    if (pos!=FunctionCFG::absent && site.source->instructions[pos].target!=UINT32_MAX &&
                        dest==site.source->instructions[pos].target) same=untouched;
                }
                for (auto mask=(abi.preserved_gpr()|same)&unsigned(initial.aliases);mask;mask&=mask-1) {
                    const auto reg=std::countr_zero(mask);
                    const auto off=state.regs.values[reg].slot();
                    if (off==Frame::unknown || !work.spend()) continue;
                    const auto root=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+reg);
                    const auto kept=(same&(1u<<reg)) ? CallEffect::Preserved :
                        preservation(decoder,image,ip,op->ins,root,true,nullptr,0,nullptr,nullptr,tentative ? &work : nullptr);
                    if (kept==CallEffect::Unproved &&
                        (!tentative || op->ins.raw.imm[0].is_relative || !(abi.preserved_gpr()&(1u<<reg)))) continue;
                    if (kept!=CallEffect::Preserved) frame.assumes_call_frame=true;
                    offsets[reg]=off;
                    saved|=1u<<reg;
                }
            };
            auto write=StackTransfer::advance(decoder,image,ip,state,true,false,nullptr,false,nullptr,observe);
            // The closed call transfer includes the return slot, the
            // callee's frame and any separate caller output. A pointer
            // spill survives only outside the entire write footprint.
            if (call && !initial.spills.empty()) {
                if (frame.entry_coordinates && sp==frame.sp && write.bytes>0 &&
                    !write.all_below && work.spend(initial.spills.size()))
                    initial.spills.store(write,false,{},false);
                else initial.spills.forget_values();
            }
            if (descent && frame.sp==Frame::unknown) {
                // Relative to the highest possible RSP, fixed RBP
                // locals are closest to the callee's save. Import no
                // old RSP aliases or pointer values into this epoch.
                frame.sp=sp;
                state.regs={};
                initial.spills.forget_values();
                arguments.clear();
            }
            if (save && write.bytes>0) {
                ceiling=std::min(ceiling,write.address);
                saved_home|=Image::StackAllocation::home_bytes(write.address,write.address+write.bytes);
            }
            if (literal && write.bytes==4 && write.source==1) {
                write.fill_width=4;
                write.pattern=*literal;
            }
            append(clear.bytes ? clear : write);
            reload.apply(state);
            if (frame.entry_coordinates && sp==frame.sp)
                for (;saved;saved&=saved-1) {
                    const auto reg=std::countr_zero(saved);
                    state.regs.values[reg]={StackValue::Offset,offsets[reg],offsets[reg]};
                }
        };
        const auto prefix=site.caller;
        if (!work.spend(static_cast<unsigned>(prefix.size()))) return false;
        if (site.frame_entry) {
            for (auto ip:prefix) advance(ip);
            known=frame.entry_coordinates && frame.sp!=Frame::unknown;
        }
        if (!known) site.needs_caller_path=!site.reaches_entry;
        if (allocation) {
            first=allocation->begin;
            anchor=allocation->body;
            last=allocation->end;
            ceiling=allocation->stack_pointer()+allocation->outgoing();
            saved_home=allocation->saved_home;
            if (!known) {
                if (site.frame_entry && !work.spend(static_cast<unsigned>(prefix.size()))) return false;
                initial={};
                arguments.clear();
                frame.sp=allocation->stack_pointer();
                if (bias) {
                    frame.assumes_call_frame=true;
                    frame.bp=frame.sp+bias;
                    initial.note_stack();
                }
                unwind=true;
                bool in_body=false;
                for (auto ip:prefix) {
                    if (ip<allocation->begin || ip>=allocation->end) return false;
                    if (ip<allocation->body) {
                        if (in_body) return false;
                        continue;
                    }
                    in_body=true;
                    const auto before=frame.sp;
                    advance(ip);
                    if (tentative && bias && frame.bp!=before+bias) return false;
                    if (!frame.entry_coordinates || frame.sp!=before) {
                        unresolved=bias && frame.entry_coordinates && frame.sp==Frame::unknown;
                        return false;
                    }
                }
                known=true;
            }
        }
        if (!known) {
            if (!relative) return false;
            // Even without an absolute frame, a visible stack pointer
            // cannot be treated as an unrelated incoming object.
            if (!site.frame_entry)
                for (auto ip:prefix) advance(ip);
        }
        if (frame.sp==Frame::unknown || (known && frame.sp>0)) return false;
        initial.note_stack();
        frame.sp-=AbiDescriptor::word;
        entry=frame.sp;
        return true;
    }
    // A scalar array can coexist with unrelated spilled pointers. The
    // domain belongs to one physical read, in caller-entry coordinates.
    struct ReadDomain {
        MemoryUse area;
        unsigned operand;
        bool conditional;
    };
    // SavedInput can identify a local scalar array whose base is
    // carried across registers and exact spills. Keep the same alias
    // checks as for caller arrays. The bounds on the actual indices
    // are checked separately before publishing any conditional answer.
    struct LocalArray {
        MemoryUse cells{};
        std::int64_t floor=0;
        std::vector<unsigned> reads,indirect;
    };
    const LocalArray *local=nullptr;
    // A cleared aggregate may carry its length in the last cell.
    // Try [0, capacity] as an invariant: the caller establishes zero,
    // all updates must preserve that interval, and step() checks every
    // other store for overlap. No trial facts leave this projection.
    struct CountedCells {
        MemoryUse cells,field;
        unsigned root;
        std::vector<unsigned> updates,accesses;
    };
    std::vector<CountedCells> counted;
    // CMP consumes an argument directly. Offsets come from the same
    // settled stack states as the save/restore identities.
    using StackLimit=std::pair<unsigned,std::int64_t>;
    std::span<const StackLimit> compared;
    void counted_cells(const FunctionCFG &cfg,const MemoryDef &zero,unsigned reg) {
        const unsigned stride=zero.element_bytes;
        const auto size=unsigned(zero.bytes)-stride,capacity=size/stride;
        CountedCells candidate{{zero.address,size*8},{zero.address+size,0},reg};
        auto &budget=site.projection.work;
        if (!budget.spend(unsigned(cfg.instructions.size()))) return;
        IntegerInputs args=actual;
        std::vector<IntegerDemand> demands;
        std::vector<std::pair<unsigned,unsigned>> cursors;
        bool used=false;
        for (unsigned i=0;i<cfg.instructions.size();++i) {
            const auto &row=cfg.instructions[i];
            const auto op=cfg.micro_ir().read(image,row.ip,row.length);
            // The cursor seed, each end LEA and all length accesses
            // must use the very same root established in block zero.
            if (!op || row.flow==Flow::Call) return;
            const auto access=op.gpr(reg);
            if (access.written && (used || i>=prologue)) return;
            used|=bool(access.read);
            if (i<prologue && op.ins->mnemonic!=ZYDIS_MNEMONIC_MOVZX) continue;
            if (op.ins->operand_count_visible!=2 || op.ins->address_width!=64 ||
                (op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) continue;
            const auto &dst=op.operands[0],&src=op.operands[1];
            const auto &v=dst.type==ZYDIS_OPERAND_TYPE_MEMORY ? dst : src;
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) continue;
            const auto id=unsigned(gpr_number(v.mem.base)),index=unsigned(gpr_number(v.mem.index));
            if (id==reg && v.mem.index==ZYDIS_REGISTER_NONE && v.mem.disp.value==size) {
                if (!v.size || (v.size&7) || v.size>stride*8 ||
                    (candidate.field.bits && candidate.field.bits!=v.size)) return;
                candidate.field.bits=v.size;
                if (op.ins->mnemonic==ZYDIS_MNEMONIC_MOVZX && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    dst.size>=32 && capacity<=fixed_width::low(v.size)) {
                    args.loads.push_back({i,0,capacity});
                } else if (op.ins->mnemonic==ZYDIS_MNEMONIC_MOV && dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                           src.type==ZYDIS_OPERAND_TYPE_REGISTER && !fixed_width::byte_shift(src.reg.value)) {
                    demands.push_back({i,unsigned(gpr_number(src.reg.value))});
                    candidate.updates.push_back(i);
                } else return;
            } else if (i>=prologue && !v.mem.disp.value && v.size==stride*8 && id<16 && id!=4 &&
                       (op.ins->mnemonic==ZYDIS_MNEMONIC_MOV || fixed_memory_update(*op.ins))) {
                if (id==reg && index<16 && index!=4 && v.mem.scale==stride)
                    demands.push_back({i,index});
                else if (id!=reg && v.mem.index==ZYDIS_REGISTER_NONE)
                    cursors.emplace_back(i,id);
            }
        }
        if (candidate.updates.empty() || args.loads.size()==actual.loads.size()) return;
        std::ranges::sort(args.loads,{},&IntegerInputs::Load::position);
        if (!entered_registers(image,cfg,demands,args,budget.remaining)) return;
        // A read/modify/store sequence before the same unique update
        // has exactly one induction variable and one stopping test.
        std::optional<WalkExtent> extent;
        unsigned prior=0;
        const auto walk=[&](unsigned pos,unsigned r,unsigned root,unsigned last) {
            if (!extent || r!=prior || pos>=extent->update || cfg.owner[pos]!=cfg.owner[extent->update]) {
                extent=entered_walk(image,cfg,pos,r,root,args,budget.remaining);
                prior=r;
            }
            return extent && extent->last<=last;
        };
        for (const auto &d:demands) {
            if (d.value.is_bottom()) return;
            if (std::ranges::binary_search(candidate.updates,d.position)) {
                if (d.value.hi>capacity) return;
            } else {
                if (d.value.hi>=capacity) {
                    if (!d.value.is_top() || !walk(d.position,d.reg,FunctionCFG::absent,capacity-1)) return;
                }
                candidate.accesses.push_back(d.position);
            }
        }
        extent.reset();
        for (auto [pos,base]:cursors)
            if (walk(pos,base,reg,size-stride)) candidate.accesses.push_back(pos);
        if (!budget.remaining || candidate.accesses.empty()) return;
        std::ranges::sort(candidate.accesses);
        counted.push_back(std::move(candidate));
    }
    void loop_inputs(const FunctionCFG &cfg,const Input &in) {
        if (!caller_bounds || !prepared || !cfg.may_repeat || !prologue || in.escaped) return;
        auto &budget=site.projection.work;
        if (!arguments.entries().empty()) for (auto [pos,slot]:compared) {
            if (!budget.spend()) return;
            if (pos<prologue) continue;
            const auto at=entry+slot;
            if (const auto n=argument_value(at)) {
                actual.loads.push_back({pos,std::uint32_t(*n)});
                // No update is permitted, including a torn or unknown
                // store from a different arm or a later loop iteration.
                counted.push_back({{},{at,32},FunctionCFG::absent});
            }
        }
        for (const auto &e:arguments.entries()) {
            const auto &zero=e.write;
            if (zero.fill_width!=1 || !zero.element_bytes || zero.pattern || zero.stride_shift ||
                zero.bytes<=zero.element_bytes || zero.bytes%zero.element_bytes ||
                zero.address<entry+abi_at(image,site.ip).entry_stack() ||
                zero.address+zero.bytes>ceiling) continue;
            const MemoryUse area{zero.address,unsigned(zero.bytes)*8};
            if (!budget.spend(in.spills.size())) return;
            if (in.spills.reaches(area)) continue;
            const auto last=arguments.reaching(UINT32_MAX,area,&budget.remaining);
            if (last.position!=int(e.position) || last.overlap!=AliasClass::MustAlias) continue;
            for (unsigned r=0;r<16;++r) if (r!=4 && r!=5 && in.state.regs.values[r].slot()==zero.address)
                counted_cells(cfg,zero,r);
        }
    }
    struct IndexUse {
        std::optional<ReadDomain> read;
        const CountedCells *array=nullptr;
        bool dynamic=false,indirect=false;
    };
    bool step(Input &input,std::uint32_t ip,const Instruction &op,bool allow_unknown,
              unsigned position=FunctionCFG::absent,const IndexUse *use=nullptr) {
        auto &state=input.state;
        const auto before=state.frame.sp;
        Input::Reload reload;
        const auto supplied=input.supplied;
        const auto ordinary=allow_unknown && prepared && (!protected_slot || caller_bounds) ?
            (caller_bounds ? before : entry+abi_at(image,site.ip).entry_stack()) : 0;
        const ZydisDecodedOperand *isolated=nullptr;
        if (use && use->array) {
            const auto &a=*use->array;
            if (input.escaped || state.regs.values[a.root].slot()!=a.cells.address) return false;
            bounds=assumed=true;
        }
        if (use && use->read && (local || use->array)) {
            const auto &read=*use->read;
            const auto &arg=op.op[read.operand];
            const auto at=state.regs.address(state.frame,op,arg).slot();
            if (at!=Frame::unknown && (at<read.area.address || at+arg.size/8>read.area.end())) return false;
        }
        if (use && use->read && !input.escaped && !input.spills.empty()) {
            const auto &read=*use->read;
            if (!site.projection.work.spend(input.spills.size())) return false;
            if (!input.spills.reaches(read.area)) {
                isolated=&op.op[read.operand];
                if (read.conditional) bounds=assumed=true;
            } else if (use->array) return false;
        }
        const bool indirect=use && use->indirect;
        const bool alias=input.aliases_stack(op,reload,false,ordinary,isolated,indirect);
        if (tentative && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && reload.dest>=0)
            input.reloaded|=1u<<reload.dest;
        if (use && use->array && input.escaped) return false;
        if (position<prologue) argument(op,state,position,reload);
        const auto write=StackTransfer::apply(decoder,image,ip,op,state,false,false,nullptr,true);
        if (position<prologue && !arguments.entries().empty()) append(write);
        reload.apply(state);
        const auto sp=state.frame.sp;
        if (sp==Frame::unknown || sp>entry) return false;
        if (!write.bytes) return true;
        if (position>=prologue && !site.projection.work.spend(unsigned(counted.size()))) return false;
        if (position>=prologue) for (const auto &a:counted) {
            if (use && use->array==&a) continue;
            if (std::ranges::binary_search(a.updates,position)) {
                if (write.address!=a.field.address || write.bytes!=a.field.bits/8) return false;
            } else if (write.alias(a.field)!=AliasClass::NoAlias) return false;
        }
        // The local roots were recovered through explicit spills below
        // the array. A substituted destination touching any of these
        // cells invalidates even an otherwise safe store.
        if (local && write.bytes>0 && std::ranges::binary_search(local->indirect,position) &&
            write.overlaps(entry+local->floor,entry+local->cells.address)) return false;
        // A caller may make a previously bounded dynamic address
        // concrete. A definite collision always wins over that bound.
        if (!checked_indexed.empty() && std::ranges::binary_search(checked_indexed,position)) {
            if (local && write.bytes>0 && (write.address<entry+local->cells.address ||
                write.address+write.bytes>entry+local->cells.end())) return false;
            if (write.bytes<0 || (op.ins.operand_count_visible &&
                op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY && write.bytes>op.op[0].size/8)) {
                assumed=true;
                return true;
            }
        }
        if (use && use->dynamic && allow_unknown && (write.bytes<0 || write.bytes>op.op[0].size/8)) {
            bounds=assumed=true;
            return true;
        }
        if (write.bytes<0) {
            if (alias && (!indirect || input.escaped)) {
                unresolved=!input.escaped && prepared;
                return false;
            }
            if (!allow_unknown) {
                if (!prepared || !supplied || op.ins.address_width!=64) return false;
                const auto *dst=op.ins.operand_count_visible ? &op.op[0] : repeat_destination(op);
                if (!dst || dst->type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                    dst->mem.segment==ZYDIS_REGISTER_FS || dst->mem.segment==ZYDIS_REGISTER_GS) return false;
                const auto base=gpr_number(dst->mem.base);
                if (base<0 || !(supplied&(1u<<base))) return false;
            }
            assumed=true;
            return true;
        }
        if (protected_slot && position>save && write.alias(*protected_slot)!=AliasClass::NoAlias)
            return false;
        const auto region=write_region(write,before,sp,entry,ceiling,image.sysv_abi() ? sysv64_abi.red_zone : 0);
        if (region==WriteRegion::Private || (known && region==WriteRegion::Caller)) return true;
        // The Win64 caller also owns the incoming home area. Both
        // return slots bounding the live frame remain excluded.
        const auto &abi=abi_at(image,site.ip);
        if (known && abi.shadow && call_frame(abi) && write.address>=AbiDescriptor::word &&
            write.address+write.bytes<=abi.entry_stack() &&
            !(saved_home&Image::StackAllocation::home_bytes(write.address,write.address+write.bytes))) {
            initial.state.frame.assumes_call_frame=true;
            return true;
        }
        return false;
    }
    bool finish() {
        if (tentative && (!prepared || bounds || !site.projection.work.remaining)) return false;
        if (site.prior_counts && (!prepared || assumed || bounds || !site.projection.work.remaining)) return false;
        site.assumes_frame|=initial.state.frame.assumes_call_frame;
        site.unwind_frame|=unwind;
        site.assumes_bounds|=bounds;
        // A predecessor may still supply the actual destination even
        // when unwind metadata has already established the frame size.
        site.needs_caller_path=assumed && !site.frame_entry;
        return true;
    }
    bool path(std::span<const std::uint32_t> steps) {
        if (!start(false) || !site.projection.work.spend(static_cast<unsigned>(steps.size()))) return false;
        for (auto ip:steps) {
            Instruction op;
            if (!decoder.read(image,ip,op) || opaque(op.ins) || !step(initial,ip,op,false)) return false;
        }
        return initial.state.frame.sp==entry && finish();
    }
    IntegerInputs actual;
    MemoryTrace arguments;
    unsigned prologue=0;
    void append(MemoryDef write) {
        if (write.bytes<0) arguments.clear();
        else if (write.fill_width || !arguments.entries().empty())
            arguments.append(static_cast<unsigned>(arguments.entries().size()),write);
    }
    std::optional<std::uint64_t> argument_value(std::int64_t at) const {
        if (at<entry+abi_at(image,site.ip).entry_stack() || at>ceiling-4) return {};
        const auto match=arguments.reaching(UINT32_MAX,{at,32},&site.projection.work.remaining);
        if (match.overlap!=AliasClass::MustAlias || match.position<0) return {};
        return arguments[unsigned(match.position)].filled(at,32);
    }
    void argument(const Instruction &op,const StackTransfer::State &state,unsigned pos,Input::Reload &reload) {
        if (arguments.entries().empty() || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
            op.ins.operand_count_visible!=2 || op.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.op[0].size!=32 || !stack_address_operand(op,op.op[1]) ||
            op.op[1].mem.base!=ZYDIS_REGISTER_RSP || op.op[1].mem.index!=ZYDIS_REGISTER_NONE) return;
        const auto value=argument_value(state.regs.address(state.frame,op,op.op[1]).slot());
        if (!value) return;
        const auto id=gpr_number(op.op[0].reg.value);
        if (id<0 || id==4 || id==5) return;
        actual.loads.push_back({pos,static_cast<std::uint32_t>(*value)});
        reload={id,{StackValue::Number,std::int64_t(*value),std::int64_t(*value)}};
    }
    // Widen a physical index once per invocation and instruction. A
    // missing proof leaves the ordinary stack-transfer result untouched.
    struct IndexFact {
        StackValue value;
        bool dynamic=false;
        unsigned base=FunctionCFG::absent;
        std::optional<unsigned> minimum;
        std::optional<bool> descending;
    };
    std::map<unsigned,IndexFact> indices;
    unsigned grouped=0;
    std::optional<CFGOrder> order;
    bool bounds=false;
    // Origin-only conditional evidence. A counted array walk can depend
    // on a runtime length. Never answer an unqualified query with that
    // assumption, nor override a finite range, a failed proof budget,
    // an incoming raw subscript, or an observed collision.
    // A full unsigned bound says nothing about a negative stride or
    // a raw incoming subscript. Require a local initializer and a
    // positive update on a repeatable path, following complete copies.
    struct Limit {
        bool variable=false,checked=false;
        static bool runtime(const fixed_width::KnownFacts &v) {
            // A widened induction domain can still have a fixed parity
            // and a zero-extended high half. A finite cap or an explicit
            // alternative set must not be replaced by an assumption.
            if (v.is_bottom() || v.full() || v.alternatives.count) return false;
            // A signed positivity guard on a runtime length may leave
            // the high half unknown. It does not prove a literal cap.
            const auto stride=v.stride_shift() ? fixed_width::low(v.stride_shift()) : UINT64_C(0);
            if (!v.lane.shift && v.lane.width>=32 && v.lane.negative.is_bottom() &&
                v.lane.positive.lo<=stride+1 && v.lane.positive.hi==(fixed_width::low(v.lane.width-1)&~stride) &&
                v.lo<=stride+1 && (v.known&(UINT64_C(1)<<(v.lane.width-1)))) return true;
            const auto mask=v.hi<=UINT32_MAX ? UINT64_C(0xffffffff) : UINT64_MAX;
            return (v.known&mask)==stride && v.lo==(v.value&stride) && v.hi==((mask&~stride)|v.lo);
        }
    };
    struct ArrayCounter {
        using Use=InputSSA::Use;
        using Bank=InputSSA::Bank;
        const Image &image;
        const FunctionCFG &cfg;
        const CFGOrder &order;
        AbiBudget &work;
        ZydisRegister array;
        std::int64_t depth;
        std::map<std::pair<unsigned,int>,Limit> &limits;
        const CallSite &site;
        std::set<unsigned> updates;
        unsigned seed=0;
        std::uint64_t steps=0;
        bool advanced=false;
        const CallerWrites *invoked=nullptr;
        bool controlled(unsigned pos,ZydisRegister reg,std::int64_t step) {
            const auto &b=cfg.blocks[cfg.owner[pos]];
            const auto read=[&](unsigned i) {
                const auto &line=cfg.instructions[i];
                if (!work.spend()) return MicroOp{};
                return cfg.micro_ir().read(image,line.ip,line.length);
            };
            // A published element count may itself feed later subscripts.
            // Accept only a unit update immediately written back through
            // the unchanged caller pointer, before any later alias.
            if (array!=ZYDIS_REGISTER_NONE && step==1 && pos<b.last) {
                const auto op=read(pos+1);
                if (op && op.ins->mnemonic==ZYDIS_MNEMONIC_MOV && op.ins->address_width==64 &&
                    !(op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT) &&
                    op.operands[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.operands[0].mem.base==array &&
                    op.operands[0].mem.index==ZYDIS_REGISTER_NONE && !op.operands[0].mem.disp.value &&
                    op.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.operands[1].reg.value==reg &&
                    b.taken!=cfg.owner[pos]) return true;
            }
            if (!b.split() || b.fall==b.taken || b.last<pos+2) return false;
            const auto kept=order.successors(cfg.owner[pos]);
            if (kept.size()!=1 || (invoked && kept[0]!=b.fall)) return false;
            const auto jump=read(b.last),test=read(b.last-1);
            if (!jump || !test || test.ins->operand_count_visible!=2 ||
                test.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            const auto &a=test.operands[0],&c=test.operands[1];
            const auto &j=*jump.ins;
            if (!((j.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (j.opcode&0xf0)==0x70) ||
                  (j.opcode_map==ZYDIS_OPCODE_MAP_0F && (j.opcode&0xf0)==0x80))) return false;
            auto repeat=(j.opcode&15)^(kept[0]==b.taken);
            if (repeat<2 || (repeat>=8 && repeat<12)) return false;
            ZydisRegister limit;
            if (test.ins->mnemonic==ZYDIS_MNEMONIC_CMP) {
                if (invoked && repeat==5 && a.reg.value==reg && c.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (test.ins->address_width!=64 || (test.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT) ||
                        c.size!=64 || c.mem.base!=ZYDIS_REGISTER_RSP || c.mem.index!=ZYDIS_REGISTER_NONE ||
                        c.mem.disp.value<0 || c.mem.disp.value+8>depth) return false;
                    return runtime_input({b.last-1,Bank::Stack,c.mem.disp.value});
                }
                if (c.type!=ZYDIS_OPERAND_TYPE_REGISTER || a.reg.value==c.reg.value ||
                    (a.reg.value!=reg && c.reg.value!=reg)) return false;
                if (c.reg.value==reg && repeat!=4 && repeat!=5)
                    repeat^=repeat>=12 ? 3 : 5;
                if (repeat!=2 && repeat!=5 && repeat!=6 && repeat!=12 && repeat!=14) return false;
                limit=a.reg.value==reg ? c.reg.value : a.reg.value;
            } else {
                if (repeat!=5 || a.size<32 ||
                    gpr_number(a.reg.value)==gpr_number(reg) || c.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                    !((test.ins->mnemonic==ZYDIS_MNEMONIC_ADD && c.imm.value.s==-step) ||
                      (test.ins->mnemonic==ZYDIS_MNEMONIC_SUB && c.imm.value.s==step))) return false;
                limit=a.reg.value;
            }
            const auto id=gpr_number(limit);
            if (id<0 || id==4) return false;
            auto [it,fresh]=limits.try_emplace(std::pair{b.last-1,id});
            auto &bound=it->second;
            if (fresh) {
                const IntegerInputs none;
                const auto proof=entered_register(image,cfg,b.last-1,id,invoked ? invoked->actual : none,work.remaining);
                const auto value=proof.value.slice(a.size);
                bound.variable=!proof.bounded && Limit::runtime(value);
            }
            if (!bound.variable || bound.checked) return bound.variable;
            if (invoked && repeat==5) {
                // Equality cannot terminate the loop if the advancing
                // counter and its limit have conflicting fixed bits.
                IntegerDemand pair[]={{b.last-1,unsigned(gpr_number(reg))},{b.last-1,unsigned(id)}};
                if (!entered_registers(image,cfg,pair,invoked->actual,work.remaining)) return false;
                const auto lhs=pair[0].value.slice(a.size),rhs=pair[1].value.slice(a.size);
                if (lhs.is_bottom() || rhs.is_bottom() || ((lhs.value^rhs.value)&lhs.known&rhs.known))
                    return false;
            }
            bound.checked=true;
            bound.variable=false;

            // A countdown widened at the latch can still start from
            // a literal. Inspect its non-latch inputs through the same
            // copies and spill checks as the subscript.
            bound.variable=runtime_input({b.last-1,Bank::Register,id},test.ins->mnemonic!=ZYDIS_MNEMONIC_CMP);
            return bound.variable;
        }
        bool runtime_input(Use use,bool countdown=false) {
            ArrayCounter incoming{image,cfg,order,work,array,depth,limits,site};
            incoming.checking=true;
            incoming.invoked=invoked;
            if (countdown) incoming.omit=use.before;
            return InputSSA{}.read(use,incoming,work.remaining)==1;
        }
        bool checking=false;
        unsigned omit=FunctionCFG::absent;
        Use canonical(Use use) const {return use;}
        InputSSA::Label origin(Use use) const {
            if (use.bank==Bank::Validity) return 1;
            if (!checking || use.bank!=Bank::Register) return InputSSA::unknown;
            const auto pos=site.source->index_at(site.ip);
            const auto arg=entered_register(image,*site.source,pos,unsigned(use.location),{},work.remaining);
            return arg.bounded || !Limit::runtime(arg.value) ? InputSSA::unknown : 1u;
        }
        BraunSSA::Sources sources(Use use,unsigned &remaining) const {
            if (use.bank==Bank::Validity) return {.from_entry=true};
            const auto entry=cfg.instructions.front().ip;
            const auto decode=[&](unsigned i) {
                const auto &line=cfg.instructions[i];
                return cfg.micro_ir().read(image,line.ip,line.length);
            };
            if (use.bank==Bank::Stack)
                return MemorySSA(cfg,entry,use.before,remaining,{use.location,64},[&](unsigned i) {
                    const auto op=decode(i);
                    if (!op || micro::opaque(*op.ins) || op.gpr(4).written || cfg.instructions[i].flow==Flow::Call)
                        return MemoryDef::barrier();
                    if (!op.memory().writes) return MemoryDef{};
                    if (invoked && std::ranges::binary_search(invoked->local->indirect,i)) return MemoryDef{};
                    if (!op.ins->operand_count_visible || op.ins->address_width!=64 ||
                        (op.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return MemoryDef::barrier();
                    const auto &dst=op.operands[0];
                    if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                        !dst.size || (dst.size&7)) return MemoryDef::barrier();
                    // The root is an unchanged caller pointer. Every
                    // indexed store through it also passes the caller
                    // projection, which rejects negative displacements
                    // and unproved subscripts before publishing a result.
                    if (array!=ZYDIS_REGISTER_NONE && dst.mem.base==array && dst.mem.disp.value>=0) return MemoryDef{};
                    if (dst.mem.base!=ZYDIS_REGISTER_RSP || dst.mem.index!=ZYDIS_REGISTER_NONE)
                        return MemoryDef::barrier();
                    return MemoryDef{dst.mem.disp.value,dst.size/8};
                }).sources();
            using Step=BraunSSA::Step;
            return BraunSSA(cfg,entry,use.before,remaining,[&](unsigned i) {
                if (i==omit) return Step::Pass;
                const auto op=decode(i);
                if (!op || micro::opaque(*op.ins) || (!checking && op.gpr(4).written) ||
                    cfg.instructions[i].flow==Flow::Call)
                    return Step::Barrier;
                return op.gpr(unsigned(use.location)).written ? Step::Write : Step::Pass;
            }).sources();
        }
        InputSSA::Copy operands(Use use,unsigned pos) {
            const auto &line=cfg.instructions[pos];
            if (!work.spend()) return {};
            const auto v=cfg.micro_ir().read(image,line.ip,line.length);
            if (!v || !v.ins->operand_count_visible) return {};
            const auto &dst=v.operands[0];
            if (use.bank==Bank::Stack) {
                if (v.ins->mnemonic!=ZYDIS_MNEMONIC_MOV || dst.size!=64 || dst.mem.disp.value!=use.location ||
                    v.operands[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
                const auto id=gpr_number(v.operands[1].reg.value);
                if (id<0 || id==4) return {};
                if (invoked) {
                    const auto source=entered_register(image,cfg,pos,id,invoked->actual,work.remaining);
                    if (source.bounded || source.value.is_bottom() || source.value.full() ||
                        source.value.alternatives.count) return {};
                }
                return {Use{pos,Bank::Register,id}};
            }
            if (v.gpr(unsigned(use.location)).replaced!=UINT64_MAX) return {};
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(dst.reg.value)!=use.location ||
                (dst.size!=32 && dst.size!=64) || !(dst.actions&ZYDIS_OPERAND_ACTION_WRITE) ||
                (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
            const auto m=v.ins->mnemonic;
            const auto copy=[&](ZydisRegister r)->InputSSA::Copy {
                const auto id=gpr_number(r);
                if (id<0 || id==4) return {};
                return {Use{pos,Bank::Register,id}};
            };
            if (checking) {
                if (v.ins->operand_count_visible<2)
                    return omit==FunctionCFG::absent ? InputSSA::Copy{Use{pos,Bank::Validity,0}} : InputSSA::Copy{};
                const auto &src=v.operands[1];
                const bool move=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSX ||
                    m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVZX;
                if (move && src.type==ZYDIS_OPERAND_TYPE_REGISTER) return copy(src.reg.value);
                if (move && src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RSP) {
                    if (m!=ZYDIS_MNEMONIC_MOV || src.size!=64 || v.ins->address_width!=64 ||
                        (v.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || src.mem.index!=ZYDIS_REGISTER_NONE ||
                        src.mem.disp.value<0 || src.mem.disp.value+8>depth) return {};
                    return {Use{pos,Bank::Stack,src.mem.disp.value}};
                }
                if (move && src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RBP) return {};
                if (invoked) {
                    // A byte count computed from a runtime u32 and a
                    // positive element stride has a finite u64 hull.
                    // Check that operand before multiplying it.
                    if (m==ZYDIS_MNEMONIC_IMUL && dst.size==64 && v.ins->operand_count_visible==3 &&
                        src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0 &&
                        v.operands[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && v.operands[2].imm.value.s>0) {
                        const auto part=entered_register(image,cfg,pos,gpr_number(src.reg.value),
                                                         invoked->actual,work.remaining);
                        if (part.bounded || part.value.hi>UINT32_MAX || !Limit::runtime(part.value)) return {};
                    } else {
                        if (!move && m!=ZYDIS_MNEMONIC_LEA) return {};
                        const auto cap=entered_register(image,cfg,use.before,unsigned(use.location),
                                                        invoked->actual,work.remaining);
                        if (cap.bounded || !Limit::runtime(cap.value)) return {};
                    }
                }
                if ((invoked || omit!=FunctionCFG::absent) && !v.gprs().read) return {};
                return {Use{pos,Bank::Validity,0}};
            }
            const auto advance=[&](ZydisRegister r,std::int64_t step)->InputSSA::Copy {
                if (step<=0 || step>INT32_MAX) return {};
                if (updates.insert(pos).second) {
                    if (order.in_loop[cfg.owner[pos]]) {
                        if (!controlled(pos,dst.reg.value,step)) return {};
                        advanced=true;
                    }
                    steps+=step;
                }
                return copy(r);
            };
            if (const auto stride=integer_stride(*v.ins,v.operands.data()))
                return advance(dst.reg.value,*stride);
            if (v.ins->operand_count_visible!=2) return {};
            const auto &src=v.operands[1];
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (m==ZYDIS_MNEMONIC_MOV) return copy(src.reg.value);
                if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && src.reg.value==dst.reg.value)
                    return {Use{pos,Bank::Validity,0}};
            } else if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                if (m==ZYDIS_MNEMONIC_MOV && src.imm.value.u<=INT32_MAX) {
                    seed=std::max(seed,unsigned(src.imm.value.u));
                    return {Use{pos,Bank::Validity,0}};
                }
            } else if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.index==ZYDIS_REGISTER_NONE &&
                       v.ins->address_width==64 && !(v.ins->attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) {
                if (m==ZYDIS_MNEMONIC_LEA) return advance(src.mem.base,src.mem.disp.value);
                if (m==ZYDIS_MNEMONIC_MOV && src.size==64 && src.mem.base==ZYDIS_REGISTER_RSP &&
                    src.mem.disp.value>=0 && src.mem.disp.value+8<=depth)
                    return {Use{pos,Bank::Stack,src.mem.disp.value}};
            }
            return {};
        }
        unsigned minimum(unsigned pos,unsigned reg) {
            if (InputSSA{}.read({pos,Bank::Register,reg},*this,work.remaining)!=1 || !advanced) return 0;
            // Include all distinct updates, even before the first
            // access. Summing disjoint alternatives only overestimates.
            return seed+steps>=UINT32_MAX ? 0 : unsigned(seed+steps+1);
        }
    };
    std::map<std::pair<unsigned,int>,Limit> limits;
    bool prepare_order(const FunctionCFG &cfg) {
        if (order) return true;
        if (!site.projection.work.spend(2*unsigned(cfg.blocks.size()+cfg.parents.size()))) return false;
        CFGOrder projection;
        if (!projection.prepare(cfg,0) || !projection.first_iteration(cfg,nullptr)) return false;
        order=std::move(projection);
        return true;
    }
    // A runtime countdown has one local seed and a single full-width
    // step of one element. Check the seed before the loop can widen a
    // negative literal or an oversized constant into an unknown range.
    bool countdown(const FunctionCFG &cfg,unsigned pos,unsigned reg,const ZydisDecodedOperand &dst) {
        if (!cfg.may_repeat || !prepare_order(cfg) || !order->in_loop[cfg.owner[pos]]) return false;
        auto &work=site.projection.work;
        ArrayCounter counter{image,cfg,*order,work,ZYDIS_REGISTER_NONE,0,limits,site};
        const auto defs=counter.sources({pos,InputSSA::Bank::Register,reg},work.remaining);
        if (defs.from_entry || defs.unresolved || defs.writers.size()!=2) return false;
        bool seed=false,step=false;
        for (auto i:defs.writers) {
            if (!work.spend()) return false;
            const auto &line=cfg.instructions[i];
            const auto op=cfg.micro_ir().read(image,line.ip,line.length);
            if (!op || op.operands.empty() || op.operands[0].size!=64) return false;
            if (order->in_loop[cfg.owner[i]]) {
                const auto delta=integer_stride(*op.ins,op.operands.data());
                step=delta && *delta*dst.mem.scale==-int(dst.size/8);
            } else if (i<cfg.blocks[cfg.owner[i]].last) {
                const auto init=entered_register(image,cfg,i+1,reg,actual,work.remaining);
                seed=!init.bounded && Limit::runtime(init.value) &&
                    counter.runtime_input({i+1,InputSSA::Bank::Register,reg});
            }
        }
        return seed && step;
    }
    bool array_index(const FunctionCFG &cfg,unsigned pos,unsigned reg,const ZydisDecodedOperand &operand,
                     const Input &input) {
        if (!explicit_origin() || !prepared || !cfg.may_repeat || input.escaped ||
            actual.known || !actual.loads.empty() || !operand.size || (operand.size&7)) return false;
        const auto &mem=operand.mem;
        if (!mem.scale || mem.disp.value<0) return false;
        const auto &state=input.state;
        const auto at=state.regs.get(state.frame,mem.base).slot();
        if (at<entry+abi_at(image,site.ip).entry_stack() ||
            at+mem.disp.value+operand.size/8>ceiling) return false;
        const auto &index=state.regs.values[reg];
        if (index.kind!=StackValue::Unknown && (index.kind!=StackValue::Number || index.low ||
            index.stride_shift>=32 || index.high!=(INT64_C(1)<<32)-(INT64_C(1)<<index.stride_shift))) return false;
        auto &work=site.projection.work;
        if (!prepare_order(cfg)) return false;
        auto &minimum=indices.at(pos).minimum;
        if (!minimum) {
            const auto id=gpr_number(mem.base);
            const bool stable=id>=0 && id!=4 && id!=5 && (untouched&(1u<<id)) &&
                initial.state.regs.values[id].slot()==at;
            minimum=ArrayCounter{image,cfg,*order,work,stable ? mem.base : ZYDIS_REGISTER_NONE,
                                 entry-state.frame.sp,limits,site}.minimum(pos,reg);
        }
        return *minimum && std::int64_t(*minimum-1)*mem.scale<=ceiling-at-mem.disp.value-operand.size/8;
    }
    // The address was materialized before a length check. Reconstruct
    // it at this use only if the guard refines the existing frame range.
    void narrow(StackTransfer::State &state,const FunctionCFG &cfg,unsigned pos,
                const ZydisDecodedOperand &arg) {
        const auto id=unsigned(gpr_number(arg.mem.base));
        if (id>=16 || id==4 || id==5) return;
        auto &address=state.regs.values[id];
        if (address.kind!=StackValue::Offset || address.low==address.high) return;
        auto [it,first]=indices.try_emplace(pos);
        auto &fact=it->second;
        if (first) {
            auto &work=site.projection.work;
            const auto offered=work.remaining/4;
            auto budget=offered;
            const auto proof=entered_address(image,cfg,pos,id,actual,budget);
            work.spend(offered-budget);
            if (!proof) return;
            fact.value={StackValue::Offset,proof->low,proof->high,proof->stride_shift};
            fact.base=proof->base;
        }
        if (fact.base==FunctionCFG::absent) return;
        const auto origin=state.regs.physical(state.frame,fact.base).slot();
        if (origin==Frame::unknown) return;
        const auto refined=fact.value.shifted(origin);
        if (refined.low>=address.low && refined.high<=address.high) address=refined;
    }
    Input::Reload index(Input &input,const FunctionCFG &cfg,unsigned pos,const Instruction &op,IndexUse &use) {
        const bool lea=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ins.operand_count_visible==2 &&
            op.op[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.op[0].size==64;
        if (!op.ins.operand_count_visible) return {};
        const unsigned which=op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
        if (which>=op.ins.operand_count_visible || !stack_address_operand(op,op.op[which])) return {};
        const auto &operand=op.op[which];
        const bool store=(operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
        for (const auto &a:counted) if (std::ranges::binary_search(a.accesses,pos)) {
            use.array=&a;
            use.read=ReadDomain{a.cells,which,true};
            use.dynamic=store;
            return {};
        }
        if (local && !store && std::ranges::binary_search(local->reads,pos))
            use.read=ReadDomain{{entry+local->cells.address,local->cells.bits},which,false};
        const bool reads=explicit_origin() && prepared && !input.escaped && !input.spills.empty();
        if (!lea && !store && (!reads || !(operand.actions&ZYDIS_OPERAND_ACTION_MASK_READ))) return {};
        const auto &mem=operand.mem;
        const auto id=gpr_number(mem.index);
        auto &state=input.state;
        if (store && mem.index==ZYDIS_REGISTER_NONE) narrow(state,cfg,pos,operand);
        if (id<0 || id==4 || (!lea && id==5 && !tentative) || (input.aliases&(1u<<id)) ||
            state.regs.get(state.frame,mem.base).kind!=StackValue::Offset) return {};
        auto [it,first]=indices.try_emplace(pos);
        if (first) {
            auto &work=site.projection.work;
            std::vector<IntegerDemand> demands{{pos,unsigned(id)}},tests;
            // Repeated accesses to the same local array often share a
            // loop counter or limit. Publish the complete set atomically.
            if (!lea && cfg.may_repeat && pos>=prologue &&
                work.remaining>cfg.instructions.size() && !(grouped&(1u<<gpr_number(mem.base)))) {
                grouped|=1u<<gpr_number(mem.base);
                work.spend(unsigned(cfg.instructions.size()));
                for (auto i=prologue;i<cfg.instructions.size();++i) {
                    const auto &line=cfg.instructions[i];
                    if (line.flow!=Flow::Next || indices.contains(i)) continue;
                    const auto view=cfg.micro_ir().read(image,line.ip,line.length);
                    if (!view || !view.ins->operand_count_visible || view.ins->address_width!=64) continue;
                    // Counter limits share the same SSA graph as the
                    // array accesses. Keep explicit constants ineligible
                    // even if widening lost the finite subscript bound.
                    const auto &b=cfg.blocks[cfg.owner[i]];
                    if (b.split() && b.last==i+1 && view.ins->operand_count_visible==2 &&
                        view.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER && view.operands[0].size>=32) {
                        const auto m=view.ins->mnemonic;
                        const auto &a=view.operands[0],&c=view.operands[1];
                        const auto request=[&](const auto &arg) {
                            const auto r=gpr_number(arg.reg.value);
                            if (r>=0 && r!=4 && !limits.contains({i,r}))
                                tests.push_back({i,unsigned(r)});
                        };
                        if (m==ZYDIS_MNEMONIC_CMP && c.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                            request(a);
                            request(c);
                        } else if (c.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                            ((m==ZYDIS_MNEMONIC_ADD && c.imm.value.s<0) ||
                             (m==ZYDIS_MNEMONIC_SUB && c.imm.value.s>0))) request(a);
                    }
                    for (const auto &arg:view.operands.first(view.ins->operand_count_visible)) {
                        if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY || arg.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                            arg.mem.base!=mem.base || (!(arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                                !(reads && (arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ)))) continue;
                        const auto sub=gpr_number(arg.mem.index);
                        if (sub>=0 && sub!=4 && sub!=5) demands.push_back({i,unsigned(sub)});
                        break;
                    }
                }
            }
            const auto count=demands.size();
            demands.insert(demands.end(),tests.begin(),tests.end());
            const auto offered=demands.size()>1 ? work.remaining/2 : work.remaining/4;
            auto budget=offered;
            const auto complete=entered_registers(image,cfg,demands,actual,budget);
            work.spend(offered-budget);
            if (complete)
                for (const auto &d:std::span(demands).subspan(count))
                    limits[{d.position,int(d.reg)}].variable=Limit::runtime(d.value);
            for (const auto &d:std::span(demands).first(count)) {
                auto &result=indices[d.position];
                if (!complete) continue;
                const auto &v=d.value;
                if (!v.empty() && v.hi<=UINT32_MAX)
                    result.value={StackValue::Number,std::int64_t(v.lo),std::int64_t(v.hi),v.stride_shift()};
                const auto full=v.hi<=UINT32_MAX ? UINT64_C(0xffffffff) : UINT64_MAX;
                // An even induction variable cannot equal UINT_MAX. A
                // full-width stride still has no finite array bound.
                result.dynamic=!v.is_bottom() && !v.lo && (v.hi==full ||
                    (v.hi==(full&~v.known) && Limit::runtime(v)));
            }
        }
        const auto &v=it->second.value;
        // A subscript through a pointer recovered from the caller may
        // depend on a runtime length. Keep the unresolved write as a
        // barrier. In the presentation trial alone, consider the path
        // on which it leaves the spill and the saved register intact.
        if (tentative && prepared && store && it->second.dynamic && !input.escaped &&
            (input.reloaded&(1u<<gpr_number(mem.base))) && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
            !(op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) {
            const auto root=state.regs.get(state.frame,mem.base).slot();
            auto &down=it->second.descending;
            if (!down) down=countdown(cfg,pos,id,operand);
            use.indirect=*down && root>=entry+win64_abi.entry_stack() && mem.disp.value>=0 &&
                         root+mem.disp.value+operand.size/8<=ceiling;
        }
        const bool conditional=!lea && it->second.dynamic && array_index(cfg,pos,id,operand,input);
        if (store && conditional && (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || stack_vector_source(op)>=0 ||
                                     fixed_memory_update(op.ins))) use.dynamic=true;
        if (!lea && !store) {
            const auto root=state.regs.get(state.frame,mem.base).slot();
            if (root<entry+abi_at(image,site.ip).entry_stack() || root>=ceiling ||
                !operand.size || (operand.size&7) || mem.disp.value<0 || !mem.scale) return {};
            const auto current=state.regs.address(state.frame,op,operand);
            if (current.slot()!=Frame::unknown) return {};
            auto from=root+mem.disp.value,to=ceiling;
            if (!conditional) {
                if (v.kind!=StackValue::Number) return {};
                const auto narrowed=state.regs.address(state.frame,op,operand,&v);
                if (narrowed.kind!=StackValue::Offset) return {};
                from=narrowed.low;
                to=narrowed.high+operand.size/8;
                if (current.kind==StackValue::Offset &&
                    (current.low<from || current.high+operand.size/8>to)) return {};
            }
            if (from>=root && to<=ceiling && from<to && to-from<=UINT32_MAX/8)
                use.read=ReadDomain{{from,unsigned(to-from)*8},which,conditional};
            return {};
        }
        if (v.kind==StackValue::Unknown) return {};
        if (lea) {
            const auto dest=gpr_number(op.op[0].reg.value);
            if (dest<0 || dest==4 || dest==5) return {};
            const auto value=state.regs.address(state.frame,op,operand,&v);
            if (value.kind==StackValue::Offset) return {dest,value};
        } else if (state.regs.values[id].kind==StackValue::Unknown)
            state.regs.values[id]=v;
        return {};
    }
    struct Transfer {
        CallerWrites &owner;
        const FunctionCFG &cfg;
        bool allow_unknown;
        unsigned selected=FunctionCFG::absent,compared=0;
        bool project(unsigned,unsigned to,Input &) const {
            return selected==FunctionCFG::absent || selected==to;
        }
        bool operator()(unsigned id,Input &input) {
            // A forced self edge has exactly one continuation. Feeding
            // it back through a phi loses the still-exact count and
            // cursor. Charge each visit, checking every physical access
            // before exposing the outgoing state to the normal meet.
            const auto &b=cfg.blocks[id];
            if (!b.split() || b.taken!=id || b.first==b.last) return visit(id,input);
            for (;;) {
                const auto before=input.state.regs.values;
                if (!visit(id,input)) return false;
                if (selected!=id) return true;
                bool changed=false;
                for (auto mask=compared;mask;mask&=mask-1) {
                    const auto r=std::countr_zero(mask);
                    const auto &v=input.state.regs.values[r];
                    if (v.kind==StackValue::Number && v.low==v.high && v!=before[r]) changed=true;
                }
                if (!changed) return true;
            }
        }
        bool visit(unsigned id,Input &input) {
            selected=FunctionCFG::absent;
            compared=0;
            const auto &b=cfg.blocks[id];
            if (!input.valid || !owner.site.projection.work.spend(b.last-b.first+1)) return false;
            for (unsigned i=b.first;i<=b.last;++i) {
                const auto &line=cfg.instructions[i];
                if (line.flow!=Flow::Next) continue;
                Instruction op;
                if (!owner.decoder.read(owner.image,line.ip,op) || opaque(op.ins) || op.ins.length!=line.length)
                    return false;
                if (i+1==b.last && cfg.instructions[b.last].flow==Flow::Conditional &&
                    (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP || op.ins.mnemonic==ZYDIS_MNEMONIC_TEST ||
                     op.ins.mnemonic==ZYDIS_MNEMONIC_AND)) {
                    const auto &jump=cfg.instructions[b.last];
                    const auto branch=cfg.micro_ir().read(owner.image,jump.ip,jump.length);
                    fixed_width::EdgeConstraints facts;
                    for (const auto &arg:std::span(op.op).first(op.ins.operand_count_visible)) {
                        if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                        const auto reg=gpr_number(arg.reg.value);
                        if (reg<0 || (input.aliases&(1u<<reg))) continue;
                        const auto &v=input.state.regs.values[reg];
                        if (v.kind==StackValue::Number && v.low==v.high) {
                            facts.literal(reg,v.low);
                            compared|=1u<<reg;
                        }
                    }
                    if (branch && facts.step(op.ins,op.op))
                        if (const auto taken=facts.forced(*branch.ins)) selected=*taken ? b.taken : b.fall;
                }
                if (owner.untouched && op.ins.operand_count_visible && op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (op.op[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    owner.prepare(input,op.op[0].mem.base,owner.site.ip,owner.entry+AbiDescriptor::word);
                IndexUse use;
                const auto reload=owner.index(input,cfg,i,op,use);
                if (!owner.step(input,line.ip,op,allow_unknown,i,&use)) return false;
                reload.apply(input.state);
            }
            if (id==0) owner.loop_inputs(cfg,input);
            return b.exit!=FunctionCFG::Exit::Stop || input.state.frame.sp==owner.entry;
        }
    };
    bool project(const FunctionCFG &cfg,bool allow_unknown) {
        Transfer transfer{*this,cfg,allow_unknown};
        const auto count=static_cast<unsigned>(cfg.blocks.size());
        if (count==1 && !cfg.may_repeat) return transfer(0,initial);
        return abi_inputs(cfg,0,count,initial,site.projection.work.remaining,transfer);
    }
    // Copies can cross calls in a loop. Propose nonvolatile identities,
    // then close each encountered (call,register) against its own frame.
    // Nested demands append to the same finite worklist. The ordinary
    // CALL barrier applies to the whole solve if any obligation fails.
    bool caller_values(const FunctionCFG &caller,std::span<IntegerDemand> demands) {
        auto &work=site.projection.work;
        using Need=std::pair<unsigned,unsigned>;
        std::vector<Need> pending;
        std::set<Need> seen;
        const IntegerPreservation keep=[&](unsigned pos,unsigned reg,const ZydisDecodedInstruction &ins) {
            const auto &line=caller.instructions[pos];
            if (!(win64_abi.preserved_gpr()&(1u<<reg)) || line.interrupt || line.no_return ||
                line.ip<anchor || line.ip>=last || call_to_next(ins) || abi_at(image,line.ip).id!=AbiId::Win64)
                return false;
            if (seen.emplace(pos,reg).second) pending.emplace_back(pos,reg);
            return true;
        };
        if (!entered_registers(image,caller,demands,{},work.remaining,keep)) return false;
        if (pending.empty() || std::ranges::none_of(demands,[](const auto &d) {
            return d.value.hi<=UINT32_MAX && d.value.domain().count>0;
        }) || !intact_frame(demands.front().position,first,anchor,last,false)) return false;
        bool frame=false,unwound=false;
        if (!abi_work(pending,[&](Need need) {
            const auto [pos,reg]=need;
            const auto &line=caller.instructions[pos];
            const auto begin=caller.blocks[caller.owner[pos]].first;
            if (!work.spend(pos-begin+1)) return false;
            const auto op=caller.micro_ir().read(image,line.ip,line.length);
            if (!op || !image.loader_unchanged(line.ip,line.length)) return false;
            std::vector<std::uint32_t> prefix;
            for (auto i=begin;i<pos;++i) {
                const auto &step=caller.instructions[i];
                if (step.flow==Flow::Call) prefix.clear();
                else prefix.push_back(step.ip);
            }
            CallSite previous{prefix,line.ip,prefix.size()==pos};
            previous.numbers=&caller;
            previous.prior_counts=&keep;
            previous.projection.work=work;
            bool balanced=false;
            const auto root=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+reg);
            const auto proof=preservation(decoder,image,line.ip,*op.ins,root,true,&previous,0,nullptr,&balanced,
                                          &previous.projection.work);
            work=previous.projection.work;
            frame|=previous.assumes_frame;
            unwound|=previous.unwind_frame;
            return balanced && proof!=CallEffect::Unproved;
        })) return false;
        site.assumes_frame|=frame;
        site.unwind_frame|=unwound;
        return true;
    }
    bool substitute(const FunctionCFG &cfg,bool allow_unknown,bool choices,
                    std::span<const IntegerDemand> incoming) {
        auto &work=site.projection.work;
        const auto assign=[&](CallerWrites &trial,unsigned reg,std::uint32_t n) {
            trial.actual.known|=1u<<reg;
            trial.actual.values[reg]=n;
            if (choices) trial.initial.state.regs.values[reg]={StackValue::Number,n,n};
        };
        for (const auto &arg:incoming) if (arg.value.full()) {
            if (arg.value.value<=UINT32_MAX) assign(*this,arg.reg,std::uint32_t(arg.value.value));
            else if (tentative) return false;
        }
        if (choices) for (const auto &arg:incoming) {
            if (arg.value.full() || arg.value.hi>UINT32_MAX) continue;
            const auto set=arg.value.domain();
            if (set.count<=0 || set.items[set.size()-1]>UINT32_MAX) continue;
            // Split one exhaustive scalar domain. Each projection
            // starts with fresh aliases and phis but shares the
            // remaining site budget. Never mix alternatives.
            for (unsigned i=0;i<set.size();++i) {
                if (!work.spend(1+initial.weight()+unsigned(arguments.entries().size()))) return false;
                auto trial=std::make_unique<CallerWrites>(*this);
                assign(*trial,arg.reg,std::uint32_t(set.items[i]));
                if (!trial->project(cfg,allow_unknown)) return false;
                assumed|=trial->assumed;
                bounds|=trial->bounds;
                initial.state.frame.assumes_call_frame|=trial->initial.state.frame.assumes_call_frame;
            }
            return true;
        }
        return project(cfg,allow_unknown);
    }
    bool graph(const FunctionCFG &cfg,bool allow_unknown,bool qualified) {
        if (!start(allow_unknown)) return false;
        if (protected_slot) protected_slot->address+=entry;
        const auto &abi=abi_at(image,site.ip);
        prepared=(qualified || allow_unknown) && known && call_frame(abi);
        auto &work=site.projection.work;
        for (const auto id:abi.gprs) {
            const auto &v=initial.state.regs.values[id];
            if (v.kind!=StackValue::Number || v.low!=v.high || (initial.aliases&(1u<<id))) continue;
            actual.known|=1u<<id;
            actual.values[id]=static_cast<std::uint32_t>(v.low);
        }
        if (!cfg.blocks.empty() && cfg.predecessors(0).empty()) prologue=cfg.blocks[0].last+1;
        const bool choices=site.numbers && prepared && (protected_slot || site.prior_counts) && checked_indexed.empty() &&
            cfg.may_repeat && std::ranges::any_of(abi.gprs,[&](auto id) {
                return initial.state.regs.values[id].kind==StackValue::Offset;
            });
        if ((local && !site.frame_entry) || choices) {
            // A constant argument can dominate the visible suffix. A
            // known invocation must win over a runtime-bounds fallback.
            const auto &caller=*(local ? site.source : site.numbers);
            const auto call=caller.index_at(site.ip);
            if (call==FunctionCFG::absent || caller.instructions[call].flow!=Flow::Call) return false;
            std::vector<IntegerDemand> incoming;
            for (const auto id:abi.gprs)
                if (!((initial.aliases|actual.known)&(1u<<id))) incoming.push_back({call,id});
            bool blocked=false;
            IntegerPreservation barrier;
            if (choices && caller_bounds && !tentative && site.source==&caller &&
                caller.partition_valid && anchor && abi.id==AbiId::Win64) {
                barrier=[&](unsigned,unsigned reg,const ZydisDecodedInstruction &) {
                    blocked|=(win64_abi.preserved_gpr()&(1u<<reg))!=0;
                    return false;
                };
            }
            if (!incoming.empty() && !entered_registers(image,caller,incoming,{},work.remaining,
                                                       site.prior_counts ? *site.prior_counts : barrier)) return false;
            if (!blocked) return substitute(cfg,allow_unknown,choices,incoming) && finish();
            // First ask whether the ordinary CALL barrier already proves
            // the stores safe. A register crossing a call can be unrelated
            // to every address. Only an unresolved alias or a dependence
            // on runtime bounds can prompt a count proof, never a known
            // overlap. Both projections debit the same allowance.
            if (!work.spend(1+initial.weight()+unsigned(arguments.entries().size()))) return false;
            auto ordinary=std::make_unique<CallerWrites>(*this);
            const bool ok=ordinary->substitute(cfg,allow_unknown,choices,incoming);
            if ((ok ? ordinary->bounds : ordinary->unresolved) && caller_values(caller,incoming))
                return substitute(cfg,allow_unknown,choices,incoming) && finish();
            if (!ok) {
                unresolved=ordinary->unresolved;
                return false;
            }
            if (!ordinary->finish()) return false;
            actual=std::move(ordinary->actual);
            return true;
        }
        return project(cfg,allow_unknown) && finish();
    }
    // Used only after the callee has proved its own save and restore.
    // Replay with this caller's actual addresses to catch a store via
    // an input which aliases the save or either return address.
    bool protects(const FunctionCFG &cfg,MemoryUse slot,unsigned save_instruction,
                  std::span<const unsigned> indexed={},const LocalArray *array=nullptr) {
        if (slot.address>=0 || slot.address<INT32_MIN || !slot.bits || slot.end()>0 ||
            save_instruction>=cfg.instructions.size() || cfg.owner[save_instruction]!=0 ||
            !cfg.predecessors(0).empty() || !std::ranges::is_sorted(indexed)) return false;
        protected_slot=slot;
        save=save_instruction;
        checked_indexed=indexed;
        local=array;
        return graph(cfg,true,false);
    }
};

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

static std::optional<DirectBody> result_body(const Image &image,std::uint32_t ip,
                                             const ZydisDecodedInstruction &call) {
    auto body=direct_body(image,ip,call,leaf_byte_limit);
    if (!body) body=direct_body(image,ip,call);
    if (!body || image.go_code(body->start)) return {};
    return body;
}

const DirectBody *CalleeProjection::target(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    if (!identified) {
        identified=true;
        body=result_body(image,ip,call);
    }
    return body && !body->extra_entry ? &*body : nullptr;
}

const FunctionCode *CalleeProjection::read(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    if (requested) return code();
    requested=true;
    if (call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.operand_width!=64 || !call.raw.imm[0].is_relative || !call.raw.imm[0].value.s ||
        opaque(call) || image.go_code(ip)) return nullptr;
    const auto *selected=target(image,ip,call);
    if (!selected) return nullptr;
    auto part=std::make_unique<Frozen>();
    const auto &leaf=part->code;
    const auto end=selected->start+static_cast<unsigned>(selected->size);
    const bool closed=discover_local_body(image,selected->start,end,part->code,4096,LocalBody::Leaf);
    if (!closed && leaf.ops.size()>=4096) cacheable=false;
    // Discovery can follow a separately owned cold region. A local
    // read may borrow only instruction boundaries in the exact
    // loader-checked span. A stopped prefix is never a return proof.
    if (leaf.ops.empty() || leaf.ops.begin()->first!=selected->start || leaf.bound!=end || leaf.overlap ||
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

struct StackBounds;

// Result bytes and the private stack depth are projections of a closed
// CallFootprint. Only a single physical route can supply ordered rows.
// On a branch a vector can still be preserved by every return. Integer
// alternatives have their own per-exit proof against the same frozen CFG.
struct ResultFlow {
    enum class Use { Integer, Vector, Frame };
    CallSite &site;
    Use use;
    unsigned vectors=0;
    std::array<LaneWrites,32> lanes{};
    std::uint64_t changed=0,defined=0;
    bool single=false,validate=false,narrow=false;
    static constexpr unsigned leaf_steps=4096,nested_steps=128;
    bool evidence() const {return use==Use::Integer || (vectors&1);}
    bool frame() const {return use==Use::Frame;}

    bool observe(const MicroOp &op,unsigned destination) {
        if (use==Use::Integer) {
            const auto acc=op.gpr(0);
            if (acc.written && (op.ins->mnemonic==ZYDIS_MNEMONIC_BSF || op.ins->mnemonic==ZYDIS_MNEMONIC_BSR))
                return false;
            changed|=acc.written;
            defined|=acc.replaced;
        } else if (vectors) {
            for (auto pending=vectors&destination;pending;pending&=pending-1) {
                const auto id=std::countr_zero(pending);
                const auto access=op.low_vector(id);
                if (!access.written) continue;
                const auto touched=static_cast<unsigned>(access.written);
                const auto mask=op.ins->avx.mask.reg;
                const auto masked=mask>ZYDIS_REGISTER_K0 && mask<=ZYDIS_REGISTER_K7;
                const auto replaced=single && !masked ? static_cast<unsigned>(access.replaced) : 0;
                lanes[id].append(touched,replaced);
            }
        }
        return true;
    }
    CallEffect accumulator(ZydisRegister reg) const {
        const auto width=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,reg);
        const auto wanted=fixed_width::low(width)<<fixed_width::byte_shift(reg);
        if (!(changed&wanted)) return CallEffect::Preserved;
        return (defined&wanted)==wanted ? CallEffect::DefinedReturn : CallEffect::Unproved;
    }
    bool nested(const Decoder &,const Image &,std::uint32_t,const Instruction &,unsigned,bool,
                StackBounds &,unsigned);
    bool analyze(const Decoder &,const Image &,DirectBody,StackBounds &,unsigned,const FunctionCode *frozen=nullptr);
    bool read(const Decoder &,const Image &,const ZydisDecodedInstruction &);
};

void append_input(NativeAnswer &out,NativeLine row,unsigned limit) {
    if (out.lines.size()<limit) out.lines.push_back(std::move(row));
    else out.limited=true;
}
void record_assumptions(const Image &image,NativeAnswer &out,OriginScan *scan,OriginAssumptions evidence) {
    if (scan) scan->assumptions.merge(evidence);
    evidence.note(out,image);
}
void note_call_effect(const Image &image,NativeAnswer &out,OriginScan *scan,const CallSite &site,CallEffect effect) {
    if (scan && site.needs_caller_path && !site.possible_save) scan->needs_operand_paths=true;
    record_assumptions(image,out,scan,{effect==CallEffect::Convention || site.possible_save,site.assumes_frame,site.unwind_frame,
                                       site.assumes_return,site.assumes_bounds});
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
    for (auto ip:site.tails) {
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
    joined.context.graph=nullptr;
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
        const auto saved=image.sysv_abi() ? 0u : win64_abi.preserved_xmm();
        CallSite site(path.first(pos),path[pos],reaches_entry,scan.callee_entry);
        site.source=scan.caller_cfg;
        site.numbers=scan.context.graph;
        ResultFlow result{site,ResultFlow::Use::Vector,active&~saved};
        site.project=(result.vectors&1) && scan.expand_returns && !scan.first_write_only;
        const bool valid=result.vectors && result.read(decoder,image,op.ins);
        if (result.vectors) note_call_effect(image,out,&scan,site,CallEffect::Unproved);
        for (auto pending=active;pending;pending&=pending-1) {
            const unsigned id=std::countr_zero(pending);
            const auto lanes=live[id];
            LaneWrites parts{15,0};
            CallEffect effect;
            if (saved&(1u<<id)) {
                const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_XMM0+id);
                effect=preservation(decoder,image,path[pos],op.ins,reg,false,&site,lanes,&parts);
                note_call_effect(image,out,&scan,site,effect);
            } else {
                if (valid) parts=result.lanes[id];
                effect=parts.effect(lanes);
            }
            if (effect==CallEffect::Preserved || effect==CallEffect::Convention) continue;
            const unsigned defined=parts.defined&lanes;
            const unsigned unproved=parts.changed&lanes&~defined;
            if (!(defined|unproved)) continue;
            consume(id,defined|unproved);
            if (text.empty()) text=decoder.format(op,image.pe.image_base+path[pos]);
            text+=" ; "+part_name({id,defined|unproved})+" after call";
            if (!scan.xmm_bits && id==0 && defined && !(defined&~3u))
                text+=image.sysv_abi() ? " (SysV FP return register)" : " (Win64 FP return register)";
            if (unproved) unknown("callee result unresolved");
            if (id==0 && defined && site.ret && !scan.first_write_only) {
                OriginScan source(&scan);
                source.xmm_lanes=defined;
                source.context.leaf=site.leaf();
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
        valid=rhs.valid && save==rhs.save && change.has_value();
        return !valid || *change;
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
                const auto region=write_region(write,before,sp,0,ceiling,abi.red_zone);
                if (region==WriteRegion::Outside) return false;
                if (region==WriteRegion::Caller) first_out=std::min(first_out,write.address);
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
                if (!stack_descent(image,it->ip,ins)) return Step::Unknown;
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

    // A prefix at the load and a whole block on a back edge are
    // different demands. Translate RSP from exit to entry, stopping
    // each path at its first complete definition. No GPR crosses an
    // edge here and this proof cannot compete with the ordinary one.
    static std::optional<StackOrigin> nearby(const Image &image,const Decoder &decoder,std::uint32_t entry,
            const StackRegion &region,const OriginScan::StackRead &read,unsigned &remaining) {
        struct Need { unsigned id; std::int64_t slot=Frame::unknown; };
        std::vector<Need> rows;
        std::unordered_map<unsigned,unsigned> seen;
        StackOrigin result;
        std::int64_t at=Frame::unknown;
        const auto parents=[&](const Need &row,unsigned index) -> std::optional<std::span<const unsigned>> {
            const auto id=index ? row.id : region.use;
            const auto block=region.code(id);
            const auto code=index ? block : block.first(region.load);
            if (!charge(remaining,code.size()+1)) return {};
            State state;
            MemoryTrace writes;
            transfer(decoder,image,code,state,writes,{true,read.offset || read.vector_load,Mode::Path});
            auto frame=state.frame;
            result.assumes_call_frame|=frame.assumes_call_frame;
            if (!index && !read.offset)
                StackTransfer::advance(decoder,image,block[region.load].ip,state,true,read.vector_load,&frame.memory);
            if (index && frame.sp==Frame::unknown) return {};
            at=index ? frame.sp+row.slot : frame.address(read);
            if (at==Frame::unknown) return {};
            const auto hit=writes.reaching(unsigned(code.size()),{at,read.bits,frame.epoch});
            if (hit.overlap==AliasClass::MustAlias &&
                record_store(decoder,image,code,hit.position,writes[hit.position],at,read,result))
                return std::span<const unsigned>{};
            if (hit.overlap!=AliasClass::NoAlias || !frame.entry_coordinates || block.front().ip==entry ||
                region.parents(id).empty()) return {};
            return region.parents(id);
        };
        const auto edge=[&](unsigned from,unsigned) {
            if (!charge(remaining,1)) return false;
            auto &slot=rows[from].slot;
            if (slot==Frame::unknown) slot=at;
            return slot==at;
        };
        if (!FunctionCFG::reaching(FunctionCFG::absent,rows,seen,parents,edge) ||
            result.stores.empty() || !result.normalize_stores()) return {};
        return result;
    }

    bool prepare(const Decoder &decoder,const Image &image,std::uint32_t entry,const StackRegion &region,
                 bool vectors,bool earlier,unsigned &remaining) {
        const auto budget=remaining;
        AbiArrivals<State> inputs;
        struct Node {
            unsigned id;
            std::span<const FlowInstruction> code;
            std::vector<unsigned> children;
            MemoryTrace writes;
            AbiArrivals<State>::Slot input;
        };
        std::vector<Node> nodes;
        std::unordered_map<unsigned,unsigned> seen;
        std::size_t prior=0;
        const auto parents=[&](Node &node,unsigned i) -> std::optional<std::span<const unsigned>> {
            const auto id=node.id;
            if (!region.cfg && id>=region.prefixes.size()) return {};
            const auto code=node.code=region.code(id);
            if (code.empty() || (region.unwinds(id) && (!earlier || !i || code.back().flow!=Flow::Call))) return {};
            if (code.front().ip==entry) initial=id;
            const auto sources=region.parents(id);
            if (region.cfg && (region.cfg->external(id) || region.cfg->call_entry(id,entry) ||
                               !charge(remaining,sources.size()+1))) return {};
            if (i) prior+=code.size();
            if (prior>remaining) { remaining=0; return {}; }
            return sources;
        };
        if (!FunctionCFG::reaching(region.use,nodes,seen,parents,
                [&](unsigned from,unsigned to){nodes[from].children.push_back(to); return true;})) return false;
        cycle=!nodes.front().children.empty();
        if (prior+(cycle ? nodes.front().code.size() : region.load+1)>remaining) {
            remaining=0;
            return false;
        }
        if (initial==FunctionCFG::absent) return false;

        // Keep the reverse discovery order and the original replay costs.
        // An acyclic use needs its input but no full-block exit.
        std::vector<unsigned> pending;
        const auto offer=[&](unsigned i,const State &state) {
            auto &slot=nodes[i].input;
            const bool queued=slot.first!=inputs.none && inputs.rows[slot.first].pending;
            const auto effect=inputs.offer(slot,i,state,*this,unsigned(nodes.size()));
            if (effect && *effect && !queued && (i || cycle)) {
                pending.push_back(i);
                std::push_heap(pending.begin(),pending.end());
            }
            return effect.has_value();
        };
        for (unsigned i=0;i<nodes.size();++i)
            if (nodes[i].code.front().ip==entry && !offer(i,{})) return false;
        const auto visit=[&](unsigned i) {
            auto &node=nodes[i];
            auto &arrival=inputs.rows[node.input.first];
            arrival.pending=false;
            node.writes.clear();
            auto state=arrival.value;
            if (!charge(remaining,node.code.size()+node.children.size())) return false;
            if (!i) {
                tail=state;
                through=0;
                coordinates.clear();
                writes.clear();
                extend(decoder,image,node.code,tail,{true,vectors,earlier ? Mode::Unwind : Mode::Graph});
                if (!valid) return false;
                state=tail;
            } else if (!transfer(decoder,image,node.code,state,node.writes,
                                 {true,vectors,earlier ? Mode::Unwind : Mode::Graph},region.unwinds(node.id))) return false;
            for (auto child:node.children) if (!offer(child,state)) return false;
            return true;
        };
        if (!abi_work(pending,visit,std::less<unsigned>{}) || inputs.rows.size()!=nodes.size()) return false;
        if (!cycle) tail=std::move(inputs.rows[nodes.front().input.first].value);
        for (unsigned i=1;i<nodes.size();++i) {
            const auto &node=nodes[i];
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
        const MemoryUse use{frame.address(read),read.bits,frame.epoch};
        if (use.address==Frame::unknown) return {};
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
        std::uint32_t ip,const OriginScan::StackRead &read,unsigned &remaining,OriginCache &cache,
        unsigned *nearby) {
    const auto pos=cfg.index_at(ip);
    if (pos==FunctionCFG::absent) return {};
    const auto block=cfg.owner[pos];
    const StackRegion region{&cfg,{},block,pos-cfg.blocks[block].first};
    auto source=stack_definitions(image,entry,region,read,remaining,cache);
    if (!source && !remaining && nearby && *nearby && !cfg.has_extra_entry(entry))
        return StackPlan::nearby(image,Decoder(&cache,&cfg.micro_ir()),entry,region,read,*nearby);
    return source;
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
    const auto effect=preservation(decoder,image,ip,call,reg,allow_abi);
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
            return call_to_next(*op.ins) || preservation(decoder,image,item.ip,*op.ins,root)==CallEffect::Preserved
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
    std::string expr(reg);
    if ((m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SHL) && operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        const auto count=operands[1].imm.value.u & (width==64 ? 63 : 31);
        expr+=(m==ZYDIS_MNEMONIC_SHR ? " >>= " : " <<= ")+std::to_string(count);
    } else {
        const auto stride=integer_stride(*op.ins,operands.data());
        if (!stride) return {};
        expr+=(*stride<0 ? " -= " : " += ")+std::to_string(std::abs(*stride));
    }
    effect.update=NativeLine{item.ip,std::move(expr)};
    return effect;
}

namespace {
// Require all reachable normal blocks to agree on frame depth. A
// successful effect says what can change on return, never that every
// path terminates or that any particular value was stored.
struct StackBounds {
    static constexpr unsigned levels=3;
    std::array<std::uint32_t,levels+1> active{};
    unsigned budget=256;
    unsigned depth=0,top=8;
    bool all_below=false;
    bool require_readonly=false;
};

// Identity here is the physical incoming register, including a complete
// low 128-bit vector. A saved copy can move through several registers or
// appear in a different spill on each arm. Only an exact reaching write
// can restore the value. A partial or unknown alias kills that operand.
struct SavedInput {
    using Bank=InputSSA::Bank;
    using Use=InputSSA::Use;
    using Step=BraunSSA::Step;
    const Image &image;
    ZydisRegister reg;
    unsigned lanes;
    bool strict,expanded;
    bool vector=xmm_id(reg)>=0;
    unsigned wanted=unsigned(vector ? xmm_id(reg) : gpr_number(reg));
    unsigned bits=vector ? 128u : 64u;
    unsigned written=0;
    LaneWrites parts;
    bool valid_parts=false,balanced=false,import_tail=false,external_store=false;
    CallEffect result=CallEffect::Convention;
    struct Def {
        MemoryDef store;
        std::int64_t load=Frame::unknown,coordinate=Frame::unknown;
        unsigned changed=0,to=UINT32_MAX,from=UINT32_MAX,save=UINT32_MAX;
        std::uint16_t gprs=0;
        enum Access : std::uint8_t { Ordinary, Indexed, Walking, Subscript } access=Ordinary;
        bool pointer=false,restore=false,zero=false,array_read=false,compare=false;
    };
    std::vector<Def> rows;
    const FunctionCFG *graph=nullptr;
    AbiBudget work{CalleeProjection::allowance};

    // An indirect store only admits a *qualified* ABI answer when
    // the primary unwind record and all normal exits agree on a
    // private PUSH or full XMM save. Neither a known overlap nor taking
    // the address of that save can be repaired by this fallback.
    Win64Prologue prologue;
    std::int64_t private_slot=Frame::unknown,bottom=0,saves=0;
    unsigned through=0,save_instruction=UINT32_MAX;
    std::uint32_t end=0;
    bool escaped=false,conditional=false,variable_return=false;
    std::optional<bool> frame_matches;
    void observe_prologue(unsigned index,const Instruction &op,const StackTransfer::State &state,const Def &row) {
        if (index!=through || index>graph->blocks.front().last) return;
        const auto off=graph->instructions[index].ip-graph->instructions.front().ip+op.ins.length;
        through=UINT32_MAX;
        if (off>255) return;
        const auto m=op.ins.mnemonic;
        const auto &dst=op.op[0],&src=op.op[1];
        const bool push=m==ZYDIS_MNEMONIC_PUSH && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==64;
        const bool padding=push && dst.reg.value==ZYDIS_REGISTER_RAX;
        bool valid;
        if (!prologue.frame.bytes && push && !padding && win64_nonvolatile_gpr(dst.reg.value))
            valid=prologue.push(off,dst.reg.value);
        else if (copy_stack_base(op.ins,op.op))
            valid=prologue.anchor(off,0);
        else if (const auto n=padding ? 8u : immediate_frame_bytes(op.ins,op.op);
                 !prologue.frame.bytes && n && n==row.store.bytes)
            valid=prologue.allocate(off,n); // PUSH RAX must match an actual UWOP_ALLOC_SMALL.
        else if (row.store.bytes==16 && row.store.vector_slice && dst.mem.base==ZYDIS_REGISTER_RSP &&
                 dst.mem.index==ZYDIS_REGISTER_NONE && row.store.address>=bottom && row.store.address+16<=saves &&
                 src.reg.value>=ZYDIS_REGISTER_XMM6 && src.reg.value<=ZYDIS_REGISTER_XMM15)
            valid=prologue.spill(off,xmm_id(src.reg.value),unsigned(row.store.address-bottom));
        else if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) valid=true;
        else return;
        saves=-8*std::int64_t(prologue.frame.count);
        bottom=saves-prologue.frame.bytes;
        if (!valid || state.frame.sp!=bottom) {frame_matches=false;return;}
        if ((push && !padding && !vector && dst.reg.value==reg) || (vector && row.store.vector_slice && row.save==wanted)) {
            private_slot=row.store.address;
            save_instruction=index;
        }
        through=index+1;
    }
    // A loop can forget the exact address of a cursor while every
    // incoming path still starts inside the same local allocation.
    // Track those roots in the existing frame meet. An unrelated
    // incoming value, a partial update or a reload kills the tag.
    struct Addresses : FrameInput {
        unsigned local=0,moving=0;
        bool merge(const Addresses &rhs) {
            const auto before=local,old=moving;
            local&=rhs.local;
            moving=(moving|rhs.moving)&local;
            return FrameInput::merge(rhs) || local!=before || moving!=old;
        }
    };
    void observe_frame(unsigned index,const Instruction &op,Addresses &input,Def &row,unsigned writes) {
        if (image.sysv_abi()) return;
        const auto &state=input.state;
        observe_prologue(index,op,state,row);
        const auto m=op.ins.mnemonic;
        const auto in_save=[&](std::int64_t start,unsigned bytes) {
            return private_slot!=Frame::unknown && start<private_slot+bits/8 && start+bytes>private_slot;
        };
        const auto local=[&](std::int64_t base,std::int64_t delta=0,unsigned bytes=1) {
            return base!=Frame::unknown && base+delta>=bottom && base+delta+bytes<=saves &&
                !in_save(base+delta,bytes);
        };
        const auto &v=op.op[0];
        const auto base_is_local=[&](ZydisRegister reg) {
            const auto id=gpr_number(reg);
            return id>=0 && (input.local&(1u<<id));
        };
        if (row.store.bytes && op.ins.operand_count_visible && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            v.mem.type==ZYDIS_MEMOP_TYPE_MEM && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
            op.ins.address_width==64 && gpr_number(v.mem.base)>=0 && v.mem.index!=ZYDIS_REGISTER_RSP &&
            !(op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) && v.size && !(v.size&7) &&
            (m==ZYDIS_MNEMONIC_MOV || fixed_memory_update(op.ins) || xmm_store_copy(op.ins,op.op))) {
            const auto width=v.size/8;
            const auto base=state.regs.get(state.frame,v.mem.base).slot();
            if (row.store.bytes<0) {
                const auto displacement=v.mem.disp.value;
                if ((v.mem.index!=ZYDIS_REGISTER_NONE && local(base,displacement,width)) ||
                    (base==Frame::unknown && base_is_local(v.mem.base) && displacement>=bottom-saves &&
                     displacement+width<=saves-bottom)) {
                    row.access=Def::Indexed;
                    if (input.moving&(1u<<gpr_number(v.mem.base)))
                        row.access=v.mem.index==ZYDIS_REGISTER_NONE ? Def::Walking : Def::Subscript;
                }
                row.pointer=base==Frame::unknown || row.access!=Def::Ordinary;
            } else if (row.store.bytes>width && v.mem.index!=ZYDIS_REGISTER_NONE &&
                       local(base,v.mem.disp.value,width)) {
                // The base of this indexed array is local. Its abstract
                // index range can cover the whole save area. A concrete
                // store or a range confined to the save is not ambiguous.
                const auto low=row.store.address,high=low+row.store.bytes-width;
                row.pointer=local(low,0,width) && high>low;
                if (row.pointer) row.access=Def::Indexed;
            }
        }
        if (private_slot!=Frame::unknown && index!=save_instruction && !row.pointer && row.store.bytes>0 &&
            row.store.overlaps(private_slot,private_slot+bits/8)) escaped=true;
        // A local pointer can become an exposed save after arithmetic,
        // even when the original MOV or LEA did not name that slot.
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value!=ZYDIS_REGISTER_RSP &&
            v.reg.value!=ZYDIS_REGISTER_RBP && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
            const auto out=state.regs.get(state.frame,v.reg.value).slot();
            if (out!=Frame::unknown && (in_save(out,1) || (out>=saves && out<AbiDescriptor::word))) escaped=true;
        }
        for (const auto &arg:std::span(op.op).first(op.ins.operand_count_visible)) {
            const auto stack_base=[&](ZydisRegister r) {
                return parent(r)==ZYDIS_REGISTER_RSP || (prologue.based() && parent(r)==ZYDIS_REGISTER_RBP);
            };
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && stack_base(arg.reg.value) &&
                (arg.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !fixed_sp_change(op,ZYDIS_REGISTER_NONE)) {
                const auto copy=m==ZYDIS_MNEMONIC_MOV && v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    v.size==64 && (local(state.frame.value(parent(arg.reg.value))) ||
                                   (prologue.based() && v.reg.value==ZYDIS_REGISTER_RBP));
                if (!copy) escaped=true;
            }
            if (m==ZYDIS_MNEMONIC_LEA && arg.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                (stack_base(arg.mem.base) || stack_base(arg.mem.index))) {
                const auto base=state.frame.value(parent(arg.mem.base));
                // A fixed incoming argument address lies above the entire
                // private frame. Indexed or truncated addresses do not
                // establish the same separation.
                const bool incoming=base!=Frame::unknown && arg.mem.index==ZYDIS_REGISTER_NONE &&
                    op.ins.address_width==64 && v.size==64 && base+arg.mem.disp.value>=win64_abi.entry_stack();
                if (!incoming && !local(base,arg.mem.disp.value)) escaped=true;
            }
        }
        if (!prologue.based() && state.frame.bp!=Frame::unknown && !local(state.frame.bp)) escaped=true;
        row.gprs=static_cast<std::uint16_t>(writes);
        if ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
             m==ZYDIS_MNEMONIC_MOVSXD) && v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            gpr_number(v.reg.value)>=0 && stack_address_operand(op,op.op[1])) {
            const auto &mem=op.op[1].mem;
            row.array_read=mem.base!=ZYDIS_REGISTER_RSP && mem.base!=ZYDIS_REGISTER_RBP &&
                           gpr_number(mem.base)>=0 && !(op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT);
        }
        const auto id=v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size>=32 ? gpr_number(v.reg.value) : -1;
        unsigned derived=0,moving=0;
        if (id>=0 && id!=4 && writes==(1u<<id) && (v.actions&ZYDIS_OPERAND_ACTION_WRITE) &&
            !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
            const auto &src=op.op[1];
            const auto value=state.regs.get(state.frame,v.reg.value);
            row.zero=value.kind==StackValue::Number && !value.high;
            const auto slot=row.coordinate=value.slot();
            const bool cursor=v.size==64 && base_is_local(v.reg.value) &&
                (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
                 ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                  src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.s>=bottom-saves &&
                  src.imm.value.s<=saves-bottom));
            const bool indexed=m==ZYDIS_MNEMONIC_LEA && v.size==64 && op.ins.address_width==64 &&
                src.mem.index!=ZYDIS_REGISTER_NONE &&
                local(state.frame.value(parent(src.mem.base)),src.mem.disp.value);
            const bool copy=m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                src.size==64 && base_is_local(src.reg.value);
            if (local(slot) || (slot==Frame::unknown && (cursor || indexed || copy))) derived=1u<<id;
            if (cursor || (copy && (input.moving&(1u<<gpr_number(src.reg.value))))) moving=derived;
        }
        input.local=(input.local&~writes)|derived;
        input.moving=(input.moving&~writes)|moving;
    }
    bool checked_saves() {
        if (escaped || !prologue.count || !graph->predecessors(0).empty()) return false;
        if (!frame_matches) {
            const auto entry=graph->instructions.front().ip;
            const auto ops=prologue.proof();
            frame_matches=prologue.based() || ops.back().kind==Image::FrameOp::SaveXmm ?
                image.matches_frame(entry,end,ops) : image.matches_primary_frame(entry,entry+ops.back().end,ops);
        }
        return *frame_matches;
    }
    bool private_save(Use use) {
        return use.location==private_slot && private_slot<0 && private_slot!=Frame::unknown &&
            rows[use.before].restore && checked_saves();
    }

    // A partial leaf cannot supply a restore proof. For callers that
    // allow an ABI fallback, retain the entry check for a write before
    // the first full save, including implicit and aliased writers.
    void prefix(const Decoder &decoder,std::span<const FlowInstruction> ops) {
        if (!strict) return;
        for (const auto &line:ops) {
            Instruction op;
            if (!work.spend() || !decoder.read(image,line.ip,op) || opaque(op.ins) || line.length!=op.ins.length) {
                result=CallEffect::Unproved;
                return;
            }
            for (unsigned i=0;i<op.ins.operand_count;++i)
                if (writes(op.op[i],reg)) {
                    result=CallEffect::Unproved;
                    return;
                }
            const bool push=op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH;
            if (push || (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && frame_slot(op.op[0],op.ins.address_width))) {
                const auto &src=op.op[push ? 0 : 1];
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==reg) return;
            }
            if (line.flow!=Flow::Next || !tracked_leaf_op(op.ins,true)) return;
        }
    }
    unsigned number(const ZydisDecodedOperand &v) const {
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.size!=bits) return UINT32_MAX;
        return unsigned(vector ? xmm_id(v.reg.value) : gpr_number(v.reg.value));
    }
    bool data(const Decoder &decoder,unsigned index,const Instruction &op,Addresses &input) {
        auto &state=input.state;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (vector && restores_vector_state(m)) {
            result=CallEffect::Unproved;
            return false;
        }
        if (!tracked_leaf_op(ins,true)) return false;
        const auto ip=graph->instructions[index].ip;
        const auto old_sp=state.frame.sp;
        auto &row=rows[index];
        row={};
        row.store=StackTransfer::apply(decoder,image,ip,op,state,false,vector,&row.load,false);
        if (state.frame.sp==Frame::unknown) return false;
        if (state.frame.sp>0) {
            result=CallEffect::Unproved;
            return false;
        }
        const MicroOp micro{&ins,std::span(op.op).first(ins.operand_count),{}};
        if (vector) {
            if (m==ZYDIS_MNEMONIC_VZEROALL) row.changed=0xffff;
            else if (m!=ZYDIS_MNEMONIC_VZEROUPPER)
                for (const auto &v:micro.operands)
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                        const auto r=xmm_id(v.reg.value);
                        if (r>=0) row.changed|=1u<<r;
                    }
            if (row.changed&(1u<<wanted)) {
                const auto access=micro.low_vector(wanted);
                if (!(access.written&lanes)) row.changed&=~(1u<<wanted);
                parts.append(static_cast<unsigned>(access.written),static_cast<unsigned>(access.replaced));
            }
        } else row.changed=micro.gprs().written;
        written|=row.changed;
        if (row.store.source>=0 && row.store.bytes==bits/8)
            row.save=number(op.op[row.store.source]);
        observe_frame(index,op,input,row,vector ? micro.gprs().written : row.changed);
        if (strict && expanded && row.store.bytes && (row.store.bytes<0 ||
            write_region(row.store,old_sp,state.frame.sp,0,0,0)!=WriteRegion::Private)) external_store=true;
        if (row.store.bytes>0 && row.store.overlaps(0,AbiDescriptor::word)) {
            result=CallEffect::Unproved;
            if (!row.pointer) return false;
            variable_return=true;
        }
        if (!vector && m==ZYDIS_MNEMONIC_POP) {
            row.to=number(op.op[0]);
            row.load=old_sp;
            row.restore=row.to==wanted;
        } else if (ins.operand_count_visible==2 &&
                   (vector ? xmm_full_copy(ins) : m==ZYDIS_MNEMONIC_MOV) &&
                   (op.op[0].actions&ZYDIS_OPERAND_ACTION_WRITE) &&
                   !(op.op[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
            row.to=number(op.op[0]);
            row.from=number(op.op[1]);
            row.restore=vector && row.to==wanted && op.op[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                op.op[1].size==bits;
        } else if (m==ZYDIS_MNEMONIC_CMP && row.load>=AbiDescriptor::word && ins.operand_count_visible==2) {
            const auto &arg=op.op[op.op[0].type!=ZYDIS_OPERAND_TYPE_MEMORY];
            row.compare=arg.size==32 && stack_address_operand(op,arg) &&
                arg.mem.base==ZYDIS_REGISTER_RSP && arg.mem.index==ZYDIS_REGISTER_NONE;
        } else row.load=Frame::unknown;
        return true;
    }
    Use canonical(Use use) const {return use;}
    InputSSA::Label origin(Use use) const {
        return use.bank==Bank::Register ? static_cast<unsigned>(use.location)+1 : InputSSA::unknown;
    }
    BraunSSA::Sources sources(Use use,unsigned &remaining) {
        const auto entry=graph->instructions.front().ip;
        if (use.bank==Bank::Stack) {
            const MemoryUse slot{use.location,bits};
            auto defs=MemorySSA(*graph,entry,use.before,remaining,slot,[&](unsigned pos) {
                const auto &row=rows[pos];
                if (row.pointer && row.store.bytes>0 && row.store.overlaps(slot.address,slot.end()))
                    return MemoryDef::barrier();
                return row.store;
            }).sources();
            if (!defs.unresolved || !remaining || !private_save(use)) return defs;
            conditional=true;
            result=CallEffect::Unproved;
            return MemorySSA(*graph,entry,use.before,remaining,slot,[&](unsigned pos) {
                return rows[pos].pointer ? MemoryDef{} : rows[pos].store;
            }).sources();
        }
        return BraunSSA(*graph,entry,use.before,remaining,[&](unsigned pos) {
            return rows[pos].changed&(1u<<unsigned(use.location)) ? Step::Write : Step::Pass;
        }).sources();
    }
    InputSSA::Copy operands(Use use,unsigned pos) const {
        const auto &row=rows[pos];
        if (use.bank==Bank::Stack) {
            if (row.store.address==use.location && row.save!=UINT32_MAX)
                return {Use{pos,Bank::Register,row.save}};
        } else if (row.to==use.location) {
            if (row.from!=UINT32_MAX) return {Use{pos,Bank::Register,row.from}};
            if (row.load!=Frame::unknown) return {Use{pos,Bank::Stack,row.load}};
        }
        return {};
    }
    // Losing an exact address across a latch does not prove that a
    // walking pointer stops before the save. Check both the preheader
    // and the unique update. Only explicit origins can expose an
    // input-dependent bound as an additional assumption.
    bool check_walk(const Decoder &decoder,const FlowListing *listing,unsigned pos,
                    const IntegerInputs *inputs,bool &assumes_bounds) {
        const auto entry=graph->instructions.front().ip;
        const auto read=[&](unsigned i,Instruction &op) {
            const auto &line=graph->instructions[i];
            return work.spend() && decoder.read(image,line.ip,op) && op.ins.length==line.length;
        };
        const auto changes=[&](unsigned reg) {
            return [&,reg](unsigned i){return rows[i].gprs&(1u<<reg) ? Step::Write : Step::Pass;};
        };
        Instruction store;
        if (!read(pos,store) || store.op[0].mem.index!=ZYDIS_REGISTER_NONE) return false;
        const auto &base=store.op[0].mem;
        const auto id=gpr_number(base.base);
        if (id<0 || id>=16) return false;
        const BraunSSA address(*graph,entry,pos,work.remaining,changes(id));
        if (address.bounded() || !address.size()) return false;
        const auto &source=address[address.root()];
        const auto preincrement=source.kind==BraunSSA::Kind::Write;
        if (!preincrement && source.kind!=BraunSSA::Kind::Phi) return false;
        const auto header=source.block,first_op=graph->blocks[header].first;
        if (!first_op || graph->predecessors(header).size()!=2) return false;
        const auto initial_block=graph->owner[first_op-1];
        const auto pred=graph->predecessors(header);
        if (pred[0]!=initial_block && pred[1]!=initial_block) return false;
        const auto &b=graph->blocks[pred[0]==initial_block ? pred[1] : pred[0]];
        Instruction branch,cmp;
        if (b.taken!=header || !b.split() || b.last<=b.first+1 || !read(b.last,branch) ||
            !read(b.last-1,cmp) || cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP) return false;
        const auto exact=[&](unsigned reg,unsigned before,BraunSSA::Point where,bool zero=false) {
            const BraunSSA value(*graph,entry,before,work.remaining,changes(reg),where);
            if (value.bounded() || !value.size() || value[value.root()].kind!=BraunSSA::Kind::Write)
                return Frame::unknown;
            const auto &source=rows[value[value.root()].position];
            if (zero) return source.zero ? INT64_C(0) : Frame::unknown;
            return source.coordinate;
        };
        const auto step=[&](ZydisRegister reg,unsigned &at,std::int64_t &start,bool count=false)->std::int64_t {
            const auto id=gpr_number(reg);
            if (id<0 || id>=16) return 0;
            // An outer loop can revisit the preheader. Its last
            // assignment must still reset this cursor each time.
            const BraunSSA next(*graph,entry,b.last-1,work.remaining,changes(id));
            if (next.bounded() || !next.size()) return 0;
            const auto &write=next[next.root()];
            if (write.kind!=BraunSSA::Kind::Write || write.position<b.first || write.position>=b.last-1)
                return 0;
            at=write.position;
            const BraunSSA prior(*graph,entry,at,work.remaining,changes(id));
            if (prior.bounded() || !prior.size() || prior[prior.root()].kind!=BraunSSA::Kind::Phi ||
                prior[prior.root()].block!=header) return 0;
            Instruction op;
            if (!read(at,op) || op.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.op[0].reg.value!=reg)
                return 0;
            start=exact(id,first_op,BraunSSA::Point::Fallthrough,count);
            if (start==Frame::unknown) return 0;
            const auto m=op.ins.mnemonic;
            return integer_stride(op.ins,op.op).value_or(0);
        };
        unsigned at=0;
        auto start=Frame::unknown;
        const auto stride=step(base.base,at,start);
        if (!stride || start<bottom || start>=saves || (preincrement && at!=source.position)) return false;
        std::int64_t cells=1;
        const auto &a=cmp.op[0],&c=cmp.op[1];
        if (branch.ins.mnemonic==ZYDIS_MNEMONIC_JNZ && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            c.type==ZYDIS_OPERAND_TYPE_REGISTER && a.size==64 && c.size==64 &&
            (a.reg.value==base.base || c.reg.value==base.base)) {
            const auto other=gpr_number(a.reg.value==base.base ? c.reg.value : a.reg.value);
            if (other<0 || other>=16) return false;
            const auto end=exact(other,b.last-1,BraunSSA::Point::Before);
            if (end<bottom || end>saves || (end-start)%stride) return false;
            cells=(end-start)/stride;
            if (cells<=0) return false;
        } else if (branch.ins.mnemonic==ZYDIS_MNEMONIC_JNZ && a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   (a.size==32 || a.size==64) && c.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            unsigned update=0;
            auto initial=Frame::unknown;
            const auto count=step(a.reg.value,update,initial,true);
            const auto limit=std::int64_t(static_cast<std::int32_t>(c.imm.value.u));
            if (initial || count<=0 || limit<=0 || limit%count) return false;
            cells=limit/count;
        } else if (listing && branch.ins.mnemonic==ZYDIS_MNEMONIC_JL && a.size==32 &&
                   a.type==ZYDIS_OPERAND_TYPE_REGISTER && c.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            unsigned update=0;
            auto initial=Frame::unknown;
            if (step(a.reg.value,update,initial,true)!=1 || initial) return false;
            const auto limit=known_register(image,*listing,*graph,entry,graph->instructions[b.last-1].ip,
                                            c.reg.value,work.remaining);
            if (limit.bounded) return false;
            const auto values=limit.value.slice(32).domain();
            if (values.count<=0) return false;
            for (int i=0;i<values.count;++i)
                cells=std::max(cells,std::int64_t(static_cast<std::int32_t>(values.items[i])));
        } else {
            // A data-dependent scan can stop at a sentinel in the
            // next array cell. It proves no maximum trip count. Keep
            // only caller-scoped evidence, with an explicit external
            // bound assumption and an in-frame first lookahead.
            if (!inputs || preincrement || b.first!=first_op || std::abs(stride)!=store.op[0].size/8 ||
                a.type!=ZYDIS_OPERAND_TYPE_REGISTER || c.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                a.size!=store.op[0].size || (a.size!=32 && a.size!=64) ||
                a.reg.value==c.reg.value || parent(a.reg.value)==base.base || parent(c.reg.value)==base.base)
                return false;
            switch (branch.ins.mnemonic) {
            case ZYDIS_MNEMONIC_JZ: case ZYDIS_MNEMONIC_JNZ:
            case ZYDIS_MNEMONIC_JB: case ZYDIS_MNEMONIC_JNB: case ZYDIS_MNEMONIC_JBE: case ZYDIS_MNEMONIC_JNBE:
            case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JNL: case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JNLE:
                break;
            default: return false;
            }
            const auto left=gpr_number(a.reg.value),right=gpr_number(c.reg.value);
            if (left<0 || right<0 || right==4 || !work.spend(b.last-b.first)) return false;
            for (auto i=b.first;i<b.last;++i)
                if ((rows[i].gprs&(1u<<right)) || (i!=pos && rows[i].store.bytes)) return false;
            const BraunSSA value(*graph,entry,b.last-1,work.remaining,changes(left));
            if (value.bounded() || !value.size() || value[value.root()].kind!=BraunSSA::Kind::Write) return false;
            const auto load=value[value.root()].position;
            Instruction next;
            if (load<=pos || load>=at || !read(load,next) || next.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                next.op[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || next.op[0].reg.value!=a.reg.value ||
                !stack_address_operand(next,next.op[1])) return false;
            const auto &mem=next.op[1].mem;
            if (mem.base!=base.base || mem.index!=ZYDIS_REGISTER_NONE ||
                mem.disp.value!=base.disp.value+stride || !work.remaining) return false;
            const auto threshold=entered_register(image,*graph,b.last-1,right,*inputs,work.remaining);
            const auto domain=threshold.value.slice(c.size);
            if (threshold.bounded || domain.is_bottom() || domain.full() || !work.remaining) return false;
            cells=2; // Only the first store and its adjacent load are verified here.
            assumes_bounds=true;
        }
        const auto first=start+base.disp.value+(preincrement ? stride : 0);
        const auto last=first+(cells-1)*stride;
        const auto low=std::min(first,last),high=std::max(first,last)+store.op[0].size/8;
        return low>=bottom && high<=saves && (low>=private_slot+bits/8 || high<=private_slot);
    }
    // Project the array root through whole registers and exact local
    // spills. Register induction and the element subscript are separate
    // demands. A restore can use this projection only at the originating
    // call, once every intervening indirect destination has been checked.
    struct ArrayRoots {
        SavedInput &saved;
        const FunctionCFG &cfg=*saved.graph;
        CallerWrites::LocalArray area;
        explicit ArrayRoots(SavedInput &s) : saved(s) {}
        std::int64_t spill_end=saved.bottom;
        struct Index {unsigned scale,width;bool store;};
        struct Update {unsigned stride,reg;bool store;};
        std::vector<IntegerDemand> demands;
        std::vector<Index> offsets;
        std::map<unsigned,Update> updates;
        std::vector<std::pair<unsigned,Update>> pending;
        bool index=false,writing=false;
        unsigned scale=0,width=0,element=0;
        unsigned header=FunctionCFG::absent,induction=FunctionCFG::absent;
        MicroOp read(unsigned pos) {
            const auto &line=cfg.instructions[pos];
            return saved.work.spend() ? cfg.micro_ir().read(saved.image,line.ip,line.length) : MicroOp{};
        }
        Use canonical(Use use) const {return use;}
        InputSSA::Label origin(Use use) const {
            if (use.bank==Bank::Validity) return static_cast<unsigned>(use.location);
            return use.bank==Bank::Register && use.location==induction ? 1u : InputSSA::unknown;
        }
        auto changes(unsigned reg) const {
            return [&,reg](unsigned i){return saved.rows[i].gprs&(1u<<reg) ? Step::Write : Step::Pass;};
        }
        BraunSSA::Sources sources(Use use,unsigned &remaining) {
            if (use.bank==Bank::Validity) return {.from_entry=true};
            const auto start=cfg.instructions.front().ip;
            const BraunSSA::View view{cfg.owner[use.before],use.before,
                header==FunctionCFG::absent ? cfg.block_at(start) : header,
                [&](unsigned id){const auto &b=cfg.blocks[id];return std::pair{b.first,b.last+1};},
                [&](unsigned id){return id==header ? std::span<const unsigned>{} : cfg.predecessors(id);},
                [&](unsigned id){return cfg.external(id) || cfg.call_entry(id,start);}};
            if (use.bank==Bank::Stack) {
                spill_end=std::max(spill_end,use.location+8);
                return MemorySSA(view,remaining,{use.location,64},[&](unsigned i) {
                    const auto &row=saved.rows[i];
                    return row.pointer ? MemoryDef{} : row.store;
                }).sources();
            }
            return BraunSSA(view,remaining,changes(unsigned(use.location))).sources();
        }
        InputSSA::Copy demand(unsigned pos,unsigned reg,unsigned multiplier) {
            demands.push_back({pos,reg});
            offsets.push_back({multiplier,width,writing});
            return {Use{pos,Bank::Validity,1}};
        }
        InputSSA::Copy operands(Use use,unsigned pos) {
            const auto &row=saved.rows[pos];
            const auto op=read(pos);
            if (!op || op.ins->operand_count_visible<2) return {};
            const auto m=op.ins->mnemonic;
            const auto &v=op.operands[0],&src=op.operands[1];
            const auto take=[&](const ZydisDecodedOperand &arg)->InputSSA::Copy {
                if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.size!=64 || gpr_number(arg.reg.value)<0)
                    return {};
                return {Use{pos,Bank::Register,gpr_number(arg.reg.value)}};
            };
            if (use.bank==Bank::Stack) {
                if (m!=ZYDIS_MNEMONIC_MOV || row.store.source!=1 || row.store.address!=use.location ||
                    row.store.bytes!=8) return {};
                return take(src);
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(v.reg.value)!=use.location ||
                !(v.actions&ZYDIS_OPERAND_ACTION_WRITE) || (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
            const auto id=unsigned(use.location);
            if (index && v.size==32) return demand(use.before,id,scale);
            if (v.size!=64) return {};
            if (header!=FunctionCFG::absent && m!=ZYDIS_MNEMONIC_MOV) return {};
            if (header==FunctionCFG::absent && !index && row.coordinate!=Frame::unknown) {
                if (row.coordinate<saved.bottom || row.coordinate>=saved.saves) return {};
                return {Use{pos,Bank::Validity,1+row.coordinate-saved.bottom}};
            }
            if (m==ZYDIS_MNEMONIC_MOV) {
                if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size==64 &&
                    row.load>=saved.bottom && row.load+8<=saved.saves)
                    return {Use{pos,Bank::Stack,row.load}};
                return take(src);
            }
            if (!index && m==ZYDIS_MNEMONIC_ADD && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                src.imm.value.s>0 && src.imm.value.s<saved.saves-saved.bottom) {
                pending.emplace_back(pos,Update{unsigned(src.imm.value.u),id,writing});
                return take(v);
            }
            if (index && m==ZYDIS_MNEMONIC_IMUL && op.ins->operand_count_visible==3 &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0 &&
                op.operands[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.operands[2].imm.value.s>0 &&
                op.operands[2].imm.value.u<=UINT32_MAX/scale)
                return demand(pos,unsigned(gpr_number(src.reg.value)),unsigned(op.operands[2].imm.value.u)*scale);
            return {};
        }
        bool access(unsigned pos,unsigned operand,unsigned &root) {
            const auto op=read(pos);
            if (!op) return false;
            const auto &v=op.operands[operand];
            const auto base=gpr_number(v.mem.base),subscript=gpr_number(v.mem.index);
            if (base<0 || base==4 || (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) ||
                (element && element!=v.size/8) || v.mem.disp.value<0 || v.mem.disp.value>INT32_MAX) return false;
            if (!element) element=v.size/8;
            index=false;
            writing=operand==0;
            const auto source=InputSSA{}.read({pos,Bank::Register,base},*this,saved.work.remaining);
            if (!source || source==InputSSA::mixed || (root && source!=root)) return false;
            root=source;
            index=true;
            scale=v.mem.scale;
            width=unsigned(v.mem.disp.value)+v.size/8;
            if (v.mem.index==ZYDIS_REGISTER_NONE) return !writing && width==v.size/8;
            if (subscript<0 || subscript==4 || !scale) return false;
            if (writing) {
                demand(pos,unsigned(subscript),scale);
                return true;
            }
            return InputSSA{}.read({pos,Bank::Register,subscript},*this,saved.work.remaining)==1;
        }
        // Only commit the contributions of a complete demand. A
        // speculative read cannot poison the spill range, nor turn a
        // store cursor into a read-only cursor when the two share an ADD.
        bool include(unsigned pos,unsigned operand,unsigned &root) {
            const auto prior=demands.size();
            const auto previous=spill_end;
            pending.clear();
            if (!access(pos,operand,root)) {
                demands.resize(prior);
                offsets.resize(prior);
                spill_end=previous;
                return false;
            }
            for (const auto &[at,update]:pending) {
                auto [it,fresh]=updates.try_emplace(at,update);
                if (!fresh) it->second.store|=update.store;
            }
            return true;
        }
        bool build(std::span<const unsigned> indexed) {
            unsigned root=0;
            if (saved.saves<=saved.bottom || saved.saves-saved.bottom>UINT32_MAX/8) return false;
            for (auto pos:indexed)
                if (saved.rows[pos].access!=Def::Subscript || !include(pos,0,root)) return false;
            if (!root || !saved.work.spend(unsigned(saved.rows.size()))) return false;
            for (unsigned i=0;i<saved.rows.size();++i) {
                const auto &row=saved.rows[i];
                if (row.pointer) area.indirect.push_back(i);
                if (row.array_read && include(i,1,root)) area.reads.push_back(i);
            }
            const auto upper=std::min(saved.saves,saved.bottom+saved.prologue.frame.first_save);
            const auto lower=saved.bottom+root-1;
            if (area.reads.empty() || lower>=upper || spill_end>lower) return false;
            area.cells={lower,unsigned(upper-lower)*8};
            area.floor=saved.bottom;
            return true;
        }
        bool controlled(unsigned pos,Update cursor,CallerWrites::ArrayCounter &counter) {
            const auto &b=cfg.blocks[cfg.owner[pos]];
            if (!b.split() || b.last<pos+2 || b.taken==FunctionCFG::absent) return false;
            const auto jump=read(b.last),test=read(b.last-1);
            if (!jump || jump.ins->mnemonic!=ZYDIS_MNEMONIC_JNZ || !test ||
                test.ins->mnemonic!=ZYDIS_MNEMONIC_CMP || test.ins->operand_count_visible!=2) return false;
            const auto start=cfg.instructions.front().ip;
            // The store cursor and its count advance exactly once per
            // lap. A read cursor may also cross an exact spill/reload.
            const auto prior=[&](unsigned at,unsigned reg) {
                ArrayRoots lap{saved};
                lap.header=b.taken;
                lap.induction=reg;
                return InputSSA{}.read({at,Bank::Register,reg},lap,saved.work.remaining)==1 &&
                       lap.spill_end<=area.cells.address;
            };
            if (!prior(pos,cursor.reg)) return false;
            for (const auto &arg:test.operands.first(2)) {
                if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || (arg.size!=32 && arg.size!=64)) continue;
                const auto id=unsigned(gpr_number(arg.reg.value));
                if (id>=16 || id==4 || id==cursor.reg) continue;
                const BraunSSA ssa(cfg,start,b.last-1,saved.work.remaining,changes(id));
                if (ssa.bounded() || !ssa.size()) return false;
                const auto &write=ssa[ssa.root()];
                if (write.kind!=BraunSSA::Kind::Write || write.position<b.first ||
                    write.position>=b.last-1 || !prior(write.position,id)) continue;
                const auto op=read(write.position);
                if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_ADD ||
                    op.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.operands[0].reg.value!=arg.reg.value ||
                    op.operands[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) continue;
                const auto step=op.operands[1].imm.value.s;
                if (step<=0 || step>INT32_MAX) continue;
                if (cursor.store ? (step!=cursor.stride && step*element!=cursor.stride) : step%cursor.stride!=0)
                    continue;
                return counter.controlled(write.position,arg.reg.value,step);
            }
            return false;
        }
        bool check(CallerWrites &writes) {
            if (!writes.prepare_order(cfg) ||
                !entered_registers(saved.image,cfg,demands,writes.actual,saved.work.remaining)) return false;
            CallerWrites::ArrayCounter counter{saved.image,cfg,*writes.order,writes.site.projection.work,
                ZYDIS_REGISTER_NONE,area.cells.address-area.floor,writes.limits,writes.site};
            counter.invoked=&writes;
            std::uint64_t increment=0,extent=0;
            unsigned stride=UINT32_MAX;
            for (const auto &[pos,u]:updates) {
                if (!controlled(pos,u,counter)) return false;
                if (u.store) stride=std::min(stride,u.stride);
                increment+=u.stride;
            }
            if (stride==UINT32_MAX || !saved.work.remaining) return false;
            for (unsigned i=0;i<demands.size();++i) {
                const auto &value=demands[i].value;
                const auto &offset=offsets[i];
                if (value.is_bottom() || value.hi>UINT32_MAX) return false;
                const auto limit=!offset.store && CallerWrites::Limit::runtime(value) ? value.lo : value.hi;
                const auto required=limit*offset.scale+offset.width;
                if (offset.store && required>stride) return false;
                extent=std::max(extent,required);
            }
            const auto bytes=area.cells.bits/8;
            return increment<=bytes && extent<=bytes-increment;
        }
    };
    void finish(const Decoder &decoder,CallSite *caller,const FlowListing *listing) {
        if (variable_return) {
            if (private_slot==Frame::unknown || !(written&(1u<<wanted)) || !checked_saves()) return;
            conditional=true;
        }
        balanced=true;
        valid_parts=vector;
        // A failed spill identity cannot turn a possibly untouched
        // caller lane into a freshly defined result.
        if (graph->blocks.size()!=1 || private_slot!=Frame::unknown) parts.defined=0;
        if (written&(1u<<wanted)) {
            InputSSA identities;
            for (const auto &b:graph->blocks) {
                if (b.exit!=FunctionCFG::Exit::Stop && (!import_tail || b.taken!=FunctionCFG::absent ||
                    (b.exit!=FunctionCFG::Exit::Tail && b.exit!=FunctionCFG::Exit::Unresolved))) continue;
                if (identities.read({b.last,Bank::Register,wanted},*this,work.remaining)!=wanted+1) {
                    if (work.remaining)
                        result=vector ? parts.effect(lanes) : CallEffect::Unproved;
                    return;
                }
            }
        }
        // A register can survive untouched while a supplied pointer
        // destroys the return slot. A numerical premise needs both.
        if (caller && caller->prior_counts && external_store && !conditional &&
            !CallerWrites{decoder,image,*caller}.graph(*graph,true,false)) {
            balanced=false;
            return;
        }
        if (conditional) {
            // The sorted list is built from settled SSA inputs. A loop
            // can have visited a row more than once before convergence.
            result=CallEffect::Unproved;
            if (!work.spend(static_cast<unsigned>(rows.size()))) return;
            std::vector<unsigned> indexed;
            std::vector<CallerWrites::StackLimit> compared;
            bool matrix=false;
            unsigned unchanged=0xffff;
            for (unsigned i=0;i<rows.size();++i) {
                unchanged&=~rows[i].gprs;
                if (rows[i].compare) compared.emplace_back(i,rows[i].load);
                if (rows[i].access==Def::Ordinary) continue;
                indexed.push_back(i);
                matrix|=rows[i].access==Def::Subscript;
            }
            if (matrix && (strict || !caller || !caller->source || vector)) {
                valid_parts=balanced=false;
                return;
            }
            std::optional<IntegerInputs> inputs;
            if (caller) {
                CallerWrites writes{decoder,image,*caller};
                if (!strict && caller->source) {
                    writes.caller_bounds=true;
                    writes.untouched=unchanged;
                    writes.compared=compared;
                }
                std::optional<ArrayRoots> local;
                if ((matrix && !local.emplace(*this).build(indexed)) ||
                    !writes.protects(*graph,{private_slot,bits},save_instruction,indexed,local ? &local->area : nullptr) ||
                    (local && !local->check(writes))) {
                    valid_parts=balanced=false;
                    // The restore identities on every normal return and
                    // the original unwind save are prerequisites even to
                    // showing a possibility. A second caller projection
                    // uses the same allowance and rechecks every store.
                    if (!strict && !vector && writes.caller_bounds && writes.unresolved && caller->show_candidates &&
                        !caller->invalid_store && !variable_return && indexed.empty() && checked_saves() &&
                        abi_at(image,caller->ip).id==AbiId::Win64 &&
                        abi_at(image,graph->instructions.front().ip).id==AbiId::Win64) {
                        CallerWrites trial{decoder,image,*caller};
                        trial.caller_bounds=trial.tentative=true;
                        trial.untouched=unchanged;
                        trial.compared=compared;
                        caller->possible_save=trial.protects(*graph,{private_slot,bits},save_instruction);
                    }
                    return;
                }
                if (!strict && caller->source) inputs=writes.actual;
            }
            bool assumes_bounds=matrix;
            for (auto i:indexed)
                if (rows[i].access==Def::Walking &&
                    !check_walk(decoder,listing,i,inputs ? &*inputs : nullptr,assumes_bounds))
                    return;
            if (caller) caller->assumes_bounds|=assumes_bounds;
        }
        result=conditional || import_tail ? CallEffect::Convention : CallEffect::Preserved;
    }
};

enum class EffectUse { Inputs, Origin, Selector, Exit, Stack, Private, Saved, Preserve, Return };
struct EffectQuery {
    EffectUse use;
    StackBounds *bounds=nullptr;
    unsigned level=0;
    unsigned *cost=nullptr,*unused_vectors=nullptr;
    const FunctionCode *frozen=nullptr;
    SavedInput *saved=nullptr;
    CallSite *caller=nullptr;
    ResultFlow *result=nullptr;
    unsigned credit() const {
        if (bounds) return bounds->budget;
        return use==EffectUse::Origin || (saved && saved->expanded) ? 4096u : DirectLeafCache::max_work-1;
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
        if (auto *result=query.result) {
            if (!result->single || (!result->evidence() && !result->frame())) return false;
            if (!result->nested(decoder,image,ip,op,unsigned(depth),tail,*bounds,query.level)) return false;
            returns|=tail;
            return true;
        }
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
            if (tail_exit || query.use==EffectUse::Preserve || depth-*delta<0 || depth-*delta>INT_MAX ||
                (!query.result && depth-*delta>4096)) return false;
            if (query.result && query.result->use==ResultFlow::Use::Integer &&
                op.ins.mnemonic==ZYDIS_MNEMONIC_POP && op.op[0].reg.value==ZYDIS_REGISTER_RAX) return false;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_POP)
                changed|=1u<<(op.op[0].reg.value-ZYDIS_REGISTER_RAX);
            depth=static_cast<int>(depth-*delta);
            return true;
        }
        const auto m=op.ins.mnemonic;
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
            cat!=ZYDIS_CATEGORY_PREFETCH && cat!=ZYDIS_CATEGORY_PREFETCHWT1 && !repeat_destination(op)))
            return false;
        const MicroOp micro{&op.ins,std::span(op.op).first(op.ins.operand_count),{}};
        const auto gprs=micro.gprs();
        if (gprs.written&(1u<<4)) return false;
        changed|=gprs.written;
        unsigned vectors=m==ZYDIS_MNEMONIC_VZEROALL ? 0xffffu : 0u;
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
                    if (id>=0) vectors|=1u<<id;
                }
            } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (tail_exit && write) return false;
                if (write && local_frame_write(op,v,-depth)) continue;
                if (query.result && query.result->single && write) {
                    if (fixed_data_write(image,ip,op,v)) continue;
                    if (query.result->frame()) return false;
                    query.result->validate=true;
                    continue;
                }
                if (bounds && !query.result && write) {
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
                    op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) return false;
                if (v.mem.base==ZYDIS_REGISTER_RBP) {
                    // A caller may have passed its exact frame pointer.
                    // Without those coordinates this remains a barrier.
                    if (!query.caller) return false;
                    stack_address=true;
                }
                stores=true;
            }
        }
        changed|=vectors<<16;
        return !query.result || query.result->observe(micro,vectors);
    }
    template<class State>
    bool transfer(const FunctionCFG &cfg,unsigned id,State &state) {
        const auto &b=cfg.blocks[id];
        constexpr bool saves=std::is_same_v<State,SavedInput::Addresses>;
        int depth=0;
        if constexpr (saves) {
            if (!state.valid) {
                query.saved->result=CallEffect::Unproved;
                return false;
            }
            if (!query.saved->work.spend(b.last-b.first+1)) return false;
            depth=static_cast<int>(-state.state.frame.sp);
        } else {
            depth=state.value;
            if (depth<0) return false;
        }
        for (unsigned i=b.first;i<=b.last;++i) {
            const auto &line=cfg.instructions[i];
            const auto ip=line.ip;
            if (auto *result=query.result;result && result->single && !result->frame()) result->site.path.push_back(ip);
            if (query.bounds) query.bounds->depth=std::max(query.bounds->depth,unsigned(depth));
            Instruction op;
            if (!decoder.read(image,ip,op) || opaque(op.ins) || op.ins.length!=line.length) return false;
            const auto &ins=op.ins;
            const auto cat=ins.meta.category;
            const auto &rel=ins.raw.imm[0];
            if (line.flow==Flow::Stop) {
                if (depth || ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_count_visible || ins.operand_width!=64) {
                    if constexpr (saves) query.saved->result=CallEffect::Unproved;
                    return false;
                }
                returns=true;
                return true;
            }
            if (line.flow==Flow::Call) {
                if (cat!=ZYDIS_CATEGORY_CALL || !nested(ip,op,depth,false)) return false;
                continue;
            }
            if (line.flow==Flow::Jump || line.flow==Flow::Conditional) {
                if (!rel.is_relative || std::int64_t(ip)+line.length+rel.value.s!=line.target) return false;
                if constexpr (saves) {
                    // A verified imported sibling can only preserve an
                    // explicit origin under the ordinary ABI assumption.
                    if (query.caller && query.caller->prior_counts && !depth && b.taken==FunctionCFG::absent &&
                        (b.exit==FunctionCFG::Exit::Tail || b.exit==FunctionCFG::Exit::Unresolved) &&
                        (line.flow==Flow::Jump ? ins.mnemonic==ZYDIS_MNEMONIC_JMP :
                         b.fall!=FunctionCFG::absent && cat==ZYDIS_CATEGORY_COND_BR && !predicate(ins.mnemonic).empty()) &&
                        (line.target<body.start || line.target>=body.start+body.size) &&
                        query.saved->work.spend(16) && abi_at(image,line.target).id==AbiId::Win64 &&
                        !ordinary_import_thunk_name(image,line.target).empty() &&
                        !NoReturnCalls(image).returns_twice(line.ip,line.target)) {
                        returns=query.saved->import_tail=true;
                        return true;
                    }
                }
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
                if (b.exit==FunctionCFG::Exit::None) {
                    if (!query.tables()) return false;
                    continue;
                }
                return op.op[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.op[0].mem.base==ZYDIS_REGISTER_RIP &&
                    nested(ip,op,depth,true);
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || terminal_instruction(ins,image.pe.subsystem)) return false;
            if constexpr (saves) {
                if (!query.saved->data(decoder,i,op,state) || state.state.frame.sp<-INT_MAX) return false;
                depth=static_cast<int>(-state.state.frame.sp);
            } else if (!data(ip,op,depth)) return false;
        }
        if constexpr (!saves) state.value=depth;
        return b.exit==FunctionCFG::Exit::None;
    }
    template<class State>
    bool joined(const FunctionCFG &cfg,unsigned credit,State initial) {
        const auto count=static_cast<unsigned>(cfg.blocks.size());
        if (count==1 && !cfg.may_repeat) return transfer(cfg,0,initial);
        std::vector<bool> seen;
        if (cfg.may_repeat && query.saved) seen.resize(count);
        unsigned visited=0;
        const auto run=[&](unsigned id,State &state) {
            if (seen.empty() || !seen[id]) ++visited;
            if (!seen.empty()) seen[id]=true;
            return transfer(cfg,id,state);
        };
        return abi_inputs(cfg,0,count,initial,credit,run) && visited==count;
    }
    LeafEffect solve(const FunctionCFG &cfg,unsigned credit,const FlowListing *listing=nullptr) {
        if (cfg.blocks.empty() || cfg.has_extra_entry(body.start) || cfg.instructions.front().ip!=body.start ||
            std::uint64_t(cfg.instructions.back().ip)+cfg.instructions.back().length>body.start+body.size) return {};
        if (query.use==EffectUse::Preserve && (cfg.blocks.size()!=1 || cfg.may_repeat)) return {};
        if (auto *result=query.result) {
            result->single=cfg.branches.empty() && cfg.switch_edges.empty() && !cfg.may_repeat;
            if (!result->single && (query.level || result->use!=ResultFlow::Use::Vector)) return {};
            if (result->single && !result->frame())
                result->site.path.reserve(result->site.path.size()+cfg.instructions.size());
        }
        if (auto *saved=query.saved) {
            saved->graph=&cfg;
            saved->end=body.start+static_cast<unsigned>(body.size);
            saved->rows.resize(cfg.instructions.size());
            if (!joined(cfg,credit,SavedInput::Addresses{})) saved->prefix(decoder,cfg.instructions);
            else if (returns) saved->finish(decoder,query.caller,listing);
            else saved->result=CallEffect::Unproved;
            saved->graph=nullptr;
            return {};
        }
        // Depth alone meets by equality. The richer frame projection
        // above can also forget aliases on a back edge and replay a row.
        if (!joined(cfg,credit,Depth{}) || !returns) return {};
        if (stores) {
            if (!image.readonly_section(body.start,body.size,true)) return {};
            if (query.caller) {
                CallerWrites writes{decoder,image,*query.caller};
                writes.untouched=~changed&0xffffu;
                const bool assumption=!stack_address && !cfg.branches.empty();
                if (!writes.graph(cfg,assumption,!stack_address && query.use==EffectUse::Origin)) {
                    query.caller->invalid_store=true;
                    return {};
                }
                stores=writes.assumed;
            } else if (stack_address) return {};
        }
        if (query.unused_vectors) *query.unused_vectors=unused;
        return {~changed,stores,true};
    }
};

static LeafEffect local_effects(const Decoder &decoder,const Image &image,DirectBody body,EffectQuery query) {
    const auto credit=query.credit();
    if (!credit || !body.size || body.size>leaf_byte_limit || body.extra_entry) return {};
    if (auto *bounds=query.bounds) {
        if (query.level>=StackBounds::levels+unsigned(query.result!=nullptr)) return {};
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
    auto start=body.start;
    auto available=credit;
    if (const auto *code=query.frozen;code && code->bound==end && !code->ops.empty() &&
        code->ops.begin()->first==body.start && !code->overlap && code->partial.empty()) {
        const auto &[ip,last]=*code->ops.rbegin();
        if (query.result && last.ins.meta.category==ZYDIS_CATEGORY_CALL && !last.no_return) {
            // Leaf discovery stops as soon as it sees CALL. Reuse that
            // prefix and request just its continuation. A branch before
            // the CALL would leave undiscovered incoming edges.
            available=std::min(available,ResultFlow::nested_steps);
            start=ip+last.ins.length;
            if (start>=end || code->has_targets || code->cfg_eh || code->ops.size()>=available) return {};
            available-=static_cast<unsigned>(code->ops.size());
        } else {
            if (!charge(unsigned(code->ops.size())) || code->cfg_eh) return {};
            auto borrowed=decoder;
            borrowed.leaf=code;
            return CallFootprint{borrowed,image,body,query}.solve(function_cfg(image,*code),credit);
        }
    }
    const FlowRange range{body.start,end};
    // A private runtime tail may be an indirect import. The listing
    // leaves its unresolved exit visible for the contract check above.
    const auto tables=query.tables() ? 4u : query.bounds && !query.result ? 1u : 0u;
    const auto kind=query.bounds || query.use==EffectUse::Selector ? LocalBody::Direct : LocalBody::Leaf;
    auto listing=discover_local_body(image,{start,end},available,tables,kind);
    if (start!=body.start) {
        const auto &prefix=query.frozen->ops;
        listing.ops.insert(listing.ops.begin(),prefix.size(),FlowInstruction{});
        std::uint32_t next=body.start;
        unsigned index=0;
        for (const auto &[ip,op]:prefix) {
            if (ip!=next) return {};
            auto &line=listing.ops[index++];
            line=op.as_flow(ip,image.pe.subsystem);
            next+=line.length;
            if (line.flow==Flow::Next) continue;
            if (line.flow!=Flow::Call || next!=start || !op.ins.raw.imm[0].is_relative) return {};
            const auto target=std::int64_t(next)+op.ins.raw.imm[0].value.s;
            if (target<0 || target>=image.pe.image_size) return {};
            line.target=static_cast<std::uint32_t>(target);
        }
    }
    if (!charge(unsigned(listing.ops.size())) || listing.overlapping || listing.apx || listing.resume ||
        !listing.partial.empty() || !listing.jumps.empty() || !listing.transfers.empty() ||
        !listing.call_entries.empty() || (!query.tables() && !listing.switches.empty())) {
        if (query.saved) {
            if (listing.overlapping || listing.apx || listing.ops.empty()) query.saved->result=CallEffect::Unproved;
            else query.saved->prefix(decoder,listing.ops);
        }
        return {};
    }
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
    return CallFootprint{decoder,image,body,query}.solve(cfg,credit,&listing);
}

static bool admissible_call(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call) {
    return !opaque(call) && call.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && call.operand_width==64 &&
           !image.go_code(ip) && !second_return(image,ip,call);
}

// A checked Win64 page probe can loop, but it restores the incoming
// argument and the requested allocation size on its normal return.
static bool stack_probe(const Image &image,std::uint32_t ip,const ZydisDecodedInstruction &call,DirectBody body) {
    if (image.sysv_abi()) return false;
    const auto next=image.at(ip+call.length,true);
    return next.size()>=3 && next[0]==0x48 && (next[1]==0x29 || next[1]==0x2b) &&
           preserved_probe_call(image,ip,body.start,static_cast<unsigned>(body.size));
}

bool ResultFlow::nested(const Decoder &decoder,const Image &image,std::uint32_t ip,const Instruction &op,
                        unsigned depth,bool tail,StackBounds &bounds,unsigned level) {
    if (level>=StackBounds::levels || !op.ins.raw.imm[0].is_relative || (tail && depth)) return false;
    // A nested proof shares a tighter aggregate allowance. Count the
    // entire parent projection, not just the prefix before this call.
    if (!level && !frame() && !narrow) {
        if (bounds.budget<=leaf_steps-nested_steps) return false;
        bounds.budget-=leaf_steps-nested_steps;
        narrow=true;
    }
    if (!bounds.budget) return false;
    const auto callee=result_body(image,ip,op.ins);
    if (!callee || callee->extra_entry) return false;
    if (tail) {
        if (!frame()) site.tails.push_back(ip);
        // The target inherits this exact frame and continues the same
        // value chain. Its RET is the only exit of the enclosing call.
        const auto result=local_effects(decoder,image,*callee,{.use=EffectUse::Return,.bounds=&bounds,
            .level=level+1,.caller=&site,.result=this});
        return result.verified && !result.stores;
    }
    const auto prefix=std::span(site.path).first(frame() ? 0 : site.path.size()-1);
    CallSite inner{prefix,ip,true};
    ResultFlow child{inner,use,vectors};
    auto region=bounds;
    region.depth=0;
    const bool complete=child.analyze(decoder,image,*callee,region,level+1);
    bounds.budget=region.budget;
    const auto bytes=std::uint64_t(depth)+AbiDescriptor::word+region.depth;
    if (!complete || !child.single || bytes>UINT_MAX) return false;
    bounds.depth=std::max(bounds.depth,static_cast<unsigned>(bytes));
    changed|=child.changed;
    defined|=child.defined;
    for (auto bits=vectors;bits;bits&=bits-1) {
        const auto id=std::countr_zero(bits);
        lanes[id].append(child.lanes[id]);
    }
    site.assumes_frame|=inner.assumes_frame;
    site.unwind_frame|=inner.unwind_frame;
    return true;
}

bool ResultFlow::analyze(const Decoder &outer,const Image &image,DirectBody body,StackBounds &bounds,
                         unsigned level,const FunctionCode *frozen) {
    auto decoder=outer;
    if (frozen) decoder.leaf=frozen;
    const auto proof=local_effects(decoder,image,body,{.use=EffectUse::Return,.bounds=&bounds,.level=level,
                                  .frozen=frozen,.caller=&site,.result=this});
    if (!proof.verified || site.invalid_store) return false;
    if (single && !frame()) {
        if (site.path.empty()) return false;
        site.ret=static_cast<unsigned>(site.path.size()-1);
        if (validate && !CallerWrites{decoder,image,site}.path(site.steps().first(site.ret))) {
            site.invalid_store=true;
            return false;
        }
    }
    site.assumes_return=proof.stores;
    return true;
}

bool ResultFlow::read(const Decoder &decoder,const Image &image,const ZydisDecodedInstruction &call) {
    if (!admissible_call(image,site.ip,call)) return false;
    const auto *body=site.projection.target(image,site.ip,call);
    if (!body) return false;
    if (stack_probe(image,site.ip,call,*body)) return true;
    const FunctionCode *frozen=nullptr;
    if (site.project) {
        frozen=site.projection.read(image,site.ip,call);
        if (!frozen) return false;
        if (site.projection.complete) {
            if (use==Use::Integer && frozen->has_targets && !function_cfg(image,*frozen).branches.empty()) {
                site.conditional=true;
                return false;
            }
        } else if (frozen->ops.rbegin()->second.ins.meta.category!=ZYDIS_CATEGORY_CALL) return false;
    }
    StackBounds bounds;
    bounds.budget=leaf_steps;
    return analyze(decoder,image,*body,bounds,0,frozen);
}

std::optional<unsigned> private_call_depth(const Decoder &decoder,const Image &image,std::uint32_t ip,
        const ZydisDecodedInstruction &call,CalleeProjection &projection) {
    if (!admissible_call(image,ip,call)) return {};
    const auto *body=projection.target(image,ip,call);
    if (!body) return {};
    const auto *frozen=projection.code();
    if (frozen && !projection.complete && frozen->ops.rbegin()->second.ins.meta.category!=ZYDIS_CATEGORY_CALL) return {};
    CallSite site{{},ip,false};
    ResultFlow frame{site,ResultFlow::Use::Frame};
    StackBounds bounds;
    bounds.budget=ResultFlow::nested_steps;
    if (!frame.analyze(decoder,image,*body,bounds,0,frozen)) return {};
    return bounds.depth;
}

static CallEffect saved_effect(const Decoder &decoder,const Image &image,DirectBody body,ZydisRegister reg,
                               unsigned lanes,bool strict,CallSite *site,LaneWrites *parts,bool *balanced,
                               AbiBudget *budget) {
    if (body.extra_entry) {
        if (!strict) return CallEffect::Convention;
        // A handler, an inherited frame or a secondary entry cannot
        // prove preservation on ordinary returns. For a qualified ABI
        // answer the primary unwind row must independently certify a
        // PUSH of the original register, before even a byte was changed.
        const auto r=gpr_number(reg);
        if (image.sysv_abi() || r<0 || abi_at(image,body.start).id!=AbiId::Win64) return CallEffect::Unproved;
        const auto row=image.runtime_piece(body.start);
        if (!row || !row->win64_unwind || !row->handler || row->entry!=body.start || row->begin!=body.start ||
            row->entry_end!=row->end || row->end-body.start!=body.size ||
            !image.readonly_section(body.start,body.size,true)) return CallEffect::Unproved;
        const auto frame=image.fixed_stack_allocation(row->end-1);
        return frame && frame->begin==row->begin && frame->end==row->end && (frame->pushed&(1u<<r)) ?
            CallEffect::Convention : CallEffect::Unproved;
    }
    const bool expanded=site!=nullptr;
    SavedInput saved{image,reg,lanes,strict,expanded};
    if (saved.wanted>=16) return CallEffect::Unproved;
    const AbiTarget key{body.start,abi_at(image,body.start).id};
    const unsigned mode=(unsigned(body.size)<<11)|(saved.wanted<<7)|(lanes<<3)|
                        (unsigned(saved.vector)<<2)|(unsigned(strict)<<1)|unsigned(expanded);
    unsigned cost=1;
    const EffectQuery query{.use=EffectUse::Saved,.cost=&cost,.saved=&saved,.caller=site};
    const unsigned initial=1+query.credit()+saved.work.remaining;
    unsigned work=initial;
    OriginCache::Data::Saved *cache=nullptr;
    // A prior count can borrow provisional witnesses from another
    // site. Never look it up or publish it as a standalone effect.
    if (decoder.cache && !(site && site->prior_counts)) {
        auto &owner=decoder.cache->saved;
        if (!owner) owner=std::make_unique<OriginCache::Data::Saved>();
        cache=owner.get();
        if (const auto *hit=cache->find(key,mode,work)) {
            if (budget && !budget->spend(initial-work)) return CallEffect::Unproved;
            if (parts) *parts=hit->lanes;
            if (balanced) *balanced=hit->balanced;
            return hit->result;
        }
    }
    local_effects(decoder,image,body,query);
    if (budget && !budget->spend(cost+CalleeProjection::allowance-saved.work.remaining))
        return CallEffect::Unproved;
    if (site && site->prior_counts && (!saved.work.remaining || key.abi!=AbiId::Win64 || saved.variable_return ||
        !image.readonly_section(body.start,body.size,true)))
        return CallEffect::Unproved;
    if (key.abi==AbiId::Unknown && saved.result==CallEffect::Convention)
        saved.result=CallEffect::Unproved;
    const auto writes=saved.valid_parts ? saved.parts : LaneWrites{15,0};
    if (parts) *parts=writes;
    if (balanced) *balanced=saved.balanced;
    // A caller-relative alias check spends that site's own budget.
    // Neither a successful check nor a failure transfers to another call.
    if (cache && !(site && saved.conditional) && cost<=query.credit() && saved.work.remaining)
        cache->store(key,mode,cost+CalleeProjection::allowance-saved.work.remaining,
                     OriginCache::Data::SavedEffect{saved.result,writes,saved.balanced});
    return saved.result;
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
        const auto preserved=preservation(decoder,image,ip,call,ZYDIS_REGISTER_RBP);
        if (preserved==CallEffect::Unproved) kind=Effect::DropBase;
        else if (preserved==CallEffect::Convention) kind=Effect::Convention;
    }
    return Effect{kind,-8-std::int64_t(bounds.depth),std::int64_t(bounds.depth)+bounds.top,
                  RuntimeWrite::Unknown,bounds.all_below};
}

CallEffect preservation(const Decoder &decoder,const Image &image,std::uint32_t ip,
                        const ZydisDecodedInstruction &call,ZydisRegister root,bool strict,
                        CallSite *site,unsigned lanes,LaneWrites *parts,bool *balanced,AbiBudget *budget) {
    if (parts) *parts={15,0};
    if (balanced) *balanced=false;
    if (root==ZYDIS_REGISTER_RSP || !admissible_call(image,ip,call)) return CallEffect::Unproved;
    const auto vector=xmm_id(root);
    const bool saved=nonvolatile_gpr(root,image.sysv_abi()) ||
        (!image.sysv_abi() && vector>=0 && vector<16 && (win64_abi.preserved_xmm()&(1u<<vector)));
    auto body=direct_body(image,ip,call,saved || site ? leaf_byte_limit : 256u);
    if (!body && (saved || site)) body=direct_body(image,ip,call);
    if (!body) return saved && !strict ? CallEffect::Convention : CallEffect::Unproved;
    if (image.go_code(body->start)) return CallEffect::Unproved;
    if (saved) return saved_effect(decoder,image,*body,root,lanes,strict,site,parts,balanced,budget);
    if (root!=ZYDIS_REGISTER_NONE && stack_probe(image,ip,call,*body)) return CallEffect::Preserved;
    const auto reg=gpr_number(root);
    if (root!=ZYDIS_REGISTER_NONE && reg<0 && (vector<0 || vector>=16)) return CallEffect::Unproved;
    const auto bit=reg>=0 ? 1u<<reg : vector>=0 ? 1u<<(16+vector) : 0;
    if (!site) {
        // Stack and slot consumers require a strict no-write proof.
        // They cannot borrow a caller-specific normal-return assumption.
        const auto result=local_effects(decoder,image,*body,{EffectUse::Preserve});
        return result.verified && !result.stores && (!bit || (result.untouched&bit))
            ? CallEffect::Preserved : CallEffect::Unproved;
    }
    const AbiTarget key{body->start,abi_at(image,body->start).id};
    EffectQuery query{.use=EffectUse::Origin,.caller=site};
    unsigned cost=1,work=query.credit()+1;
    const auto limit=static_cast<unsigned>(body->size);
    const auto classify=[&](const LeafEffect &result) {
        if (!(result.untouched&bit)) return CallEffect::Unproved;
        site->assumes_return=result.stores;
        return CallEffect::Preserved;
    };
    if (decoder.cache)
        if (const auto *memo=decoder.cache->leaves.find(key,limit,work)) return classify(*memo);
    query.cost=&cost;
    const auto result=local_effects(decoder,image,*body,query);
    if (decoder.cache && !site->checked_store && (cost<work || (result.untouched && cost==work)))
        decoder.cache->leaves.store(key,limit,cost,result);
    return classify(result);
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
        unsigned before,std::uint32_t entry,std::string_view reg,bool known_entry,unsigned &remaining,
        bool show_candidates) {
    OriginDefinitions result;
    const auto wanted=gpr(reg);
    const auto ext=wanted==ZYDIS_REGISTER_NONE ? extended_part(reg) : ExtendedPart{};
    const unsigned id=ext ? ext.id : gpr_number(wanted);
    if (before>=cfg.instructions.size() || id>=32) { result.unknown=true; return result; }
    const auto width=ext ? ext.bits : ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,wanted);
    const auto bits=fixed_width::low(width)<<fixed_width::byte_shift(wanted);
    const SSARegister key{SSARegister::Bank::Gpr,id,bits};
    const auto use=cfg.instructions[before].ip;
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
        scan.context.graph=&cfg;
        scan.caller_cfg=&cfg;
        scan.only_call=call;
        scan.show_candidates=show_candidates && call;
        scan.first_write_only=true;
        auto answer=origin_query(image,entry,use,reg,1,path,false,&scan);
        result.assumptions.merge(scan.assumptions);
        result.unknown|=scan.uncertain || !answer.error.empty();
        if (!answer.lines.empty()) {
            result.lines.push_back(std::move(answer.lines.front()));
            if (scan.candidate_from!=UINT32_MAX) result.barriers.push_back(pos);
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
    if (origin && origin->context.graph) {
        auto &ctx=origin->context;
        if (origin->callee_entry || ctx.leaf || ctx.graph->instructions.empty() ||
            ctx.graph->instructions.front().ip!=begin) ctx.graph=nullptr;
    }
    const auto *program=origin && origin->context.graph ? &origin->context.graph->micro_ir() : nullptr;
    const Decoder decoder(origin ? origin->context.cache : nullptr,program,origin ? origin->context.leaf : nullptr);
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
    AbiBudget continuation{CalleeProjection::allowance};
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
            if (origin) {
                site.source=origin->caller_cfg;
                site.numbers=origin->context.graph;
                site.show_candidates=origin->show_candidates && site.source && !origin->callee_entry && !origin->returned;
                if (origin->candidate_from!=UINT32_MAX) site.projection.work=continuation;
            }
            if (origin && !nback) site.selected=origin->returned;
            site.project=origin && origin->expand_returns && !origin->returned && root==ZYDIS_REGISTER_RAX;
            CallEffect effect;
            if (site.selected) {
                // The bound exit was proved against this exact CALL and
                // register before requesting its operand evidence.
                site.ret=static_cast<unsigned>(site.selected->path.size()-1);
                effect=CallEffect::DefinedReturn;
            } else if (root==ZYDIS_REGISTER_RAX) {
                ResultFlow result{site,ResultFlow::Use::Integer};
                effect=result.read(decoder,image,item.ins) ? result.accumulator(wanted) : CallEffect::Unproved;
            } else {
                const bool prior=origin && origin->candidate_from!=UINT32_MAX;
                const auto site_limit=site.projection.work.remaining;
                effect=preservation(decoder,image,previous,item.ins,root,false,&site,0,nullptr,nullptr,
                                    prior ? &continuation : nullptr);
                if (prior && (!continuation.spend(site_limit-site.projection.work.remaining) || !continuation.remaining)) {
                    out.scope+="; partial: call projection budget";
                    site.possible_save=false;
                    effect=CallEffect::Unproved;
                }
                if (site.assumes_return && (!origin || !(origin->expand_returns || origin->first_write_only ||
                    origin->context.separate_inputs))) {
                    site.assumes_return=false;
                    effect=CallEffect::Unproved;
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
            if (origin && site.possible_save && origin->candidate_from==UINT32_MAX) continuation=site.projection.work;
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
                    if (!site.tails.empty()) {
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
                    const auto base=next_is_base;
                    if (out.lines.size()<limit) evidence(previous,decoder.format(item,image.pe.image_base+previous));
                    else out.limited=true;
                    if (!origin || origin->candidate_from==UINT32_MAX)
                        out.scope+="; callee preservation unproved, earlier source unresolved";
                    if (origin && site.possible_save && !out.limited) {
                        if (origin->candidate_from!=UINT32_MAX) {
                            origin->qualify(out);
                            origin->several_calls=true;
                        }
                        origin->candidate_from=unsigned(out.lines.size());
                        next_is_base=base;
                        if (!origin->only_call) continue;
                    }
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
            if (origin && origin->candidate_from==out.lines.size()) {
                if (out.lines.size()<limit) evidence(begin,text);
                else out.limited=true;
            } else if (out.lines.empty()) out.lines.push_back({begin,text});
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
