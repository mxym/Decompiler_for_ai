#include "native_callsite.hpp"
#include "native_call_inputs.hpp"
#include "native_winapi.hpp"
#include "native_call_predecessors.hpp"
#include "native_stack_calls.hpp"
#include "native_decode.hpp"
#include "native_entry_reads.hpp"
#include "native_local.hpp"
#include "native_register_calls.hpp"
#include "native_stride.hpp"
#include "native_sysv.hpp"
#include "native_use.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <array>
#include <type_traits>

namespace dfa::native {
static const FunctionBody::CallFrames *focused_frames(const Image &,const FunctionCode &,FunctionBody &,std::uint32_t);
namespace {
using Reg=ZydisRegister;
using U32=std::uint32_t;
constexpr Reg win[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
constexpr Reg sysv[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                      ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
std::span<const Reg> slots(const Image &image) {
    return image.sysv_abi() ? std::span<const Reg>(sysv) : std::span<const Reg>(win);
}
Reg full(Reg r) {return enclosing64(r);}
Reg physical_register(Reg r,unsigned width) {
    switch (width) {
    case 8: return static_cast<Reg>((r<ZYDIS_REGISTER_RSP ? ZYDIS_REGISTER_AL : ZYDIS_REGISTER_SPL-4)+
                                    (r-ZYDIS_REGISTER_RAX));
    case 16: return ZydisRegisterEncode(ZYDIS_REGCLASS_GPR16,ZydisRegisterGetId(r));
    case 32: return ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,ZydisRegisterGetId(r));
    default: return r;
    }
}
unsigned bit(Reg r) {
    r=full(r);
    return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 ? 1u<<(r-ZYDIS_REGISTER_RAX) : 0;
}
bool low_register(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.size==8 || v.size==16) &&
           !(v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH);
}

// Only relative jumps on flags. LOOP, XBEGIN and indirect transfers
// need more state than the two bounded walks below keep.
bool flag_branch(const ZydisDecodedInstruction &ins) {
    return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
           ins.raw.imm[0].is_relative &&
           !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
           ((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
            (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80));
}

bool relative_jump(const ZydisDecodedInstruction &ins) {
    return ins.mnemonic==ZYDIS_MNEMONIC_JMP && ins.raw.imm[0].is_relative &&
           !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT));
}

bool snapshot_covers(unsigned write,unsigned read) {
    // A low dword write on x86-64 also establishes the high half of its
    // enclosing GPR. A word or byte write leaves the other bits unchanged.
    return write==read || (write==32 && read==64);
}
unsigned inputs(const ZydisDecodedOperand &v) {
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return bit(v.reg.value);
    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return bit(v.mem.base)|bit(v.mem.index);
    return 0;
}
bool zero(const FunctionOp &op) {
    const auto m=op.ins.mnemonic;
    return (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
        op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==op.ops[0].reg.value;
}

// CallSetup stores three bits per contributing instruction in entry_inputs.
// Up to seven assignments and two extra steps of a leading update.
// The top five bits hold the update length and the number of statements
// to sequence before the call in the full view, respectively.
constexpr unsigned update_shift=3*(6+1+2);
constexpr unsigned prefix_shift=update_shift+2;

bool arithmetic(const BodyRow &row) {
    if (row.kind==BodyRowKind::Update) return true;
    if (row.kind!=BodyRowKind::Statement || row.op->ins.operand_count_visible<2) return false;
    switch (row.op->ins.mnemonic) {
    case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SUB:
        return row.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && !zero(*row.op);
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR:
    case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
        return true;
    default: return false;
    }
}

// Reuse an arithmetic row already lifted by the body planner.
// None of its inputs may be overwritten by a later assignment,
// and no later assignment may read the result.
bool leading_update(const FunctionCode &code,const BodyRow &row,U32 after,unsigned possible,
                    unsigned reads,unsigned writes,bool load) {
    const auto &dst=row.op->ops[0];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || !row.count || row.count>3) return false;
    const auto dest=bit(dst.reg.value);
    if (!(dest&possible) || (dest&(reads|writes))) return false;
    auto it=code.ops.find(row.rva);
    auto pc=row.rva;
    for (unsigned n=0;n<row.count;++n,++it) {
        if (it==code.ops.end() || it->first!=pc) return false;
        const auto &op=it->second;
        if ((n && op.incoming) || op.ins.operand_count_visible<2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=dst.reg.value ||
            (op.ins.operand_count_visible>2 && op.ops[2].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
            (inputs(op.ops[1])&writes)) return false;
        if (op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA) {
            if (load) return false;
            load=true;
        }
        pc+=op.ins.length;
    }
    return pc==after;
}

enum class PriorCopy { None, Named, Pending };
enum class Setup { Ordinary, Project, AcrossUpdate, Ordered };
bool register_copy(const FunctionOp &op);

// A snapshot lists only the adjacent setup instructions. No arity, return
// register, or unseen argument is inferred. A destination must not feed the
// call target, an address calculation, or any other grouped assignment.
unsigned setup(const Image &image,const FunctionCode &code,std::span<const BodyRow> rows,
               const BodyRow &call,unsigned possible,bool untyped,unsigned &leading,
               PriorCopy &copy,Setup mode=Setup::Ordinary) {
    if (call.op->incoming || call.op->ins.operand_count_visible!=1 ||
        call.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        (call.op->direct && (*call.op->direct==call.rva+call.op->ins.length || call.op->linked()))) return 0;
    const auto marked=[&](U32 at) {
        return image.project && (!image.project->comment(at).empty() || !image.project->label(at).empty());
    };
    U32 ip=call.rva;
    if (marked(ip)) return 0;
    unsigned reads=inputs(call.op->ops[0]),writes=0,count=0;
    bool load=call.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY;
    bool extra=untyped;
    const bool project_low=mode==Setup::Project,ordered=mode==Setup::Ordered;
    bool cross_update=mode==Setup::AcrossUpdate;
    unsigned stack_slots=0;
    for (auto it=rows.rbegin();it!=rows.rend();++it) {
        const auto &row=*it;
        if (row.region!=RegionForm::None || row.indented!=call.indented) break;
        // An ELF caller's declaration may sit on its first MOV. Only
        // probe that one assignment; grouping must retain its anchor.
        if (marked(row.rva) && !(project_low && !count && row.kind==BodyRowKind::Statement &&
            row.count==1 && row.rva==code.ops.begin()->first &&
            image.is_elf() && image.project->typed(row.rva) && image.project->comment(row.rva).empty() &&
            !row.op->non_branch_entry && !call.op->non_branch_entry)) break;
        if (!ordered && arithmetic(row) && leading_update(code,row,ip,possible,reads,writes,load)) {
            if (!cross_update || row.kind!=BodyRowKind::Statement || row.count!=1 || row.op->incoming) {
                leading=row.count;
                return count+1;
            }
            // Only a physical snapshot can move past a single update.
            // Preserve its exact assignment, including the old destination
            // and every address input, when checking earlier instructions.
            const auto dest=bit(row.op->ops[0].reg.value);
            writes|=dest;
            reads|=inputs(row.op->ops[1])|dest;
            load|=row.op->ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
            ip=row.rva;
            ++count;
            cross_update=false;
            continue;
        }
        if (row.kind!=BodyRowKind::Statement || row.rva+row.op->ins.length!=ip) break;
        const auto &op=*row.op;
        if (op.ins.operand_count_visible!=2) break;
        const auto m=op.ins.mnemonic;
        const auto &dst=op.ops[0],&src=op.ops[1];
        // A physical low-register write leaves the other bits untouched.
        // Keep its actual destination even when its source is a constant.
        if (dst.size<32 && ((image.project && (!project_low || count)) ||
            m!=ZYDIS_MNEMONIC_MOV || !low_register(dst))) break;
        // A stack write may be a spill. Keep the physical address and
        // width, never mix stores with loads or infer parameters. Win64
        // has room here for four registers and up to three disjoint slots.
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const bool multiple=ordered && !image.sysv_abi();
            if ((!extra || load) && (!multiple || !stack_slots)) break;
            if (op.names || m!=ZYDIS_MNEMONIC_MOV ||
                !frame_slot(dst,op.ins.address_width) || dst.mem.base!=ZYDIS_REGISTER_RSP ||
                (dst.size!=32 && dst.size!=64) ||
                (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                 (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || !bit(src.reg.value) || src.size!=dst.size)) ||
                (inputs(src)&writes)) break;
            const auto off=dst.mem.disp.value;
            const auto first=image.sysv_abi() ? 0 : 32;
            if (off<first || off>first+(multiple ? 16 : 0) || off%8) break;
            const auto slot=1u<<((off-first)/8);
            if (stack_slots&slot) break;
            stack_slots|=slot;
            reads|=inputs(src)|inputs(dst);
            load=true;
            extra=false;
            ip=row.rva;
            ++count;
            if (op.incoming) break;
            continue;
        }
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
        // A zeroing idiom reaches a Statement only if its flags are dead.
        if (!zero(op) && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
            m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_LEA) break;
        const auto dest=bit(op.ops[0].reg.value),used=zero(op) ? 0u : inputs(src);
        const bool memory=m!=ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY;
        if ((dest&(reads|writes)) || (load && memory && (!ordered || stack_slots))) break;
        if (used&writes) {
            if (ordered) break;
            // An earlier copy must not appear to read the new value of
            // its source. A named input already identifies the old value.
            // For a raw register defer the decision until all paths agree.
            if (!(dest&possible) || !(used&writes&possible) || !register_copy(op)) break;
            if (op.names && !op.names->inputs[1].empty() &&
                op.names->inputs[1]!=ZydisRegisterGetString(src.reg.value)) {
                copy=PriorCopy::Named;
                return count+1;
            }
            if (untyped && !op.names) copy=PriorCopy::Pending;
            break;
        }
        if (!(dest&possible)) {
            // SysV can set EAX before a call. Retain it as a physical
            // assignment, without inferring a variadic signature.
            if (!extra || op.names || !image.sysv_abi() || dst.reg.value!=ZYDIS_REGISTER_EAX ||
                (!zero(op) && (m!=ZYDIS_MNEMONIC_MOV || src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                               src.imm.value.u>8))) break;
            extra=false;
        }
        writes|=dest;
        reads|=used;
        load|=memory;
        ip=row.rva;
        ++count;
        if (op.incoming || (!untyped && dst.size<32)) break;
    }
    // Do not annex isolated locals beyond the first stack slot.
    if (stack_slots&(stack_slots+1)) return 0;
    return writes&possible ? count : 0;
}

bool result_copy(const BodyRow &row) {
    return row.kind==BodyRowKind::Statement && register_copy(*row.op) &&
           full(row.op->ops[1].reg.value)==ZYDIS_REGISTER_RAX;
}

// A physical snapshot can retain multiple reads in instruction order.
// Retry only at a memory boundary. Keep the original setup when a result
// test or copy could still be rendered together with the call.
unsigned ordered_setup(const Image &image,const FunctionCode &code,std::span<const BodyRow> rows,
                       const BodyRow &call,unsigned possible,unsigned count,const BodyRow *next) {
    if (rows.size()<=count || call.op->incoming || call.op->ins.operand_count_visible!=1 ||
        (call.op->direct && next && (next->conditional() || result_copy(*next)))) return count;
    const auto &prev=rows[rows.size()-count-1];
    if (prev.kind!=BodyRowKind::Statement || prev.op->ins.operand_count_visible!=2) return count;
    const auto &op=*prev.op;
    if (op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY &&
        (op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA)) return count;
    // A verified RIP-relative GOT slot reads no argument register.
    // Group earlier loads in physical order just as for a PLT call.
    // Leave stack stores, arbitrary memory targets and unverified
    // imports separate so none can move across the target read.
    if (call.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        (op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY || !image.is_elf() || code.inferred ||
         code.apx || image.go_code(call.rva) || !sysv_import_call(image,call.rva))) return count;
    unsigned leading=0;
    PriorCopy copy=PriorCopy::None;
    const auto more=setup(image,code,rows,call,possible,true,leading,copy,Setup::Ordered);
    if (more<=count || more>7) return count;
    if (op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
        // Leave an immediate spill/reload pair and a longer sequence of
        // local stack initializers visible independently of the call.
        auto stack_move=[](const BodyRow &row,unsigned index) {
            if (row.kind!=BodyRowKind::Statement || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return false;
            const auto &v=row.op->ops[index];
            return frame_slot(v,row.op->ins.address_width) && v.mem.base==ZYDIS_REGISTER_RSP;
        };
        const auto start=rows.size()-more;
        if (start && stack_move(rows[start],0) && stack_move(rows[start-1],0)) return count;
        if (next && stack_move(*next,1)) {
            const auto off=next->op->ops[1].mem.disp.value;
            if (off>=32 && off<56) return count;
        }
    }
    return more;
}

// Give conventional arguments first choice. Otherwise a snapshot can
// include preceding independent assignments or the same stack/EAX write
// used in a caller without debug data.
unsigned extra_setup(const Image &image,const FunctionCode &code,std::span<const BodyRow> rows,
                     const BodyRow &call,unsigned possible,unsigned count,const BodyRow *next,bool update) {
    if (rows.size()<=count) return count;
    const auto &before=rows[rows.size()-count-1];
    if (before.kind!=BodyRowKind::Statement || before.op->ins.operand_count_visible!=2) return count;
    const auto &dst=before.op->ops[0];
    if (update) {
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size<32 || !(bit(dst.reg.value)&possible))
            return count;
    } else if (before.op->names) return count;
    else if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
        // A register store is often a spill for use after the call.
        if (before.op->ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return count;
    } else if (!image.sysv_abi() || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.reg.value!=ZYDIS_REGISTER_EAX)
        return count;
    // A bare call may yet be bound by forward_calls(). Never consume it.
    const auto site=code.known_calls.find(call.rva);
    if (site!=code.known_calls.end() && (!count || site->second.count)) return count;
    // Leave a neighbouring call and result test or copy available
    // for the compact expression planner.
    if (call.op->direct && next && (next->conditional() || result_copy(*next))) return count;
    unsigned leading=0;
    PriorCopy copy=PriorCopy::None;
    const auto more=setup(image,code,rows,call,possible,!update,leading,copy,
                          update ? Setup::AcrossUpdate : Setup::Ordinary);
    if (more<=count || leading || copy!=PriorCopy::None || result_copy(rows[rows.size()-more])) return count;
    return more;
}

// Describe register values at function entry, without asserting that any
// of them is a parameter. A 32-bit copy can prove only the low 32 bits.
bool register_copy(const FunctionOp &op) {
    return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 &&
           op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
           op.ops[0].size==op.ops[1].size && (op.ops[0].size==32 || op.ops[0].size==64) &&
           bit(op.ops[0].reg.value) && bit(op.ops[1].reg.value) &&
           full(op.ops[0].reg.value)!=ZYDIS_REGISTER_RSP && full(op.ops[1].reg.value)!=ZYDIS_REGISTER_RSP;
}

template<class Value,U32 saved_bit> struct RegisterSources {
    static constexpr U32 saved=saved_bit;
    std::array<Value,16> regs{};
    unsigned candidates(bool sysv) const {
        unsigned mask=0;
        for (unsigned i=0;i<regs.size();++i)
            if (regs[i] && nonvolatile_gpr(static_cast<Reg>(ZYDIS_REGISTER_RAX+i),sysv)) mask|=1u<<i;
        return mask;
    }
    void cross_call(unsigned preserved) {
        for (unsigned i=0;i<regs.size();++i)
            regs[i]=regs[i] && (preserved&(1u<<i)) ? regs[i]|saved : 0;
    }
};

struct Copies : RegisterSources<std::uint8_t,16> {
    static constexpr unsigned slot=7,narrow=8;

    bool merge(const Copies &other) {
        bool changed=false;
        for (unsigned i=0;i<regs.size();++i) {
            const auto a=regs[i],b=other.regs[i];
            regs[i]=(a&slot)==(b&slot) ? a|b : 0;
            changed|=a!=regs[i];
        }
        return changed;
    }
    void step(const Image &image,U32 ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        if (register_copy(op)) {
            auto source=regs[full(op.ops[1].reg.value)-ZYDIS_REGISTER_RAX];
            if (source && op.ops[0].size==32) source|=narrow;
            regs[full(op.ops[0].reg.value)-ZYDIS_REGISTER_RAX]=source;
            return;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            ins.meta.category==ZYDIS_CATEGORY_SYSTEM || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) {
            regs={};
            return;
        }
        // The function cache omits hidden operands. Account for MUL, CDQ,
        // string instructions, and conditional or partial register writes.
        // RSP is never an entry copy. Only POP's visible destination
        // can overwrite a tracked register.
        if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) return;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto args=ins.mnemonic==ZYDIS_MNEMONIC_POP ?
            std::span<const ZydisDecodedOperand>(op.ops,ins.operand_count_visible) : data_operands(image,ip,op,all);
        if (!args.data()) {
            regs={};
            return;
        }
        for (const auto &v:args) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto r=full(v.reg.value);
            if (r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15) regs[r-ZYDIS_REGISTER_RAX]=0;
        }
    }
};

Reg indirect_source(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || op.direct || op.names || ins.operand_count_visible!=1 ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 || ins.address_width!=64 ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK))) return ZYDIS_REGISTER_NONE;
    const auto &v=op.ops[0];
    if (v.size!=64) return ZYDIS_REGISTER_NONE;
    Reg src;
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) src=v.reg.value;
    else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
             v.mem.index==ZYDIS_REGISTER_NONE && (v.mem.segment==ZYDIS_REGISTER_DS || v.mem.segment==ZYDIS_REGISTER_SS))
        src=v.mem.base;
    else return ZYDIS_REGISTER_NONE;
    return bit(src) && src!=ZYDIS_REGISTER_RSP ? src : ZYDIS_REGISTER_NONE;
}

// Reuse the register states needed by call snapshots. Rendering an
// untyped body does not require field inventories, spill histories,
// nested paths or any scans of callees beyond the ordinary ABI check.
constexpr std::size_t snapshot_limit=384;
struct ObjectInputs {
    std::array<unsigned,16> copies{};
    unsigned bases=0,targets=0;
    bool calls=false;
    void observe(const FunctionOp &op) {
        const auto &ins=op.ins;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            calls=true;
            targets|=bit(indirect_source(op));
            return;
        }
        if (!ins.operand_count_visible || ins.operand_count_visible>2 || ins.address_width!=64) return;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 && register_copy(op)) {
            const auto dst=op.ops[0].reg.value,src=op.ops[1].reg.value;
            if (dst!=src) copies[src-ZYDIS_REGISTER_RAX]|=1u<<(dst-ZYDIS_REGISTER_RAX);
            return;
        }
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                v.mem.index==ZYDIS_REGISTER_NONE && v.mem.base!=ZYDIS_REGISTER_RSP &&
                v.mem.base>=ZYDIS_REGISTER_RAX && v.mem.base<=ZYDIS_REGISTER_R15)
                bases|=1u<<(v.mem.base-ZYDIS_REGISTER_RAX);
        }
    }
    bool candidate(const Image &image,const FunctionCode &code,U32 entry) const {
        for (const auto reg:slots(image)) {
            const auto n=reg-ZYDIS_REGISTER_RAX;
            if (!((bases|targets)&copies[n])) continue;
            if (!(bases&(1u<<n)) && (!calls || code.ops.size()>snapshot_limit)) continue;
            if (image.sysv_abi() ? (image.has_entry() && entry==image.pe.entry_rva) :
                image.vectorcall_entry(entry)) return false;
            const auto extent=image.function_range(entry);
            return extent && extent->first==entry && extent->second==code.bound;
        }
        return false;
    }
};

// Provisional facts are overwritten when a loop or another predecessor
// changes the input. Publish only after the work list reaches a fixed point.
void track_object(FunctionOp &op,const Copies &state) {
    const auto &ins=op.ins;
    if (!ins.operand_count_visible || ins.operand_count_visible>2) return;
    const auto m=ins.mnemonic;
    const bool reads=(m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) &&
        op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &v=op.ops[i];
        Reg r;
        if (reads && v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.size==64 &&
            (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
            r=v.reg.value;
        else if (m==ZYDIS_MNEMONIC_LEA && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                 v.mem.type==ZYDIS_MEMOP_TYPE_AGEN && ins.address_width==64 &&
                 op.ops[0].size==64 && v.mem.index==ZYDIS_REGISTER_NONE)
            r=v.mem.base;
        else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                 ins.address_width==64 && v.mem.index==ZYDIS_REGISTER_NONE &&
                 (v.mem.segment==ZYDIS_REGISTER_DS || v.mem.segment==ZYDIS_REGISTER_SS) &&
                 v.size && v.size<=64 && !(v.size%8) &&
                 (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                  m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST ||
                  m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_IMUL ||
                  m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
                  m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR))
            r=v.mem.base;
        else continue;
        if (r<ZYDIS_REGISTER_RAX || r>ZYDIS_REGISTER_R15) continue;
        const auto copy=state.regs[r-ZYDIS_REGISTER_RAX];
        op.object_inputs[i]=(copy&Copies::narrow) ? 0 : copy;
    }
}

using PassedBases=std::array<unsigned,7>;
void finalize_objects(FunctionCode &code,bool complete,const PassedBases &passed={}) {
    struct Object { unsigned bases=0; std::int64_t first=0; bool distinct=false; };
    std::array<Object,7> objects{};
    if (complete) for (const auto &[ip,op]:code.ops) for (unsigned i=0;i<2;++i) {
        const auto n=op.object_inputs[i]&Copies::slot;
        // An address computation is not itself evidence of a field.
        if (!n || op.ops[i].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA) continue;
        const auto &v=op.ops[i].mem;
        auto &object=objects[n];
        if (!object.bases) object.first=v.disp.value;
        object.distinct|=v.disp.value!=object.first;
        object.bases|=1u<<(v.base-ZYDIS_REGISTER_RAX);
    }
    for (auto &[ip,op]:code.ops) for (auto &copy:op.object_inputs) {
        if (!copy) continue;
        const auto &object=objects[copy&Copies::slot];
        // A saved base may be the only register used for the fields.
        // Require two real offsets and use of that same alias in
        // the argument setup or as the base of an indirect call.
        const auto multiple=object.bases&(object.bases-1);
        if (!object.distinct || (!multiple && !(passed[copy&Copies::slot]&object.bases))) copy=0;
        else {
            code.object_bases=true;
            if (copy&Copies::saved) code.saved_bases=true;
            copy&=Copies::slot;
        }
    }
}

// The caller's argument registers are volatile. Keep the physical
// writer only when every path into the call agrees on its identity.
// Even an identical-looking load at a different PC can read other data.
struct ArgumentWriters {
    std::array<U32,4> pcs{};
    unsigned candidates(bool) const { return 0; }
    void cross_call(unsigned) { pcs={}; }

    bool merge(const ArgumentWriters &other) {
        bool changed=false;
        for (unsigned i=0;i<pcs.size();++i) if (pcs[i] && pcs[i]!=other.pcs[i]) {
            pcs[i]=0;
            changed=true;
        }
        return changed;
    }

    void step(const Image &image,U32 ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        const auto kind=ins.meta.category;
        if (ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
            (kind!=ZYDIS_CATEGORY_COND_BR && kind!=ZYDIS_CATEGORY_UNCOND_BR &&
             fixed_width::literal_barrier(ins,image.pe.subsystem))) {
            pcs={};
            return;
        }
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto args=data_operands(image,ip,op,all);
        if (!args.data()) {
            pcs={};
            return;
        }
        for (const auto &v:args) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(v.reg.value);
            if (id==4) {
                pcs={};
                return;
            }
            for (unsigned i=0;i<std::size(win);++i) if (id==gpr_number(win[i])) {
                pcs[i]=&v==args.data() && physical_input_expression(op) ? ip : 0;
                break;
            }
        }
    }
};

// Addresses relative to the current RSP. Use displacement + 1 so
// that a prologue may save RSP in RBP before the allocation. Zero
// remains the lattice's unknown value. Stack adjustments invalidate
// copies except for a verified rebasing of that frame pointer.
struct FrameCopies : RegisterSources<U32,1u<<31> {
    static U32 decode(U32 value) {
        return (value&~saved)>1 ? value-1 : 0;
    }

    bool merge(const FrameCopies &other) {
        bool changed=false;
        for (unsigned i=0;i<regs.size();++i) {
            const auto a=regs[i],b=other.regs[i];
            regs[i]=((a^b)&~saved) ? 0 : a|b;
            changed|=regs[i]!=a;
        }
        return changed;
    }
    void step(const Image &image,U32 ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        if (register_copy(op)) {
            const auto &dst=op.ops[0],&src=op.ops[1];
            regs[gpr_number(dst.reg.value)]=dst.size==64 && !op.names ? regs[gpr_number(src.reg.value)] : 0;
            return;
        }
        if (ins.operand_count_visible==2 && !op.names && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto &src=op.ops[1];
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].reg.value==ZYDIS_REGISTER_RBP &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_RSP) {
                regs[5]=1;
                return;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_SUB && op.ops[0].reg.value==ZYDIS_REGISTER_RSP &&
                src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && regs[5]==1 && src.imm.value.u<INT32_MAX) {
                regs={};
                regs[5]=static_cast<U32>(src.imm.value.u)+1;
                return;
            }
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 && ins.address_width==64 &&
            ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !op.names &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64 &&
            op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ops[1].mem.index==ZYDIS_REGISTER_NONE) {
            const auto &src=op.ops[1].mem;
            const auto to=gpr_number(op.ops[0].reg.value),from=gpr_number(src.base);
            if (to>=0 && to!=4 && from>=0) {
                const auto prior=from==4 ? 1u : regs[from];
                const auto offset=std::int64_t(prior&~saved)+src.disp.value;
                regs[to]=prior && offset>0 && offset<=INT32_MAX ?
                    static_cast<U32>(offset)|(prior&saved) : 0;
                return;
            }
        }
        if (ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            ins.meta.category==ZYDIS_CATEGORY_SYSTEM || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
            ins.mnemonic==ZYDIS_MNEMONIC_PUSH || ins.mnemonic==ZYDIS_MNEMONIC_POP) {
            regs={};
            return;
        }
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,ip,op,all);
        if (!operands.data()) {
            regs={};
            return;
        }
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto r=gpr_number(v.reg.value);
            if (r==4) {
                regs={};
                return;
            }
            if (r>=0) regs[r]=0;
        }
    }
};

template<class State> struct TransferPoint {
    State before;
    unsigned preserved=0;
    U32 call=UINT32_MAX;
    bool reached=false;
};

using CopyPoint=TransferPoint<Copies>;

// Snapshot rendering and individual call queries use the same join,
// implicit writes and callee-preservation rules. Results are usable
// only once the worklist, including back edges, has converged.
template<class State=Copies,class Code,class Locate,class Observe,class Preserve>
bool propagate_copies(const Image &image,Code &code,U32 last,unsigned budget,
                      Locate locate,Observe observe,Preserve preserve,State start={}) {
    if constexpr (std::is_same_v<State,Copies>) {
        const auto args=slots(image);
        for (unsigned i=0;i<args.size();++i) start.regs[args[i]-ZYDIS_REGISTER_RAX]=i+1;
    }
    using Iter=decltype(code.ops.begin());
    std::vector<std::pair<Iter,State>> work{{code.ops.begin(),start}};
    while (!work.empty()) {
        auto [it,state]=work.back();
        work.pop_back();
        for (;;) {
            if (!budget) return false;
            --budget;
            auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (!code.back_edge && ip>last) break;
            const auto kind=ins.meta.category;
            bool first=false;
            TransferPoint<State> *merged=nullptr;
            if (op.incoming || kind==ZYDIS_CATEGORY_CALL) {
                auto &point=locate(ip,op);
                merged=&point;
                if (kind==ZYDIS_CATEGORY_CALL) point.call=ip;
                first=!point.reached;
                if (first) {
                    point.reached=true;
                    point.before=state;
                } else {
                    if (!point.before.merge(state)) break;
                    state=point.before;
                }
            }
            if (kind==ZYDIS_CATEGORY_CALL) {
                if (op.no_return || (!code.back_edge && ip>=last)) break;
                auto &call=*merged;
                if (first) {
                    const auto live=state.candidates(image.sysv_abi());
                    call.preserved=preserve(ip,op,live);
                }
                state.cross_call(call.preserved);
            } else {
                if (op.no_return || terminal_instruction(ins,image.pe.subsystem)) break;
                observe(ip,op,state);
                state.step(image,ip,op);
                if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!op.direct) {
                        const auto table=code.switches.find(ip);
                        if (kind!=ZYDIS_CATEGORY_UNCOND_BR || table==code.switches.end()) return false;
                        const auto &arms=table->second;
                        if (arms.possible() || arms.prefix || arms.roots_only || !arms.other_local.empty() ||
                            arms.targets.empty() || arms.distinct_targets+work.size()>budget) return false;
                        bool joined=true;
                        arms.each_transfer([&](auto target,unsigned) {
                            const auto edge=code.ops.find(target);
                            if (edge==code.ops.end() || !edge->second.incoming || work.size()>=budget) joined=false;
                            else work.emplace_back(edge,state);
                        });
                        if (!joined) return false;
                    } else if (op.destination) {
                        if (!op.destination->incoming) return false;
                        work.emplace_back(code.ops.find(*op.direct),state);
                    }
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) break;
        }
    }
    return true;
}

void remember_origins(const Image &image,FunctionBody &body,std::span<const CopyPoint> points,U32 last) {
    const auto args=slots(image);
    const bool low_copies=!image.sysv_abi();
    for (const auto &point:points) {
        if (point.call==UINT32_MAX || point.call<=body.origins_through || point.call>last) continue;
        FunctionBody::CallOrigins item{point.call};
        bool any=false;
        for (unsigned i=0;i<args.size();++i) {
            const auto value=point.before.regs[args[i]-ZYDIS_REGISTER_RAX];
            if (!value || (!low_copies && (value&Copies::narrow))) continue;
            item.inputs[i]=value;
            any=true;
        }
        if (any) body.call_origins.push_back(item);
    }
    body.origins_through=last;
}

// Track copies for untyped register snapshots and object accesses. A
// changed join must be propagated again, including through loop back edges.
// Do not publish provisional states if the small local budget is exhausted.
void entry_copies(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry,U32 last,bool objects,
                  std::span<const std::size_t> pending) {
    if (code.ops.empty() || code.ops.size()>(objects ? 1536u : snapshot_limit) || !code.partial.empty() ||
        code.ops.begin()->first!=entry || !code.jumps.empty() || !code.switches.empty()) return;
    // A local CALL can enter the setup again with other registers, even
    // when it follows the last snapshot and there is no backward jump.
    std::uint16_t count=0;
    objects=objects && code.ops.size()>=4 && !code.ops.begin()->second.incoming;
    ObjectInputs access;
    bool reusable=true;
    for (auto &[ip,op]:code.ops) {
        const auto kind=op.ins.meta.category;
        const bool call=kind==ZYDIS_CATEGORY_CALL;
        if (call && op.linked()) return;
        if (op.non_branch_entry || op.remote_label) reusable=false;
        if (objects) {
            if (kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSRET || kind==ZYDIS_CATEGORY_INTERRUPT ||
                kind==ZYDIS_CATEGORY_SYSTEM || kind==ZYDIS_CATEGORY_SGX || kind==ZYDIS_CATEGORY_UINTR ||
                kind==ZYDIS_CATEGORY_VTX || ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
                (!op.direct || *op.direct==entry))) objects=false;
            else access.observe(op);
        }
        if (call || op.incoming) op.flow_index=count++;
    }
    objects=objects && access.candidate(image,code,entry);
    if (!objects && (!last || code.ops.size()>snapshot_limit)) return;
    if (objects) last=code.ops.rbegin()->first;
    const auto args=slots(image);
    std::vector<CopyPoint> points(count);
    const auto budget=768u+(objects ? 2*static_cast<unsigned>(code.ops.size()) : 0u);
    unsigned probes=16;
    const auto keep=[&](U32 ip,const FunctionOp &op,unsigned live) {
        const auto preserved=preserved_call_registers(image,ip,op,live,probes);
        // A focused query can check ordinary import slots too. Do
        // not widen the register proofs used to fold the whole body.
        if (preserved!=live) reusable=false;
        return preserved;
    };
    if (!propagate_copies(image,code,last,budget,
            [&](U32,const FunctionOp &op) -> CopyPoint & { return points[op.flow_index]; },
            [&](U32,FunctionOp &op,const Copies &state) { if (objects) track_object(op,state); },keep)) {
        if (objects) finalize_objects(code,false);
        return;
    }
    if (reusable) remember_origins(image,body,points,last);
    PassedBases passed{};
    // Read the target before applying the call's effects. A register
    // callback identifies only its exact entry value. An indirect memory
    // operand still performs its own read, at the original call site.
    if (objects && access.targets) for (auto &[ip,op]:code.ops) {
        const auto source=indirect_source(op);
        if (source==ZYDIS_REGISTER_NONE) continue;
        const auto &call=points[op.flow_index];
        if (!call.reached) continue;
        const auto copy=call.before.regs[source-ZYDIS_REGISTER_RAX];
        const auto n=copy&Copies::slot;
        if (!n || (copy&Copies::narrow)) continue;
        const auto initial=args[n-1];
        if (op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            op.object_inputs[0]=copy;
            if (source!=initial) passed[n]|=bit(source);
        } else if (source!=initial) {
            auto &names=code.operand_names[ip];
            names.inputs[0]=std::string("entry.")+ZydisRegisterGetString(initial);
            op.names=&names;
            if (copy&Copies::saved) code.saved_bases=true;
        }
    }
    for (auto &row:body.rows) {
        if (row.kind!=BodyRowKind::CallSetup || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL) continue;
        auto setup=code.ops.find(row.rva);
        const auto &call=points[row.op->flow_index];
        if (!call.reached) continue;
        for (unsigned i=0;i<row.count;++i,++setup) {
            const auto &op=setup->second;
            if (const auto n=op.object_inputs[1]&Copies::slot) {
                const auto &v=op.ops[1];
                const auto base=v.type==ZYDIS_OPERAND_TYPE_REGISTER ? v.reg.value : v.mem.base;
                if (base!=args[n-1]) passed[n]|=bit(base);
            }
            if (!register_copy(op) || op.names || op.ops[0].reg.value==op.ops[1].reg.value) continue;
            const auto copy=call.before.regs[full(op.ops[0].reg.value)-ZYDIS_REGISTER_RAX];
            const auto index=copy&Copies::slot;
            if (!index || ((copy&Copies::narrow) && op.ops[0].size==64) ||
                args[index-1]==full(op.ops[1].reg.value)) continue;
            row.entry_inputs|=index<<(3*i);
            if (copy&Copies::saved) row.saved_input=true;
        }
    }
    if (objects) finalize_objects(code,true,passed);
    // A pending copy is immediately before a plain snapshot. setup()
    // excludes later reads or writes of its destination, so that slot
    // at the call still holds the value copied by the first instruction.
    for (auto i:pending) {
        auto &row=body.rows[i],&prev=body.rows[i-1];
        const auto &call=points[row.op->flow_index];
        if (!call.reached || row.count>=7) continue;
        const auto &dst=prev.op->ops[0];
        const auto copy=call.before.regs[full(dst.reg.value)-ZYDIS_REGISTER_RAX];
        const auto origin=copy&Copies::slot;
        if (!origin || ((copy&Copies::narrow) && dst.size==64)) continue;
        row.rva=prev.rva;
        ++row.count;
        if (row.preview_input) ++row.preview_input;
        row.entry_inputs=(row.entry_inputs<<3)|origin;
        if (copy&Copies::saved) row.saved_input=true;
        prev.count=0;
    }
    if (!pending.empty()) std::erase_if(body.rows,[](const BodyRow &r) {
        return !r.count && r.kind==BodyRowKind::Statement;
    });
}

using Widths=std::array<unsigned,6>;
struct Signature {
    std::string name;
    Widths widths{};
    unsigned count=0,result_bits=0,narrow=0;
    bool linked_cpp=false,unnamed=false;
    DebugTypes::EntryEvidence evidence=DebugTypes::EntryEvidence::Unavailable;
};

// A same-name clone may have specialized its ABI. Match the declared
// inputs against actual reads before their first writes in the callee.
struct ArgumentReads {
    unsigned seen=0,defined=0,byte_slots=0,word_slots=0,consumed=0;
    bool certain=true,strict=false,returned=false;

    // Stop at a transfer. A positive result is the displacement of a
    // forward Jcc from the start of the remaining bytes.
    unsigned inspect(const Image &image,std::span<const std::uint8_t> &bytes,unsigned possible,
                     unsigned limit,bool *more=nullptr) {
        for (unsigned n=0;n<limit && !bytes.empty();++n) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
            if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,ops))) {
                certain=false;
                return 0;
            }
            bytes=bytes.subspan(ins.length);
            const auto kind=ins.meta.category;
            if (kind==ZYDIS_CATEGORY_COND_BR) {
                if (visible_data(ins) && ins.operand_count_visible==1 &&
                    ops[0].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && ops[0].imm.is_relative &&
                    ops[0].imm.value.s>0 && ops[0].imm.value.u<bytes.size())
                    return static_cast<unsigned>(ops[0].imm.value.u);
                if (!visible_data(ins)) certain=false;
                return 0;
            }
            if (kind==ZYDIS_CATEGORY_RET) {
                returned=ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible;
                return 0;
            }
            if (kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                if (ins.operand_count_visible!=1 || (inputs(ops[0])&possible&~defined)) certain=false;
                return 0;
            }
            if (kind==ZYDIS_CATEGORY_INTERRUPT || kind==ZYDIS_CATEGORY_SYSCALL ||
                kind==ZYDIS_CATEGORY_SYSRET || terminal_instruction(ins,image.pe.subsystem)) {
                certain=false;
                return 0;
            }
            if (kind==ZYDIS_CATEGORY_SYSTEM || kind==ZYDIS_CATEGORY_SGX || kind==ZYDIS_CATEGORY_UINTR ||
                kind==ZYDIS_CATEGORY_VTX) certain=false;
            if (address_hint(ins)) continue;
            const bool clear=ins.operand_count_visible==2 &&
                (ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ops[0].reg.value==ops[1].reg.value;
            unsigned reads=0,writes=0;
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto address=inputs(v);
                    if (address&(strict ? possible : (byte_slots|word_slots))&~defined) certain=false;
                    if (strict && i<ins.operand_count_visible && ins.mnemonic!=ZYDIS_MNEMONIC_LEA) certain=false;
                    reads|=address;
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto r=bit(v.reg.value);
                    if (strict && i<ins.operand_count_visible && !r) certain=false;
                    if (!clear && (v.actions&ZYDIS_OPERAND_ACTION_READ)) {
                        if ((r&(byte_slots|word_slots)&~defined) &&
                            (!low_register(v) || v.size!=(r&byte_slots ? 8 : 16))) certain=false;
                        if (strict && (r&possible&~(byte_slots|word_slots|defined)) && v.size!=32) certain=false;
                        reads|=r;
                    }
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) writes|=r;
                    // A partial or conditional write cannot establish a
                    // fresh full register across a second basic block.
                    if ((r&possible&~defined) && ((v.actions&ZYDIS_OPERAND_ACTION_CONDREAD) ||
                        (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                        ((v.actions&ZYDIS_OPERAND_ACTION_WRITE) && v.size<32))) certain=false;
                }
            }
            seen|=reads&possible&~defined;
            consumed|=reads&possible&~(defined|writes);
            defined|=writes;
        }
        if (more) *more=!bytes.empty();
        return 0;
    }
};

bool consumes(const Image &image,U32 target,unsigned need,unsigned possible,bool automatic,
              ArgumentReads prefix) {
    auto bytes=image.at(target,true);
    const auto range=image.function_range(target);
    if (range) {
        if (range->first!=target || range->second<=target) return false;
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),range->second-target));
    } else {
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),image.inferred_length(target,240)));
    }
    const bool narrow=prefix.byte_slots || prefix.word_slots;
    if (narrow && !range) return false;
    bool more=false;
    auto skip=prefix.inspect(image,bytes,possible,16,&more);
    if (prefix.strict && !prefix.returned) return false;
    if (prefix.seen==need) return !narrow || prefix.certain;
    // Extend only a verified automatic declaration at a known entry.
    // User declarations and inferred extents keep the straight-line check.
    if (!automatic || !range || !prefix.certain || (prefix.seen&~need)) return false;
    if (more) {
        skip=prefix.inspect(image,bytes,possible,8);
        if (!prefix.certain || (prefix.seen&~need)) return false;
        if (prefix.seen==need) return true;
    }
    if (!skip) return false;
    // A guard may precede the last input read. Inspect the two immediate
    // successors separately. One arm must account for every slot by
    // itself. A read of an extra slot on either arm rejects the match.
    auto fall=bytes.first(skip),taken=bytes.subspan(skip);
    auto other=prefix;
    prefix.inspect(image,fall,possible,8);
    other.inspect(image,taken,possible,8);
    return prefix.certain && other.certain && !((prefix.seen|other.seen)&~need) &&
           (prefix.seen==need || other.seen==need);
}

bool target_name(const Image &image,U32 target,const Project *info,const Project *automatic,Signature &result) {
    const bool pdb=automatic && automatic->from_pdb();
    result.name=image.display_name(target,automatic ? 256 : 96);
    if (automatic && automatic->linkage()) {
        // The automatic signature belongs to this exact entry. Reject a
        // missing or ambiguous symbol, clone suffix, or user label.
        if (result.name.empty() || result.name!=*automatic->linkage() ||
            (image.project && !image.project->label(target).empty()))
            return false;
        result.name=info->label(target);
        result.linked_cpp=true;
    } else if (result.name.empty()) {
        result.unnamed=true;
        if (pdb && !image.export_aliases(target).empty()) return false;
        result.name=info->label(target);
    } else if (result.name!=info->label(target)) {
        std::string_view alias=result.name;
        if (alias.starts_with("sym:")) alias.remove_prefix(4);
        else if (alias.starts_with("export:")) alias.remove_prefix(7);
        if (alias!=info->label(target)) {
            if (!pdb || !image.pdb ||
                (image.project && !image.project->label(target).empty()) ||
                !image.pdb->matches_public(image,target,alias,info->label(target))) return false;
            result.name=info->label(target);
            result.linked_cpp=true;
        }
    }
    return true;
}

bool callable(const Image &image,U32 target) {
    return !image.at(target,true).empty() && (image.sysv_abi() || !image.vectorcall_entry(target)) &&
           !image.go_code(target) && import_thunk_name(image,target).empty();
}

Signature signature(const Image &image,U32 target,std::unique_ptr<Project> *result_layout=nullptr) {
    if (!callable(image,target)) return {};
    const Project *info=image.project.get();
    std::unique_ptr<Project> automatic;
    Signature result;
    const auto rejected=[&] {
        Signature failure;
        failure.evidence=result.evidence;
        return failure;
    };
    if (!info || !info->typed(target)) {
        automatic=Project::automatic(image,target,nullptr,true,&result.evidence);
        if (!automatic) return rejected();
        info=automatic.get();
    }
    ArgumentReads reads;
    const auto args=slots(image);
    for (unsigned i=0;i<=args.size();++i) {
        const unsigned w=info->parameter(target,i).bits;
        if (!w) break;
        if (i>=args.size()) return rejected();
        if (w!=32 && w!=64) {
            if (!automatic || result_layout || image.project || (w!=8 && w!=16)) return rejected();
            (w==8 ? reads.byte_slots : reads.word_slots)|=bit(args[i]);
            result.narrow|=bit(args[i]);
        }
        result.widths[i]=w;
        ++result.count;
    }
    if (!target_name(image,target,info,automatic.get(),result)) return rejected();
    unsigned required=0,possible=0;
    for (auto r:slots(image)) possible|=bit(r);
    for (auto r:slots(image).first(result.count)) required|=bit(r);
    if (!required || !consumes(image,target,required,possible,automatic && !result_layout,reads)) return rejected();
    result.result_bits=info->return_width(target);
    if (result_layout && result.result_bits==64) *result_layout=std::move(automatic);
    return result;
}

// A project can describe an exact low-register input, but a declaration
// alone cannot turn a partial write into a typed call. Keep the physical
// assignment (including any extension), not a cast guessed from its type.
// Require a complete straight-line callee and only intact 32-bit forwards
// for any other arguments. Do not change ordinary signature/cache budgets.
bool projected_input(const Image &image,FunctionCode &code,U32 entry,const BodyRow &row,
                     const BodyRow &call,unsigned possible,unsigned &probes) {
    const auto &op=*row.op;
    if (call.op->no_return || call.op->ins.length!=5 ||
        !call.op->ins.raw.imm[0].is_relative || row.kind!=BodyRowKind::Statement ||
        row.count!=1 || op.incoming || code.inferred || code.windowed || !code.bound || !code.partial.empty() ||
        !code.jumps.empty() || !code.switches.empty() || code.ops.begin()->first!=entry) return false;
    const U32 target=*call.op->direct;
    const auto &info=*image.project;
    if (!info.typed(target) || info.return_width(target)!=32 ||
        (target>=entry && target<*code.bound)) return false;
    const auto &dst=op.ops[0],&src=op.ops[1];
    const auto regs=slots(image);
    const auto pos=std::find(regs.begin(),regs.end(),full(dst.reg.value));
    if (pos==regs.end()) return false;
    const unsigned w=info.parameter(target,static_cast<unsigned>(pos-regs.begin())).bits;
    if (w!=8 && w!=16) return false;
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
        if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if ((dst.size!=w && dst.size!=32) || src.imm.value.u>=(1u<<(w-1))) return false;
        } else if (dst.size!=w || !low_register(src)) return false;
    } else if ((op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX && op.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX) ||
               dst.size!=32 || !low_register(src) || src.size!=w) return false;

    --probes;
    if ((!image.sysv_abi() && (!windows_user_subsystem(image.pe.subsystem) || image.vectorcall_entry(entry))) ||
        image.go_code(entry) || !callable(image,target)) return false;
    const auto source=image.runtime_piece(entry),extent=image.runtime_piece(target);
    if (!source || source->entry!=entry || source->begin!=entry || source->end!=*code.bound ||
        !extent || extent->begin!=target || extent->entry!=target ||
        (target<entry && extent->end>entry)) return false;
    // For a declaration on the assignment itself require unique image
    // symbols, not an arbitrary alias or a label inside either range.
    if (row.rva==entry && info.typed(entry)) {
        if (!image.is_elf() || image.export_label(entry)!=info.label(entry) ||
            image.export_label(target)!=info.label(target)) return false;
        const auto &symbols=image.symbols->load(image);
        if (symbols.limited() || symbols.function(entry)!=std::pair{entry,*code.bound} ||
            symbols.function(target)!=std::pair{target,extent->end}) return false;
    }
    // A competing debug signature may not contradict the physical shape.
    auto debug=Project::automatic(image,target,nullptr,false);
    if (!debug && ((image.debug && image.debug->available()) ||
                    (image.pdb && image.pdb->available()))) return false;
    if (debug && (debug->linkage() || debug->label(target)!=info.label(target) ||
                  debug->return_width(target)!=32)) return false;
    const auto existing=code.known_calls.find(call.rva);
    const auto *caller=code.automatic_types ? code.automatic_types.get() : &info;
    unsigned count=0,required=0;
    ArgumentReads reads;
    reads.strict=true;
    for (;count<=regs.size();++count) {
        const unsigned width=info.parameter(target,count).bits;
        if (debug && debug->parameter(target,count).bits!=width) return false;
        if (!width) break;
        if (count>=regs.size()) return false;
        const auto slot=bit(regs[count]);
        if (regs[count]==*pos) (w==8 ? reads.byte_slots : reads.word_slots)=slot;
        else {
            if (width!=32 || existing==code.known_calls.end()) return false;
            const auto n=existing->second.forwarded[count];
            if (!n || caller->parameter(entry,n-1).bits!=32) return false;
        }
        required|=slot;
    }
    if (count>1 && debug && !code.automatic_types) {
        // Do not forward a name disputed by the caller's debug metadata.
        const auto origin=Project::automatic(image,entry,nullptr,false);
        if (!origin || origin->label(entry)!=info.label(entry)) return false;
        for (unsigned i=0;i<count;++i) if (regs[i]!=*pos) {
            const unsigned n=existing->second.forwarded[i]-1;
            const auto parameter=origin->parameter(entry,n);
            if (parameter.bits!=32 || parameter.name!=caller->parameter(entry,n).name) return false;
        }
    }
    if (!consumes(image,target,required,possible,false,reads)) return false;
    auto &site=code.known_calls[call.rva];
    site.name=info.label(target);
    site.count=count;
    site.result_bits=32;
    return true;
}

struct KnownCalls {
    const Image &image;
    FunctionCode &code;
    const bool scalar_result;
    std::map<U32,Signature> cache;
    unsigned checks=64,targets=12,narrow_checks=16;
    void bind(std::span<const BodyRow> assigned,const BodyRow &call,const Widths *prepared=nullptr) {
        if (!call.op->direct || call.op->no_return) return;
        const bool untyped=!code.automatic_types && !image.project;
        if (untyped && assigned.empty() && !prepared) return;
        const auto target=*call.op->direct;
        auto known=cache.find(target);
        if (known==cache.end()) {
            if (cache.size()>=targets) return;
            known=cache.emplace(target,signature(image,target)).first;
        }
        const auto &sig=known->second;
        auto &remaining=sig.narrow ? narrow_checks : checks;
        if (sig.name.empty() || sig.count<assigned.size() || remaining<sig.count) return;
        // Without a caller prototype require a visible assignment to
        // every physical slot. No forwarded or implicit arguments.
        if (untyped && sig.count!=assigned.size() && !prepared) return;
        if (prepared && sig.widths!=*prepared) return;
        if (assigned.empty()) {
            if (sig.narrow) return;
            if (!prepared) {
                // A plain CALL may also have a surviving exact-width input.
                const auto &site=code.known_calls.at(call.rva);
                const auto *caller=code.automatic_types ? code.automatic_types.get() : image.project.get();
                bool matched=false;
                for (unsigned i=0;i<sig.count;++i) if (auto n=site.forwarded[i])
                    matched|=caller->parameter(site.caller,n-1).bits==sig.widths[i];
                if (!matched) return;
            }
            checks-=sig.count;
        }
        const auto args=slots(image).first(sig.count);
        unsigned missing=sig.narrow;
        for (const auto &row:assigned) {
            const auto &op=*row.op;
            const auto it=std::find(args.begin(),args.end(),full(op.ops[0].reg.value));
            if (it==args.end()) return;
            const auto width=sig.widths[it-args.begin()];
            if (width<32) {
                // Every narrow slot needs a visible, compatible assignment.
                // A physical MOVSX/MOVZX states the actual extension. Never
                // invent one from the prototype or project an unassigned slot.
                const auto m=op.ins.mnemonic;
                const auto &src=op.ops[1];
                const bool literal=m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                                   src.imm.value.u<(1u<<(width-1));
                const bool extend=(m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX) && src.size==width;
                if (row.kind!=BodyRowKind::Statement || (op.ops[0].size!=width &&
                    (op.ops[0].size<32 || (!literal && !extend && !zero(op))))) return;
                missing&=~bit(*it);
                continue;
            }
            // MOV r32,imm32 clears the upper half. Accept a nonnegative
            // constant only for an automatic target prototype. Keep a
            // user-declared width mismatch visible in its snapshot.
            const bool immediate=op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==32 &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.value.u<=INT32_MAX &&
                (!image.project || !image.project->typed(target));
            if (op.ops[0].size!=width && !(width==64 && (zero(op) || immediate))) return;
        }
        if (missing) return;
        // A direct callee may preserve temporary registers even when the ABI
        // permits a clobber. Keep the assignment unless all continuations
        // lose this particular value before reading it.
        unsigned omit=0;
        for (const auto &row:assigned) {
            --remaining;
            const auto reg=row.op->ops[0].reg.value;
            // A later instruction in the callee may still use the upper
            // half. Preserve the real register write and its ordering.
            if (sig.narrow&bit(reg)) continue;
            if (dead_from(image,code,call.rva+call.op->ins.length,reg,scalar_result)) omit|=bit(reg);
        }
        // Keep every observable assignment and memory acquisition in order.
        // A conventional invocation orders arguments by slot, so decline it
        // if doing so would reverse two of those operations.
        unsigned ordered=0,wide=0;
        for (const auto &row:assigned) {
            const auto &op=*row.op;
            const auto reg=full(op.ops[0].reg.value);
            const auto &first=row.kind==BodyRowKind::Update ? code.ops.find(row.rva)->second : op;
            if ((omit&bit(reg)) &&
                (first.ins.mnemonic==ZYDIS_MNEMONIC_LEA || first.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY)) continue;
            const auto index=static_cast<unsigned>(std::find(args.begin(),args.end(),reg)-args.begin());
            if (ordered>index) return;
            ordered=index+1;
        }
        for (unsigned i=0;i<sig.count;++i) if (sig.widths[i]==64) wide|=1u<<i;
        auto &site=code.known_calls[call.rva];
        site.name=sig.name;
        site.show_target=sig.linked_cpp || ((untyped || assigned.empty()) && sig.unnamed);
        site.omit=omit;
        site.count=sig.count;
        site.wide=wide;
        site.result_bits=static_cast<std::uint8_t>(sig.result_bits);
    }
};

// A store or an unrelated assignment can separate arguments from their
// call. Keep all instructions in place. Only report exact register widths
// written in a short contiguous suffix of ordinary statements.
Widths prepared_inputs(const Image &image,const BodyRow &call,std::span<const BodyRow> rows) {
    const auto args=slots(image);
    Widths widths{};
    U32 ip=call.rva;
    unsigned left=6;
    for (auto it=rows.rbegin();it!=rows.rend() && left;--left,++it) {
        const auto &row=*it;
        if (row.kind!=BodyRowKind::Statement || row.region!=RegionForm::None || row.count!=1 ||
            row.indented!=call.indented || row.rva+row.op->ins.length!=ip) break;
        const auto &op=*row.op;
        const auto m=op.ins.mnemonic;
        if (op.ins.operand_count_visible!=2) break;
        const auto &dst=op.ops[0];
        if (!(dst.type==ZYDIS_OPERAND_TYPE_REGISTER && zero(op)) && m!=ZYDIS_MNEMONIC_MOV &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
            m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_LEA) break;
        if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto reg=full(dst.reg.value);
            if (!bit(reg) || reg==ZYDIS_REGISTER_RSP) break;
            const auto pos=std::find(args.begin(),args.end(),reg);
            if (pos!=args.end()) {
                auto &width=widths[pos-args.begin()];
                if (width || ip==call.rva || dst.size<32) break;
                width=dst.size;
            }
        } else if (m!=ZYDIS_MNEMONIC_MOV || dst.type!=ZYDIS_OPERAND_TYPE_MEMORY) break;
        if (op.incoming) break;
        ip=row.rva;
    }
    return widths;
}

// A local call can re-enter a block with different arguments. Do not
// use a provisional join or an interior start to name a forwarded value.
void forward_calls(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry,KnownCalls &known,
                   KnownCalls &fresh,bool debug_targets) {
    const bool observe=debug_targets || (code.automatic_types && !image.project && !code.inferred &&
                                        (image.sysv_abi() || !image.vectorcall_entry(entry)));
    if (!code.bound || (!observe && code.known_calls.empty()) || !code.partial.empty() ||
        !code.switches.empty() || !code.jumps.empty() || code.ops.begin()->first!=entry) return;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL &&
            (op.destination || (op.direct && *op.direct>=entry && *op.direct<*code.bound))) return;
    }
    for (std::size_t i=0;i<body.rows.size();++i) {
        auto &row=body.rows[i];
        if (row.region!=RegionForm::None ||
            (row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::ShortAssembly)) continue;
        const auto &op=*row.op;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL || !op.direct || op.incoming ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || *op.direct==row.rva+op.ins.length ||
            (image.project && (!image.project->comment(row.rva).empty() || !image.project->label(row.rva).empty())))
            continue;
        const auto site=code.known_calls.find(row.rva);
        if (site!=code.known_calls.end()) {
            if (site->second.count) continue;
            known.bind({},row);
            if (site->second.count) row.kind=BodyRowKind::ForwardCall;
        } else if (observe && fresh.checks && i>=2 && !op.no_return && !op.linked() &&
                   op.ins.length==5 && op.ins.raw.imm[0].is_relative) {
            if (i+1<body.rows.size() && (body.rows[i+1].conditional() || result_copy(body.rows[i+1]))) continue;
            const auto widths=prepared_inputs(image,row,std::span(body.rows).first(i));
            if (!widths[0]) continue;
            fresh.bind({},row,&widths);
            if (code.known_calls.contains(row.rva)) row.kind=BodyRowKind::ForwardCall;
        }
    }
}

constexpr unsigned preparation_budget=24;
constexpr unsigned branch_preparation_budget=64;
constexpr unsigned observed_site_limit=256;

// Collect values while proving that each stack slot has a reaching
// store on every path. A store proves the slot even if the paths
// disagree on its value or its source register is no longer live.
struct PreparedArguments {
    using Value=FunctionCode::KnownCall::PreparedValue;
    using Values=FunctionCode::KnownCall::PreparedValues;
    const WinStackWidths &widths;
    Values values{};
    std::array<Reg,WinStackWidths{}.size()> fallback{};
    WinStackWidths store_bits{};
    std::array<U32,WinStackWidths{}.size()> stores{};
    unsigned seen=0;

    explicit PreparedArguments(const WinStackWidths &stack):widths(stack) {}

    void record(unsigned i,Value value,Reg stored=ZYDIS_REGISTER_NONE,std::uint8_t written=0) {
        const unsigned flag=1u<<i;
        // A register may have been replaced after it was stored. Keep
        // proof of the store itself even when its source is no longer
        // live. All incoming paths must agree on the physical width.
        if (i<store_bits.size()) {
            if (!(seen&flag)) store_bits[i]=written;
            else if (store_bits[i]!=written) store_bits[i]=0;
        }
        if (!(seen&flag)) values[i]=value;
        else if (values[i]!=value) {
            // A join can prove the bytes consumed by the callee while
            // disagreeing about the wider value written by the caller.
            auto &old=values[i];
            if (i<widths.size() && widths[i] && old.kind==Value::Number && value.kind==Value::Number) {
                const auto low=number(old.value,widths[i]);
                old=low==number(value.value,widths[i]) ? low : Value{};
            } else old={};
        }
        // A copied value can differ at a join even when every path
        // leaves the same source register live from store to call.
        if (i<fallback.size()) {
            if (!(seen&flag)) fallback[i]=stored;
            else if (fallback[i]!=stored) fallback[i]=ZYDIS_REGISTER_NONE;
            if (values[i].kind==Value::Missing && fallback[i]!=ZYDIS_REGISTER_NONE) {
                const auto lane=xmm_id(fallback[i]);
                values[i]=lane<0 ? Value{Value::Register,static_cast<unsigned>(fallback[i])}
                                 : Value{Value::Vector,static_cast<unsigned>(lane)};
            }
        }
        seen|=flag;
    }
    static Value number(std::uint64_t value,unsigned bits,std::uint8_t written=0) {
        if (written) bits=written;
        if (bits<64) value&=(std::uint64_t{1}<<bits)-1;
        return {Value::Number,value,written};
    }
    static Value scalar(const Image &image,U32 ip,const FunctionOp &op,unsigned bits,const XmmWrite &effect) {
        const auto need=bits==32 ? 1u : 3u;
        if (op.names || !effect.known || effect.masked || effect.affected!=need ||
            (op.ops[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
        if (effect.zero==need) return {Value::Scalar,0};
        if (!xmm_load_copy(op.ins,op.ops) || op.ops[1].size!=bits ||
            xmm_scalar_result_bits(op.ins)!=bits) return {};
        const auto source=xref::static_address(image,ip,op.ins,op.ops[1]);
        if (source) if (const auto raw=image.fixed_float_bits(*source,bits))
            return {Value::Scalar,*raw};
        return {};
    }

    struct Path {
        unsigned changed_xmm=0;
        unsigned pending=0,vectors=0;
        std::array<std::uint16_t,std::tuple_size_v<Values>> source{};
        std::array<std::uint8_t,std::tuple_size_v<Values>> writes{};
        std::array<Reg,WinStackWidths{}.size()> stored{};

        // A copy can still name a register which is overwritten before
        // the call. Keep the current producer separate from the source
        // of the outgoing store, the only safe name for a fallback.
        void follow(unsigned slot,unsigned lane,unsigned bits) {
            source[slot]=static_cast<std::uint16_t>(lane);
            writes[slot]=static_cast<std::uint8_t>(bits);
            vectors|=1u<<slot;
            pending|=1u<<slot;
        }
        void floating(PreparedArguments &out,unsigned slot,const Image &image,U32 ip,
                      const FunctionOp &op,unsigned bits,const XmmWrite &effect) {
            const auto m=op.ins.mnemonic;
            if (!op.names && op.ins.operand_count_visible>=2 &&
                !(op.ops[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                (xmm_full_copy(op.ins) || m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                 m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
                 m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ) &&
                xmm_argument_write(op.ins,effect,bits,false)) {
                const unsigned last=op.ins.operand_count_visible-1;
                const auto &src=op.ops[last];
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && effect.inputs[last]==(bits==32 ? 1u : 3u)) {
                    const auto id=xmm_id(src.reg.value);
                    if (id>=0) return follow(slot,id,bits);
                }
            }
            commit(out,slot,scalar(image,ip,op,bits,effect));
        }

        void store(PreparedArguments &out,U32 ip,const FunctionOp &op,unsigned slot,unsigned width,
                   unsigned changed,bool hidden) {
            if (op.names || (op.ins.operand_count_visible!=2 && !stack_setcc(op.ins,op.ops[0])))
                return out.record(slot,{});
            // The reaching store supplies its width regardless of how
            // the target's argument layout was established.
            writes[slot]=static_cast<std::uint8_t>(op.ops[0].size);
            // Keep the store itself separate from the value proof. A
            // later rewrite, or disagreement on the earlier value, can
            // leave one unambiguous source at this instruction.
            auto &at=out.stores[slot];
            at=at && at!=ip ? UINT32_MAX : ip;
            if (op.ins.operand_count_visible==1)
                return out.record(slot,{},ZYDIS_REGISTER_NONE,writes[slot]);
            const auto &src=op.ops[1];
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                return out.record(slot,number(src.imm.value.u,width,writes[slot]),ZYDIS_REGISTER_NONE,writes[slot]);
            if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER) return out.record(slot,{});
            const auto reg=bit(src.reg.value);
            if (reg && (src.size>=32 || low_register(src))) {
                source[slot]=static_cast<std::uint16_t>(reg);
                pending|=1u<<slot;
                if (!hidden && !(reg&changed)) stored[slot]=full(src.reg.value);
                return;
            }
            const auto lane=xmm_id(src.reg.value);
            // The compact lane names describe scalar floats. A MOVQ
            // or a store of two packed floats does not establish one.
            const auto m=op.ins.mnemonic;
            const bool scalar=(width==32 && (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS)) ||
                (width==64 && (m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD));
            if (scalar && lane>=0) {
                follow(slot,lane,width);
                if (!hidden && !(changed_xmm&(1u<<lane))) stored[slot]=src.reg.value;
                return;
            }
            out.record(slot,{},ZYDIS_REGISTER_NONE,writes[slot]);
        }
        void commit(PreparedArguments &out,unsigned i,Value v={}) {
            out.record(i,v,i<stored.size() ? stored[i] : ZYDIS_REGISTER_NONE,writes[i]);
            pending&=~(1u<<i);
        }
        void finish(PreparedArguments &out) {
            while (pending) commit(out,std::countr_zero(pending));
        }
        void older_literals(PreparedArguments &out,const Image &image,const FunctionCode &code,U32 ip) {
            // Layout is settled. A long preparation may leave the source
            // before the scan's first instruction. Only ask for the exact
            // bits of a pending store, never a new pointer or input.
            for (auto mask=pending&~vectors;mask;mask&=mask-1) {
                const unsigned i=std::countr_zero(mask);
                const auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+std::countr_zero(source[i]));
                ZydisDecodedOperand src{};
                src.type=ZYDIS_OPERAND_TYPE_REGISTER;
                src.size=writes[i];
                src.reg.value=physical_register(reg,src.size);
                if (const auto value=register_literal(image,code,ip,src,true))
                    commit(out,i,number(*value,writes[i],writes[i]));
            }
        }
        void written(PreparedArguments &out,const WinStackWidths &widths,const Image &image,U32 ip,
                     const FunctionOp &op,unsigned j) {
            const auto &dst=op.ops[j];
            const auto lane=xmm_id(dst.reg.value);
            if (lane>=0) changed_xmm|=1u<<lane;
            if (!pending) return;
            for (auto mask=pending&vectors;lane>=0 && mask;mask&=mask-1) {
                const unsigned i=std::countr_zero(mask);
                if (source[i]!=lane) continue;
                if (j) commit(out,i);
                else floating(out,i,image,ip,op,writes[i],xmm_write(op.ins,op.ops,writes[i]==32 ? 1u : 3u));
            }
            const auto reg=bit(dst.reg.value);
            // A scratch register can hold a different value at the call.
            // Only a pure copy covering the whole store can move the
            // search to another register. Keep the fallback unchanged.
            for (auto mask=pending&~vectors;reg && mask;mask&=mask-1) {
                const unsigned i=std::countr_zero(mask);
                if (source[i]!=reg) continue;
                Value v{};
                if (!j && !op.names && op.ins.operand_count_visible==2 &&
                    !(dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    (dst.size>=32 || (dst.size>=widths[i] && low_register(dst)))) {
                    const auto &src=op.ops[1];
                    const auto full=dst.size==32 || dst.size>=writes[i] ? writes[i] : std::uint8_t{};
                    if (zero(op)) v=number(0,widths[i],full);
                    else if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                        v=number(dst.size==32 ? U32(src.imm.value.u) : src.imm.value.u,widths[i],full);
                    else if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.size==dst.size && dst.size>=32) {
                        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>=writes[i]) {
                            const auto from=bit(src.reg.value);
                            if (from && from!=bit(ZYDIS_REGISTER_RSP)) {
                                source[i]=static_cast<std::uint16_t>(from);
                                continue;
                            }
                        } else if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                            const auto addr=xref::static_address(image,ip,op.ins,src);
                            if (addr) if (const auto raw=image.fixed_word(*addr,src.size))
                                v=number(*raw,widths[i],full);
                        }
                    } else if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && dst.size==64 && widths[i]==64 &&
                             op.ins.address_width==64 && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                             src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
                             src.mem.disp.value>=0)
                        v={Value::Address,static_cast<std::uint64_t>(src.mem.disp.value)};
                }
                commit(out,i,v);
            }
        }
    };
};

bool call_fallthrough(const Image &image,const FunctionCode &code,decltype(FunctionCode::ops)::const_iterator pos) {
    if (pos==code.ops.begin()) return false;
    const auto &[ip,prior]=*std::prev(pos);
    return std::uint64_t(ip)+prior.ins.length==pos->first && !prior.as_flow(ip,image.pe.subsystem).stops();
}

struct Reload {
    unsigned bits=0;
    bool vector=false;
    Reg destination=ZYDIS_REGISTER_NONE;

    bool matches(const FunctionOp &op) const {
        if (!bits || op.ins.operand_count_visible!=2 || op.ops[0].size!=bits ||
            op.ops[0].actions!=ZYDIS_OPERAND_ACTION_WRITE ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto reg=op.ops[1].reg.value;
        if (vector) return reg>=ZYDIS_REGISTER_XMM0 && reg<=ZYDIS_REGISTER_XMM5 &&
            xmm_store_copy(op.ins,op.ops);
        return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && bit(reg) &&
            full(reg)!=ZYDIS_REGISTER_RSP && !win64_nonvolatile_gpr(full(reg));
    }
};

// Follow only the ordinary continuation of this call. A shared
// successor still executes the same load on this path. Don't infer
// its value for any other predecessor or cross a conditional edge.
Reload stack_reload(const Image &image,const FunctionCode &code,decltype(FunctionCode::ops)::const_iterator call,
                    std::int64_t offset,unsigned bits,Reg base=ZYDIS_REGISTER_RSP,bool strict=false) {
    auto it=std::next(call);
    bool jumped=false;
    for (unsigned n=0;n<6 && it!=code.ops.end();++n) {
        const auto &[ip,op]=*it;
        if ((!jumped && !call_fallthrough(image,code,it)) || op.remote_label || op.non_branch_entry) break;
        // A single-instruction conditional can be folded into its
        // guard for display. Its operands and CFG edges still belong
        // to the ordinary fall-through path.
        if (strict && (op.incoming || op.indirect_entry)) break;
        jumped=false;
        if (!strict && op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.direct && op.destination &&
            op.ins.raw.imm[0].is_relative && code.partial.empty()) {
            it=code.ops.find(*op.direct);
            jumped=true;
            continue;
        }
        if (op.as_flow(ip,image.pe.subsystem).flow!=Flow::Next) break;
        ++it;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        if (!visible_data(op.ins)) break;
        for (unsigned j=0;j<op.ins.operand_count_visible;++j) {
            const auto &v=op.ops[j];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if ((full(v.reg.value)==ZYDIS_REGISTER_RSP || full(v.reg.value)==base) &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    return {};
                continue;
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return {};
            if (!frame_slot(v,op.ins.address_width) || v.mem.base!=base ||
                v.mem.disp.value>=offset+bits/8 || v.mem.disp.value+v.size/8<=offset) continue;
            if (j!=1 || v.mem.disp.value!=offset || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                (v.size!=32 && v.size!=64 && v.size!=128)) return {};
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && bit(op.ops[0].reg.value) &&
                full(op.ops[0].reg.value)!=ZYDIS_REGISTER_RSP) return {v.size,false,op.ops[0].reg.value};
            if (xmm_load_copy(op.ins,op.ops)) return {v.size,true,op.ops[0].reg.value};
            return {};
        }
    }
    return {};
}

// A symbol may encode a slot the callee never reads. Require fresh
// preparation on every incoming path before using such a slot. This is
// separate from the callee's direct evidence of a physical register read.
class CallDefinitions {
    using Iter=decltype(FunctionCode::ops)::const_iterator;
    struct Edge { U32 to,from,count; };
    const Image &image;
    const FunctionCode &code;
    const U32 entry;
    FunctionBody *body;
    const CallWindow *window;
    std::vector<Edge> edges;
    bool indexed=false;
    unsigned total=1024,remaining=0,call_checks=16;
    unsigned join_work=128;
    unsigned peer_work=256;
    std::optional<CallPeers> entry_peers;
    std::optional<Image::StackAllocation> caller_frame;
    bool frame_checked=false;
    std::optional<Image::StackAllocation> extra_frame;
    std::optional<unsigned> private_slots;
    DirectLeafCache leaves;
    std::optional<std::vector<const FunctionOp *>> vector_saves;
    bool scalar_preserved(Iter at,unsigned id,bool &saved);
    int scalar_entry_slot(Iter at,unsigned bits) const;
    enum class Walk { Continue,Found,Unknown };
    template<bool Vector,class Step,class Incoming>
    bool sources_before(Iter start,Reg initial,Step step,Incoming incoming);

    bool prologue_save(const FunctionOp &op) {
        if (op.ins.operand_count_visible!=2 || op.ops[0].size!=128 ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.ops[1].reg.value<ZYDIS_REGISTER_XMM6 || op.ops[1].reg.value>ZYDIS_REGISTER_XMM15)
            return false;
        if (!vector_saves) vector_saves=prologue_vector_saves(image,code);
        return std::ranges::find(*vector_saves,&op)!=vector_saves->end();
    }

    void index_edges() {
        if (indexed) return;
        indexed=true;
        for (const auto &[ip,op]:code.ops) {
            const auto kind=op.ins.meta.category;
            if (op.destination && op.direct &&
                (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR)) edges.push_back({*op.direct,ip,1});
        }
        if (code.switch_edges_closed) for (const auto &[ip,table]:code.switches)
            table.each_transfer([&](U32 to,U32 count){edges.push_back({to,ip,count});});
        for (const auto &[ip,targets]:code.jumps)
            for (const auto to:targets) edges.push_back({to,ip,1});
        std::sort(edges.begin(),edges.end(),[](const Edge &a,const Edge &b){return a.to<b.to;});
    }

    auto edges_into(U32 ip) {
        index_edges();
        return std::lower_bound(edges.begin(),edges.end(),ip,[](const Edge &e,U32 to){return e.to<to;});
    }

    // Conditional and switch predecessors can be in another rendering
    // window. Their instructions can veto a competing layout, never supply
    // an argument or its value. Check all entries within the original
    // lookback, including diamonds upstream of the first external edge.
    template<class Lane>
    bool clear_predecessors(U32 target,unsigned missing,unsigned left,bool stack,const Lane &lane) const {
        if (!window || !missing || missing>branch_preparation_budget) return false;
        const auto &graph=window->listing;
        auto &index=window->sources;
        if (!index.prepare_window(entry,graph)) return false;
        const auto root=[&](U32 ip) {
            return ip==image.pe.entry_rva || std::binary_search(index.entries.begin(),index.entries.end(),ip);
        };
        if (root(target)) return false;
        struct Source {U32 position,steps;};
        std::array<Source,branch_preparation_budget> pending;
        unsigned count=0,work=branch_preparation_budget;
        const auto enqueue=[&](U32 to,unsigned expected,unsigned steps,bool remote) {
            const auto &edges=index.edges;
            auto it=std::lower_bound(edges.begin(),edges.end(),std::uint64_t(to)<<32);
            for (;it!=edges.end() && U32(*it>>32)==to;++it) {
                if (!work) return false;
                --work;
                const auto from=static_cast<U32>(*it);
                if (remote) {
                    const auto known=code.ops.find(from);
                    if (known!=code.ops.end() && known->second.destination && known->second.direct==to &&
                        (known->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                         known->second.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)) continue;
                }
                if (!expected) return false;
                --expected;
                const auto src=std::ranges::lower_bound(graph.ops,from,{},&FlowInstruction::ip);
                if (src==graph.ops.end() || src->ip!=from) return false;
                if (src->flow==Flow::IndirectJump) {
                    const auto table=graph.switches.find(from);
                    if (table==graph.switches.end() || table->second.possible() || table->second.roots_only ||
                        table->second.prefix || !table->second.other_local.empty()) return false;
                } else if ((src->flow!=Flow::Jump && src->flow!=Flow::Conditional) || src->target!=to)
                    return false;
                // Each insertion spends one unit of work, including duplicates.
                pending[count++]={static_cast<U32>(src-graph.ops.begin()),steps};
            }
            return !expected;
        };
        if (!enqueue(target,missing,left,true)) return false;
        while (count) {
            auto [pos,steps]=pending[--count];
            for (;;) {
                const auto &item=graph.ops[pos];
                // A counter branch can itself modify the integer bank.
                ZydisDecodedInstruction ins;
                ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
                if (!intel_decoder().read_data(image.at(item.ip,true),ins,ops) ||
                    ins.length!=item.length || ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL ||
                    restores_vector_state(ins.mnemonic)) return false;
                for (unsigned i=0;i<ins.operand_count;++i) {
                    const auto &v=ops[i];
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (stack && v.type==ZYDIS_OPERAND_TYPE_MEMORY) return false;
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (lane(v.reg.value) || full(v.reg.value)==ZYDIS_REGISTER_RSP)) return false;
                }
                if (!steps) break;
                if (!work || root(item.ip)) return false;
                --steps;
                --work;
                const auto label=std::lower_bound(graph.labels.begin(),graph.labels.end(),item.ip);
                const auto branches=label!=graph.labels.end() && *label==item.ip ?
                    graph.incoming[label-graph.labels.begin()] : 0u;
                if (branches && !enqueue(item.ip,branches,steps,false)) return false;
                if (!pos || graph.ops[pos-1].ip+graph.ops[pos-1].length!=item.ip || graph.ops[pos-1].stops()) {
                    if (!branches) return false;
                    break;
                }
                if (graph.ops[--pos].flow==Flow::Call) break;
            }
        }
        return true;
    }

    static unsigned bytes(unsigned bits) {
        return (1u<<(bits/8))-1;
    }
    static unsigned offset(Reg r) {
        return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH ? 1u : 0u;
    }
    static unsigned byte_range(const ZydisDecodedOperand &reg) {
        return bytes(reg.size)<<offset(reg.reg.value);
    }
    bool fallthrough(Iter pos) const {
        return call_fallthrough(image,code,pos);
    }

    unsigned leaf_mask(Iter call,unsigned &work) {
        const auto &[ip,op]=*call;
        if (!op.direct || op.linked() || op.no_return || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative) return 0;
        return leaves.lookup(image,ip,op.ins,work);
    }

    // A later call can consume arguments set up before an intervening
    // leaf. For local code require a physical use before a write. An
    // external declaration applies only via an immutable ordinary IAT
    // slot or its exact thunk. Neither rule implies preservation.
    unsigned entry_reads(Iter call) {
        const auto &[ip,op]=*call;
        if (op.linked() || op.no_return || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_count_visible!=1 ||
            (op.direct && (!op.ins.raw.imm[0].is_relative || *op.direct==ip+op.ins.length ||
                           code.ops.contains(*op.direct)))) return 0;
        if (image.import_directory.present && !image.sysv_abi()) {
            const auto name=op.direct ? ordinary_import_thunk_name(image,*op.direct) :
                ordinary_import_target_name(image,ip,op.ins,op.ops[0]);
            if (!name.empty()) {
                auto bank=win64_import_bank(name);
                if (!bank.resolved && !op.direct) {
                    auto full=win64_header_inputs(name,WinStackWidths{}.size());
                    FunctionCode::KnownCall actual;
                    if (full.stack[0] && stack_calls.imported(image,code,entry,ip,actual))
                        bank=full;
                }
                unsigned used=0;
                for (unsigned i=0;i<bank.count;++i) used|=bit(win[i]);
                return used;
            }
        }
        if (!op.direct) return 0;
        const auto target=*op.direct;
        const auto range=image.function_range(target);
        if (!range || range->first!=target || range->second<=target) return 0;
        auto bytes=image.at(target,true);
        const auto n=std::min<std::size_t>({bytes.size(),range->second-target,16u*15u});
        if (!n || !image.readonly_section(target,n,true) || !image.loader_unchanged(target,n)) return 0;
        bytes=bytes.first(n);
        unsigned possible=0;
        for (auto reg:win) possible|=bit(reg);
        ArgumentReads prefix;
        prefix.inspect(image,bytes,possible,16);
        return prefix.certain ? prefix.consumed : 0;
    }

    // A private helper may leave a volatile temporary in a spare ABI
    // slot. Only use the continuation of this call. At a shared block
    // the other incoming edges say nothing about that continuation.
    unsigned carried_temporaries(Iter call,unsigned extra) {
        if (!code.bound || code.inferred || code.overlap || code.fragment || code.windowed ||
            !code.partial.empty() || call->second.no_return || !call->second.direct) return 0;
        // Propagate only values physically untouched on every exit
        // from the callee. At a join the union is intentional. We ask
        // whether a particular earlier setter has a later consumer on
        // some continuation. No inferred value crosses the join.
        unsigned work=12*DirectLeafCache::max_work;
        const auto kept=leaf_mask(call,work)&(extra|(15u<<16));
        if (!kept) return 0;
        struct Path { Iter it; unsigned mask; };
        std::vector<Path> pending;
        std::vector<std::pair<U32,unsigned>> backward;
        auto it=std::next(call);
        unsigned used=0,live=kept;
        // Keep pending forward arms in reverse address order. The
        // common suffix is inspected once even after many diamonds.
        const auto enqueue=[&](U32 target) {
            auto p=std::lower_bound(pending.begin(),pending.end(),target,
                [](const Path &path,U32 x){return path.it->first>x;});
            if (p!=pending.end() && p->it->first==target) p->mask|=live;
            else if (auto dest=code.ops.find(target);dest!=code.ops.end() && dest!=call)
                pending.insert(p,{dest,live});
        };
        unsigned steps=128,calls=12;
        while (steps && (live || !pending.empty())) {
            // The fallthrough may replace a default while the other
            // arm keeps it for a later consumer.
            if (live && (it==code.ops.end() || !fallthrough(it))) live=0;
            if (!pending.empty() && (!live || pending.back().it->first<=it->first)) {
                it=pending.back().it;
                live=(live|pending.back().mask)&~used;
                pending.pop_back();
            }
            if (!live) continue;
            --steps;
            const auto current=it++;
            const auto &[ip,op]=*current;
            const auto &ins=op.ins;
            if (current==call || op.remote_label || op.non_branch_entry || op.indirect_entry) {
                live=0;
                continue;
            }
            if (address_hint(ins)) continue;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                if (!calls || op.no_return || op.linked()) {
                    live=0;
                    continue;
                }
                --calls;
                if (live&extra) used|=entry_reads(current)&live;
                live&=~used;
                if (live) live&=leaf_mask(current,work);
                continue;
            }
            if (op.destination && op.direct && (flag_branch(ins) || relative_jump(ins))) {
                if (*op.direct>ip) enqueue(*op.direct);
                else if (relative_jump(ins) && *op.direct<ip) {
                    // A compiler may place the continuation earlier
                    // in the function. Revisit a backward edge only
                    // for values it has not propagated before.
                    auto back=std::find_if(backward.begin(),backward.end(),
                        [&](const auto &e){return e.first==ip;});
                    if (back==backward.end()) backward.emplace_back(ip,live);
                    else {
                        live&=~back->second;
                        back->second|=live;
                    }
                    if (live) enqueue(*op.direct);
                }
                if (ins.mnemonic==ZYDIS_MNEMONIC_JMP) live=0;
                continue;
            }
            const auto flow=op.as_flow(ip,image.pe.subsystem).flow;
            if ((flow!=Flow::Next && flow!=Flow::Conditional) || !visible_data(ins) ||
                ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) {
                live=0;
                continue;
            }
            unsigned read=0,written=0;
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (ins.address_width==64) read|=inputs(v);
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto reg=v.reg.value;
                    const auto id=xmm_id(reg);
                    if (id>=0 && id<4) {
                        const auto mask=1u<<(16+id);
                        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) written|=mask;
                        // A scalar destination may merely preserve its
                        // upper lanes. Require a separate source operand.
                        if (i && v.size<=128 && (v.actions&ZYDIS_OPERAND_ACTION_READ)) read|=mask;
                    } else {
                        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) written|=bit(reg);
                        if (v.size>=32 && (v.actions&ZYDIS_OPERAND_ACTION_READ)) read|=bit(reg);
                    }
                }
            }
            // An address or an arithmetic input may occupy the same
            // register as the result. A zero idiom, conditional write
            // or partial update does not establish such a use.
            if (const auto same=read&written&live&extra; same && ins.operand_count_visible==2) {
                const auto &dst=op.ops[0],&src=op.ops[1];
                const auto m=ins.mnemonic;
                if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>=32 && bit(dst.reg.value)==same &&
                    !(dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                    ((src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                      (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA)) ||
                     (src.type==ZYDIS_OPERAND_TYPE_REGISTER && full(src.reg.value)!=full(dst.reg.value) &&
                      (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR ||
                       m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_AND))))
                    written&=~same;
            }
            // For a scalar arithmetic destination only an explicit
            // dependence of the new low part proves a use. A legacy
            // MOVSS preserving high lanes is a clobber, as is a masked
            // update without an unconditional numeric input.
            if ((live&written&0xf0000u) && ins.operand_count_visible &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const int dst=xmm_id(op.ops[0].reg.value);
                if (dst>=0 && dst<4 && xmm_numeric_source_bits(ins)) {
                    const auto effect=xmm_write(ins,op.ops,1);
                    if (effect.known && !effect.masked && (effect.inputs[0]&1u))
                        used|=live&(1u<<(16+dst));
                }
            }
            live&=~written;
            if (ins.meta.category!=ZYDIS_CATEGORY_CMOV &&
                (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX || ins.avx.mask.reg==ZYDIS_REGISTER_K0))
                used|=read&live;
            live&=~used;
        }
        return used;
    }

    // Follow bytes through physical copies. A same-register copy is
    // incidental. Reaching an untouched entry register cannot establish
    // an unread slot unless an actual move has happened on this path.
    bool before(Iter pos,Reg reg,unsigned need,bool moved,unsigned depth) {
        while (need && remaining && total && depth) {
            --remaining;
            --total;
            const auto &[ip,op]=*pos;
            if (ip==entry)
                return moved && !op.incoming && !op.non_branch_entry && !code.inferred &&
                       (reg==ZYDIS_REGISTER_RSP || std::ranges::find(slots(image),reg)!=slots(image).end());
            if (op.non_branch_entry || op.remote_label) return false;
            if (!op.incoming) {
                if (!fallthrough(pos)) return false;
                --pos;
                const auto access=through(pos,reg,need,moved,depth);
                if (access>=0) return access!=0;
                continue;
            }
            const bool falls=fallthrough(pos);
            auto edge=edges_into(ip);
            unsigned n=0;
            for (;edge!=edges.end() && edge->to==ip;++edge) {
                const auto from=code.ops.find(edge->from);
                if (from==code.ops.end() || !path(from,reg,need,moved,depth-1)) return false;
                n+=edge->count;
            }
            return n==op.incoming && (n || falls) && (!falls || path(std::prev(pos),reg,need,moved,depth-1));
        }
        return false;
    }

    bool path(Iter pos,Reg reg,unsigned need,bool moved,unsigned depth) {
        if (!remaining || !total || !depth) return false;
        const auto access=through(pos,reg,need,moved,depth);
        return access<0 ? before(pos,reg,need,moved,depth) : access!=0;
    }

    // -1 continues to the previous instruction, with any covered bytes
    // removed. 0 rejects this path and 1 establishes the whole trial.
    int through(Iter pos,Reg reg,unsigned &need,bool moved,unsigned depth) {
        const auto &[ip,op]=*pos;
        const auto &ins=op.ins;
        const auto kind=ins.meta.category;
        if (kind==ZYDIS_CATEGORY_CALL) {
            if (!moved || op.destination || op.no_return ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return 0;
            // A physical copy from RAX after a Win64 indirect call is
            // evidence of slot preparation too. Do not infer a type,
            // resolve that target, or carry any register across it.
            if (reg==ZYDIS_REGISTER_RAX && (op.direct || (!image.symbols &&
                ins.operand_width==64 && ins.operand_count_visible==1 &&
                (op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY || op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER))))
                return 1;
            if (!op.direct) return 0;
            if (!nonvolatile_gpr(reg,image.sysv_abi()) || !call_checks) return 0;
            --call_checks;
            return direct_call_preserves(image,ip,ins,reg,true) ? -1 : 0;
        }
        if (kind==ZYDIS_CATEGORY_INTERRUPT || kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSRET ||
            kind==ZYDIS_CATEGORY_SYSTEM || kind==ZYDIS_CATEGORY_SGX || kind==ZYDIS_CATEGORY_UINTR ||
            kind==ZYDIS_CATEGORY_VTX || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return 0;
        if (address_hint(ins)) return -1;
        ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,ip,op,scratch);
        if (!operands.data()) return 0;
        const ZydisDecodedOperand *definition=nullptr;
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || full(v.reg.value)!=reg || !v.size || v.size>64) continue;
            const auto range=byte_range(v);
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || !((v.size==32 ? 255u : range)&need)) continue;
            // A conditional or hidden replacement is insufficient
            // evidence of preparation. Do not inherit stale evidence
            // through it without analyzing both results of the write.
            if ((v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) || v.visibility==ZYDIS_OPERAND_VISIBILITY_HIDDEN ||
                definition || ins.mnemonic==ZYDIS_MNEMONIC_XADD || ins.mnemonic==ZYDIS_MNEMONIC_CMPXCHG) return 0;
            definition=&v;
        }
        if (!definition) return -1;

        const auto &dst=*definition;
        const auto value=need&byte_range(dst);
        need&=~(dst.size==32 ? 255u : byte_range(dst));
        if (value && !zero(op)) {
            const auto m=ins.mnemonic;
            const auto &src=op.ops[&dst==operands.data() ? 1 : 0];
            const bool copy=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSX ||
                            m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVZX;
            if (ins.operand_count_visible==2 && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ((copy && &dst==operands.data()) || m==ZYDIS_MNEMONIC_XCHG)) {
                const auto source=full(src.reg.value);
                if (!bit(source) || !src.size || src.size>64) return 0;
                const auto low=value>>offset(dst.reg.value);
                auto want=low&bytes(src.size);
                if (m!=ZYDIS_MNEMONIC_MOVZX && (low&~bytes(src.size))) want|=1u<<(src.size/8-1);
                const bool transfer=source!=reg || offset(src.reg.value)!=offset(dst.reg.value);
                if (want && !before(pos,source,want<<offset(src.reg.value),moved || transfer,depth-1)) return 0;
            } else if (m==ZYDIS_MNEMONIC_XCHG || ((dst.actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
                       !before(pos,reg,byte_range(dst),true,depth-1))) return 0;
        }
        return need ? -1 : 1;
    }

public:
    CallDefinitions(const Image &image,const FunctionCode &code,U32 entry,FunctionBody *body=nullptr,
                    const CallWindow *window=nullptr)
        : image(image),code(code),entry(entry),body(body),window(window) {}
    WinStackCalls stack_calls;
    std::string scalar_source(Iter call,unsigned slot,unsigned bits,bool &saved);
    U32 stack_writer(Iter store,bool &saved);
    struct Spills {
        std::array<const FunctionOp *,4> saves{};
        unsigned count=0;
        bool blocked=false;

        void add(const FunctionOp &op) {
            if (blocked) return;
            const auto &v=op.ops[0];
            const auto begin=v.mem.disp.value;
            for (unsigned i=0;i<count;++i) {
                const auto &other=saves[i]->ops[0];
                const auto prev=other.mem.disp.value;
                if (begin<prev+other.size/8 && prev<begin+v.size/8) {
                    blocked=true;
                    return;
                }
            }
            if (count==saves.size()) blocked=true;
            else saves[count++]=&op;
        }
    };
    struct Setup {
        unsigned supplied=0,full_writes=0,modified=0;
        std::int64_t low=INT64_MAX,high=0,base=INT64_MAX;
        Spills spills;
        bool later_store=false;
        bool complete(unsigned count) const {
            return supplied==(1u<<count)-1 && (!high || (base<=low && high-base<=8));
        }
    };
    bool restored(Iter call,const Spills &spills) const {
        if (spills.blocked || !spills.count) return false;
        // Every private save is disjoint and must have its own load on
        // the same continuation. No load can cover a missing neighbour.
        for (unsigned i=0;i<spills.count;++i) {
            const auto &save=*spills.saves[i];
            const auto &slot=save.ops[0];
            const auto load=stack_reload(image,code,call,slot.mem.disp.value,slot.size);
            if (!load.matches(save)) return false;
            if (slot.mem.disp.value<40 && load.destination!=save.ops[1].reg.value) return false;
        }
        return true;
    }
    // A scratch operation may interrupt the assignments without making
    // one. Check all destinations, including the second one in XCHG.
    // The caller has already ruled out hidden data writes.
    static bool scratch_step(const FunctionOp &op) {
        if (!op.ins.operand_count_visible) return false;
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
            if (bit(v.reg.value)) {
                const auto r=full(v.reg.value);
                if (r==ZYDIS_REGISTER_RSP || std::ranges::find(win,r)!=std::end(win)) return false;
            } else if (xmm_id(v.reg.value)<4) return false;
        }
        return true;
    }
    // Only writes to a local buffer passed by address may extend beyond
    // the home space. Keep this information separate for each predecessor.
    bool setup_step(const FunctionOp &op,const CallInputs &layout,bool trial,Setup &writes) {
        auto &[supplied,full_writes,modified,low,high,base,spills,later_store]=writes;
        const auto args=slots(image);
        const auto &ins=op.ins;
        // VZEROUPPER leaves all integer and scalar XMM inputs intact.
        if (address_hint(ins) || ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) return true;
        if (trial && ins.mnemonic==ZYDIS_MNEMONIC_CDQE) return true;
        if (!visible_data(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP) return true;
        // An update in an object field does not assign an ABI
        // register. As with stores below, exclude frame-relative writes.
        if (trial && ins.operand_count_visible==2 && ins.address_width==64 &&
            (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR ||
             m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE || op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) &&
            op.ops[0].mem.index==ZYDIS_REGISTER_NONE && op.ops[0].mem.base!=ZYDIS_REGISTER_RBP &&
            win64_nonvolatile_gpr(op.ops[0].mem.base)) {
            later_store=true;
            return true;
        }
        // Jcc only reads flags on this fallthrough. LOOP also writes
        // the count register, which may be the first argument.
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR && ins.raw.imm[0].is_relative &&
            ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN &&
            ins.mnemonic!=ZYDIS_MNEMONIC_LOOP && ins.mnemonic!=ZYDIS_MNEMONIC_LOOPE &&
            ins.mnemonic!=ZYDIS_MNEMONIC_LOOPNE) return true;
        // For a two-address update, keep searching for a full definition
        // on this path. The update itself does not supply a missing input.
        // The immediate three-operand IMUL has an independent source.
        // The one-operand form also writes the implicit RDX:RAX pair.
        const bool product=trial && m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
            op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        if (trial && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_INC ||
                      m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR ||
                      m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR ||
                      (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==2) ||
                      ins.meta.category==ZYDIS_CATEGORY_CMOV || ins.meta.category==ZYDIS_CATEGORY_SETCC) &&
            ins.operand_count_visible && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto reg=full(op.ops[0].reg.value);
            if (!bit(reg) || reg==ZYDIS_REGISTER_RSP) return false;
            if (full_writes&bit(reg)) return true;
            const auto it=std::ranges::find(args,reg);
            if (it==args.end()) return true;
            const auto index=static_cast<unsigned>(it-args.begin());
            if (index>=layout.count || !layout.bits[index] || op.ops[0].size<32 ||
                (supplied&(1u<<index))) return false;
            if (ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto src=full(op.ops[1].reg.value);
                const auto source=std::ranges::find(args,src);
                if (src!=ZYDIS_REGISTER_RAX && !win64_nonvolatile_gpr(src) &&
                    (source==args.end() || static_cast<unsigned>(source-args.begin())>=layout.count)) return false;
            }
            modified|=bit(reg);
            return true;
        }
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (trial && ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (m==ZYDIS_MNEMONIC_MOV || xmm_store_copy(ins,op.ops))) {
            if (dst.mem.base==ZYDIS_REGISTER_RSP) {
                const auto off=dst.mem.disp.value;
                if (!frame_slot(dst,ins.address_width) || off<0 || off>4096 || !dst.size || dst.size>128)
                    return false;
                if (off+dst.size/8>32) {
                    if (layout.closed_stack && prologue_save(op)) return true;
                    if (off<32 || (off<40 && !layout.closed_stack)) return false;
                    if (later_store) spills.blocked=true;
                    else spills.add(op);
                    low=std::min(low,off);
                    high=std::max(high,off+dst.size/8);
                }
            } else if (!win64_nonvolatile_gpr(dst.mem.base) || dst.mem.base==ZYDIS_REGISTER_RBP ||
                       dst.mem.index!=ZYDIS_REGISTER_NONE) return false;
            else later_store=true;
            return true;
        }
        if (!product && (ins.operand_count_visible!=2 || (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD &&
            !zero(op)))) return trial && scratch_step(op);
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !bit(dst.reg.value) ||
            full(dst.reg.value)==ZYDIS_REGISTER_RSP ||
            (dst.reg.value>=ZYDIS_REGISTER_AH && dst.reg.value<=ZYDIS_REGISTER_BH)) return false;
        const auto reg=full(dst.reg.value);
        const auto found=std::ranges::find(args,reg);
        if (found==args.end()) return true;
        const unsigned i=static_cast<unsigned>(found-args.begin());
        if (i>=layout.count || !layout.bits[i]) return false;
        // A later complete assignment to this same argument replaces
        // an earlier temporary. Keep scanning for *other* slots and for
        // writes to outgoing stack arguments, including on other arms.
        if (supplied&(1u<<i)) return trial && (full_writes&bit(reg));
        if ((dst.size<layout.bits[i] && dst.size!=32) || ((modified&bit(reg)) && dst.size<32)) return false;
        if (dst.size>=32) full_writes|=bit(reg);
        if (!zero(op) && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            !win64_nonvolatile_gpr(full(src.reg.value)) && full(src.reg.value)!=ZYDIS_REGISTER_RAX)
            return false;
        if (trial && layout.bits[i]==64 && !(modified&bit(reg)) &&
            m==ZYDIS_MNEMONIC_LEA && dst.size==64 && ins.address_width==64 &&
            src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.type==ZYDIS_MEMOP_TYPE_AGEN &&
            src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
            src.mem.disp.value>=40 && src.mem.disp.value<=4096) base=src.mem.disp.value;
        supplied|=1u<<i;
        return true;
    }

    // Check the allocation against the actual entry, including any
    // nonvolatile saves. An arbitrary earlier RSP update cannot close
    // the outgoing argument area.
    std::optional<unsigned> private_frame(Iter at) const {
        const auto &[ip,op]=*at;
        if (ip-entry>32 || op.incoming || op.non_branch_entry || op.remote_label ||
            op.ins.mnemonic!=ZYDIS_MNEMONIC_SUB || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_RSP) return {};
        const auto &size=op.ops[1];
        const bool probe=size.type==ZYDIS_OPERAND_TYPE_REGISTER && size.reg.value==ZYDIS_REGISTER_RAX;
        if (!probe && (size.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || size.imm.value.s<32 ||
                       size.imm.value.s>4096)) return {};
        bool based=false,verified=false;
        auto bytes=probe ? std::uint64_t{} : size.imm.value.u;
        auto next=entry;
        unsigned depth=0,pushed=0;
        for (auto it=code.ops.begin();it!=at;++it) {
            const auto &[addr,step]=*it;
            if (addr!=next || step.incoming || step.non_branch_entry || step.remote_label) return {};
            next+=step.ins.length;
            if (addr==entry && step.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) continue;
            const auto &dst=step.ops[0],&src=step.ops[1];
            if (step.ins.mnemonic==ZYDIS_MNEMONIC_MOV && dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (!based && (pushed&bit(ZYDIS_REGISTER_RBP)) && dst.reg.value==ZYDIS_REGISTER_RBP &&
                    src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_RSP) {
                    based=true;
                    continue;
                }
                if (!probe || bytes || (dst.reg.value!=ZYDIS_REGISTER_EAX && dst.reg.value!=ZYDIS_REGISTER_RAX) ||
                    src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || src.imm.value.u<32 ||
                    src.imm.value.u>INT32_MAX) return {};
                bytes=src.imm.value.u;
                continue;
            }
            // A verified page probe preserves the incoming arguments.
            // It cannot act as the ordinary reset for the first call.
            if (probe && bytes && next==ip && step.ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                step.direct && !step.linked() && !step.no_return && !code.transfers.contains(addr)) {
                const auto owner=image.runtime_piece(addr);
                if (!owner || owner->begin!=entry || !preserved_probe_call(image,addr,*step.direct,96)) return {};
                verified=true;
                continue;
            }
            if (step.ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || step.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                step.ops[0].size!=64 || !win64_nonvolatile_gpr(step.ops[0].reg.value)) return {};
            const auto saved=bit(step.ops[0].reg.value);
            if (pushed&saved) return {};
            pushed|=saved;
            depth+=8;
        }
        if (next!=ip || probe!=verified || (depth+bytes)%16!=8) return {};
        return pushed;
    }

    // A returning call invalidates spare volatile inputs. When a branch
    // splits the setup, require a complete setup on *each* incoming path.
    // Never union positions from two different paths.
    bool fresh_setup(Iter call,const CallInputs &layout,U32 target,unsigned &lookups,
                     std::optional<CallPeers> &peer_support,std::span<const U32> roots,bool local_only) {
        if (image.sysv_abi() || code.inferred || !layout.count ||
            layout.count>std::size(win)) return false;
        // An unseen entry could skip the proposed reset. The simple
        // register check alone cannot close an unresolved suffix.
        if (layout.caller_trial && !local_only && !code.local_branches_known()) return false;
        // A cleanup pad has no ordinary predecessor. A resolved
        // register layout still needs all positions prepared locally,
        // up to a landing point or returning call on every path.
        const bool pad=!roots.empty() && !layout.encoded && layout.resolved && !layout.unresolved &&
            !layout.alternatives && !layout.required && !layout.bounded_body && !layout.stack[0] && !layout.vectors;
        const bool trial=pad || (layout.caller_trial && layout.count<std::size(win) &&
                                 (code.partial.empty() || local_only));
        if (code.fragment && (roots.empty() || !code.local_branches_known() ||
            (!trial && (!layout.resolved || !layout.encoded || layout.alternatives || layout.bounded_body))))
            return false;
        if (code.windowed ? !trial : !code.bound || code.resume_rva || code.ops.begin()->first!=entry)
            return false;
        // A cleanup can materialize several fields of its local
        // object immediately before invoking a destructor. Account
        // for those writes only inside the actual allocation, below
        // the first prologue save. Require both a closed callee stack
        // and no store to the first possible outgoing argument.
        const auto pad_frame=pad && layout.closed_stack && layout.count<std::size(win) ?
            image.fixed_stack_allocation(call->first) : std::nullopt;
        const auto complete=[&](const Setup &writes) {
            return writes.complete(layout.count) ||
                (pad_frame && writes.supplied==(1u<<layout.count)-1 && writes.low>=40 &&
                 writes.high<=pad_frame->outgoing());
        };
        const auto confirmed=[&](bool require_reset=true) {
            // An open caller can only use its own complete setup after
            // a real reset, never an assignment group from a peer.
            if (local_only) return false;
            if (!peer_support) {
                if (!lookups) return false;
                --lookups;
                peer_support=win64_call_peers(image,target);
            }
            return peer_support->supports(layout.count) &&
                   (!require_reset || (peer_support->fresh&(1u<<layout.count)));
        };
        const auto caller_reset=[&](unsigned inherited) {
            // A direct call to the current function can supply the
            // independent reset before its first outgoing call. Check
            // both targets for incompatible or longer preparations.
            if (!trial || !layout.unresolved || entry==target || code.windowed || code.fragment ||
                code.overlap || !roots.empty() || !confirmed(false)) return false;
            if (!entry_peers) entry_peers=win64_call_peers(image,entry);
            if (!entry_peers->fresh) return false;
            const auto n=std::bit_width(entry_peers->fresh)-1;
            return n<=layout.count && !(inherited>>n) && entry_peers->supports(n);
        };
        unsigned work=56;
        const auto scan=[&](auto &self,Iter at,Setup writes,unsigned left,bool joined) -> bool {
            std::array<unsigned,4> saved{};
            unsigned modified_saves=0;
            while (left-- && work) {
                --work;
                const auto &current=at->second;
                if (current.non_branch_entry || current.remote_label) return false;
                const bool falls=fallthrough(at);
                // A landing pad has no preparation inherited from the
                // protected call. Check its own instructions up to the
                // actual root. RDX may hold an exception selector, so
                // never take an unassigned RDX as proof of a dead slot.
                if (!roots.empty() && std::binary_search(roots.begin(),roots.end(),at->first)) {
                    if (!complete(writes) || (layout.count==1 && (layout.unresolved&2u)))
                        return false;
                    if (!current.incoming && !falls) return true;
                }
                if (current.incoming) {
                    if (!trial) return false;
                    if (roots.empty() && !joined && !falls && writes.complete(layout.count) && confirmed()) return true;
                    if (code.windowed || at==code.ops.begin() || !join_work) return false;
                    unsigned count=0;
                    for (auto edge=edges_into(at->first);edge!=edges.end() && edge->to==at->first;++edge) {
                        if (!left || !join_work) return false;
                        --join_work;
                        const auto from=code.ops.find(edge->from);
                        // A compiler can place an arm after the shared
                        // call. Require every path, including that arm,
                        // to reach its own assignment and returning call.
                        if (from==code.ops.end() || from==at) return false;
                        const auto &source=from->second;
                        if (source.direct) {
                            if (*source.direct!=at->first || !source.ins.raw.imm[0].is_relative ||
                                (source.ins.mnemonic!=ZYDIS_MNEMONIC_JMP &&
                                 !setup_step(source,layout,true,writes))) return false;
                        } else {
                            // index_edges includes the multiplicity of
                            // each case. An ordinary indirect JMP reads
                            // its destination without assigning a slot.
                            if (!code.switch_edges_closed || source.ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
                                source.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
                            const auto table=code.switches.find(edge->from);
                            if (table==code.switches.end() || table->second.possible() ||
                                table->second.prefix || table->second.roots_only ||
                                !table->second.other_local.empty()) return false;
                        }
                        if (!self(self,from,writes,left,true)) return false;
                        count+=edge->count;
                    }
                    if (count!=current.incoming) return false;
                    if (!falls) return true;
                    joined=true;
                }
                if (!falls) return false;
                const auto &[ip,op]=*--at;
                const auto &ins=op.ins;
                if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    if (ip==call->first || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                        op.linked() || op.no_return || (op.direct && *op.direct==ip+ins.length)) return false;
                    if (complete(writes)) return true;
                    // A save in the first outgoing slot needs an exact
                    // register restore plus an independent fresh setup.
                    // Require the same closed stack proof on all paths.
                    return trial && !local_only && layout.closed_stack && roots.empty() && !code.windowed &&
                        !code.fragment && !code.overlap &&
                        writes.supplied==(1u<<layout.count)-1 &&
                        restored(call,writes.spills) && (writes.low>=40 || confirmed());
                }
                // A first call has no local reset. A separately verified
                // reset can corroborate an explicit, straight-line setup
                // beginning at a private, aligned Win64 allocation.
                if (trial && !local_only && roots.empty() && !code.windowed &&
                    ins.mnemonic==ZYDIS_MNEMONIC_SUB && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.ops[0].reg.value==ZYDIS_REGISTER_RSP) {
                    const auto pushed=private_frame(at);
                    if (!pushed) return false;
                    const auto inherited=((1u<<layout.count)-1)&~writes.supplied;
                    // Only private saves with a matching reload are
                    // allowed to look like additional stack positions.
                    if (writes.high && (inherited || !writes.complete(layout.count)) &&
                        (!layout.closed_stack || !restored(call,writes.spills))) return false;
                    if (joined) return !inherited && !writes.high && caller_reset(0);
                    bool unsaved=false;
                    for (unsigned i=0;i<layout.count;++i) {
                        if (!(inherited&(1u<<i))) continue;
                        if (writes.modified&bit(win[i])) return false;
                        unsaved|=!(saved[i]&*pushed);
                    }
                    // A wrapper may forward a register without spilling
                    // it. Require a concrete assignment for another slot
                    // here and an independent reset at the wrapper's own
                    // caller which covers every unchanged input.
                    if (unsaved) return writes.supplied && !writes.high && caller_reset(inherited);
                    if (confirmed()) return true;
                    return !writes.high && caller_reset(inherited);
                }
                if (!setup_step(op,layout,trial,writes)) return false;
                if (trial && ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size>=32 &&
                    win64_nonvolatile_gpr(full(op.ops[0].reg.value)) &&
                    !(modified_saves&bit(op.ops[0].reg.value))) {
                    for (unsigned i=0;i<layout.count;++i)
                        if (full(op.ops[1].reg.value)==win[i] && op.ops[1].size>=layout.bits[i])
                            saved[i]|=bit(op.ops[0].reg.value);
                }
                for (unsigned i=0;i<ins.operand_count_visible;++i)
                    if (op.ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        (op.ops[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                        modified_saves|=bit(op.ops[i].reg.value);
            }
            return false;
        };
        if (scan(scan,call,{},trial ? 20u : 12u,false)) return true;
        if (local_only) return false;
        // An unrelated unfinished branch doesn't invalidate a known
        // physical register layout. Keep all assignments visible in
        // these callers. Don't carry values across the open graph.
        const bool declared=!trial && !code.partial.empty() && layout.encoded && layout.resolved &&
            !layout.unresolved && !layout.bounded_body && !image.symbols;
        if ((!trial && !declared) || !roots.empty() || code.windowed || code.overlap || !peer_work ||
            call->second.incoming || call->second.non_branch_entry || call->second.remote_label) return false;

        // A verified reset at a different call can also corroborate a
        // complete local assignment group after earlier unrelated work.
        // Check the current caller separately for extra positions. Keep
        // the stack-buffer and branch proofs above as the only paths
        // allowed to combine a group spanning stores or multiple blocks.
        Setup local;
        auto pos=call;
        for (unsigned n=0;n<8 && peer_work && fallthrough(pos);++n) {
            --peer_work;
            const auto &op=(--pos)->second;
            if (op.non_branch_entry || op.remote_label || !setup_step(op,layout,trial,local) || local.high)
                return false;
            if (local.complete(layout.count)) {
                if ((trial || layout.alternatives) && !confirmed()) return false;
                return !other_preparation(call,layout,slots(image),peer_work);
            }
            if (op.incoming) return false;
        }
        return false;
    }

    // For a first call with no register assignments, a trailing unused
    // argument is indistinguishable from an arbitrary incoming value.
    // Require independent setups on BOTH sides of the forwarding entry.
    bool forwards_extra(Iter call,const CallInputs &layout,U32 target) const {
        if (image.sysv_abi() || layout.encoded || !layout.resolved || layout.required || layout.unresolved ||
            layout.bounded_body || !layout.count || layout.count>=std::size(win) || !code.bound ||
            code.inferred || code.fragment || code.windowed || !code.partial.empty() || code.resume_rva ||
            code.ops.begin()->first!=entry || call->first-entry>64 || call->second.incoming ||
            call->second.non_branch_entry || call->second.linked()) return false;
        unsigned saved=0,used=0,pushed=0,depth=0;
        bool frame=false;
        auto next=entry;
        for (auto it=code.ops.begin();it!=call;++it) {
            const auto &[ip,op]=*it;
            if (ip!=next || op.incoming || op.non_branch_entry || op.linked()) return false;
            const auto &ins=op.ins;
            next+=ins.length;
            if (address_hint(ins) || ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) continue;
            const auto &dst=op.ops[0],&src=op.ops[1];
            if (!frame && ins.mnemonic==ZYDIS_MNEMONIC_PUSH && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.size==64 && win64_nonvolatile_gpr(dst.reg.value)) {
                if (pushed&bit(dst.reg.value)) return false;
                pushed|=bit(dst.reg.value);
                depth+=8;
                continue;
            }
            if (!frame && ins.mnemonic==ZYDIS_MNEMONIC_SUB && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.reg.value==ZYDIS_REGISTER_RSP && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                src.imm.value.s>=32 && src.imm.value.s<=4096 && (depth+src.imm.value.u)%16==8) {
                frame=true;
                continue;
            }
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                src.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size!=64 || !(pushed&bit(dst.reg.value)) ||
                (used&bit(dst.reg.value)) || (saved&bit(src.reg.value))) return false;
            saved|=bit(src.reg.value);
            used|=bit(dst.reg.value);
        }
        unsigned required=0;
        for (unsigned i=0;i<layout.count;++i) {
            if (!layout.bits[i]) return false;
            required|=bit(win[i]);
        }
        if (!frame || next!=call->first || saved!=required) return false;
        for (auto addr:{entry,target}) {
            const auto encoding=call_input_encoding(image,addr);
            if (encoding.layout || encoding.incompatible) return false;
        }
        const auto extra=layout.count+1;
        const auto callee=win64_call_peers(image,target);
        if (!callee.supports(extra) || !(callee.wide&(1u<<extra))) return false;
        return win64_call_peers(image,entry).supports(extra);
    }
    unsigned prepared(Iter call,const CallInputs &inputs,std::span<const Reg> args,unsigned known=0) {
        if (!inputs.required || !code.partial.empty() || code.windowed || code.fragment || code.overlap) return 0;
        unsigned present=0;
        remaining=96;
        for (unsigned i=0;i<inputs.count && remaining && total;++i)
            if ((inputs.required&~known&(1u<<i)) && before(call,args[i],bytes(inputs.bits[i]),false,10)) present|=1u<<i;
        return present;
    }

    // A constant may be prepared before a private leaf, or a byte
    // argument assigned independently of its enclosing GPR. Share one
    // short walk among unresolved integer slots. Only inspect a leaf
    // after finding an actual literal beyond it.
    void earlier_literals(Iter at,unsigned pending,const CallInputs &layout,
                          std::array<unsigned,6> &widths,FunctionCode::KnownCall::Literals &known) {
        if (!pending || code.automatic_types) return;
        std::array<Iter,2> calls;
        unsigned crossed=0,checked=0,kept=~0u,work=2*DirectLeafCache::max_work;
        for (unsigned left=32;pending && left && at!=code.ops.begin();--left) {
            const auto &[next,use]=*at;
            if (use.incoming || use.remote_label || use.non_branch_entry) return;
            const auto &[pc,op]=*--at;
            const auto &ins=op.ins;
            if (pc+ins.length!=next || op.remote_label) return;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                if (crossed==calls.size() || !op.direct || op.linked() || op.no_return ||
                    *op.direct==next || code.ops.contains(*op.direct) || code.transfers.contains(pc)) return;
                calls[crossed++]=at;
                continue;
            }
            if (address_hint(ins) || ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) continue;
            if (!visible_data(ins) || op.as_flow(pc,image.pe.subsystem).flow!=Flow::Next) return;
            for (unsigned n=0;n<ins.operand_count_visible;++n) {
                const auto &dst=op.ops[n];
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto base=full(dst.reg.value);
                const auto pos=std::ranges::find(win,base);
                if (pos==std::end(win)) continue;
                const unsigned i=static_cast<unsigned>(pos-std::begin(win)),mask=1u<<i;
                if (!(pending&mask)) continue;
                pending&=~mask;
                if (n || op.names || (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) continue;
                auto value=direct_gpr_literal(ins,op.ops);
                if (!value && low_register(dst) && widths[i]==dst.size && ins.operand_count_visible==2) {
                    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                        value=op.ops[1].imm.value.u&((1u<<dst.size)-1);
                    else if (zero(op)) value=0;
                }
                if (!value) continue;
                while (checked<crossed) {
                    kept&=leaf_mask(calls[checked++],work);
                    if (!kept) return;
                }
                if (!(kept&bit(base))) continue;
                if (widths[i]<64 && (*value>>widths[i])) {
                    if (layout.encoded) *value&=(std::uint64_t{1}<<widths[i])-1;
                    else widths[i]=dst.size;
                }
                known.mask|=mask;
                known.values[i]=*value;
            }
        }
    }

    static bool direct_definition(const FunctionOp &op) {
        const auto m=op.ins.mnemonic;
        return zero(op) || m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
               m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_LEA;
    }

    // A joined assignment need not have a common value. Require a
    // local definition of the same slot on every predecessor, sharing
    // the original walk budget across paths. Scratch checks stay local.
    unsigned local_definitions(Iter at,const CallInputs &shape,unsigned need,bool follow=false) {
        const auto regs=slots(image);
        const bool paths=follow && (shape.stack[0] || shape.vectors) && !code.windowed && code.bound &&
            !code.inferred && !code.fragment && !code.overlap && code.partial.empty() && code.jumps.empty() &&
            (code.switches.empty() || code.switch_edges_closed);
        unsigned left=20;
        const auto scan=[&](auto &self,Iter pos,unsigned pending)->unsigned {
            unsigned found=0;
            while (left && pending) {
                --left;
                const auto &[ip,here]=*pos;
                if (here.non_branch_entry || here.remote_label) return found;
                if (here.incoming) {
                    if (!paths || ip==entry) return found;
                    unsigned seen=0;
                    for (auto e=edges_into(ip);e!=edges.end() && e->to==ip;++e) {
                        const auto from=code.ops.find(e->from);
                        if (from==code.ops.end() || e->from>=ip) return found;
                        const auto &branch=from->second;
                        if (branch.destination!=&here || !branch.direct || *branch.direct!=ip ||
                            !visible_data(branch.ins) || (!flag_branch(branch.ins) && !relative_jump(branch.ins)))
                            return found;
                        pending&=self(self,from,pending);
                        if (!pending) return found;
                        seen+=e->count;
                    }
                    if (seen!=here.incoming) return found;
                    if (!fallthrough(pos)) return found|pending;
                } else if (!fallthrough(pos)) return found;
                const auto &[pc,op]=*--pos;
                if (!visible_data(op.ins) || (op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)))
                    return found;
                if (paths && op.direct && op.destination && flag_branch(op.ins)) continue;
                if (op.as_flow(pc,image.pe.subsystem).flow!=Flow::Next) return found;
                for (unsigned j=0;j<op.ins.operand_count_visible;++j) {
                    const auto &v=op.ops[j];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    const auto base=full(v.reg.value);
                    if (base==ZYDIS_REGISTER_RSP) return found;
                    const auto reg=std::ranges::find(regs,base);
                    const unsigned i=static_cast<unsigned>(reg-regs.begin());
                    if (i>=shape.count || !(pending&(1u<<i))) continue;
                    // A pointer adjustment still needs its base assignment.
                    // A self-copy supplies no new definition on this path.
                    const auto m=op.ins.mnemonic;
                    if (paths && !j && v.size>=32 && shape.bits[i]>=32 && !op.names &&
                        v.actions==ZYDIS_OPERAND_ACTION_READWRITE &&
                        (m==ZYDIS_MNEMONIC_ADD || (m==ZYDIS_MNEMONIC_SUB && !zero(op)))) continue;
                    pending&=~(1u<<i);
                    if (j || (v.size<32 && !low_register(v)) || (v.size!=32 && v.size<shape.bits[i]) ||
                        (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) || !direct_definition(op)) continue;
                    const auto &src=op.ops[1];
                    if (paths && m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        src.reg.value==v.reg.value) continue;
                    if (paths && m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        src.mem.base==v.reg.value && src.mem.index==ZYDIS_REGISTER_NONE && !src.mem.disp.value) continue;
                    found|=1u<<i;
                }
            }
            return found;
        };
        return scan(scan,at,need);
    }

    // For a single-site layout require an ordinary Win64 call and space
    // for the home area and every stack position. Reuse the prologue
    // proof within this function, never across an extent boundary.
    bool outgoing_area(Iter call,unsigned words) {
        return code.partial.empty() && code.local_branches_known() && frame_covers(call,words);
    }

    // Available bytes below the saved part of the frame. Use the
    // minimum at a join. A probe followed by SUB RSP,RAX grows the
    // frame by an unknown amount, so do not credit any extra bytes.
    struct CallArea {
        U32 body=0;
        // Zero leaves no free space but a later SUB can create it.
        // A lost base is different and remains unknown across joins.
        int bytes=-1;
        U32 probe=0;
        bool merge(const CallArea &other) {
            const bool changed=bytes>other.bytes || (probe && probe!=other.probe);
            bytes=std::min(bytes,other.bytes);
            if (probe!=other.probe) probe=0;
            return changed;
        }
        unsigned candidates(bool) const { return 0; }
        void cross_call(unsigned target) { probe=target; }
        static bool stack_write(const FunctionOp &op) {
            const auto &ins=op.ins;
            if (ins.meta.category==ZYDIS_CATEGORY_PUSH || ins.meta.category==ZYDIS_CATEGORY_POP ||
                ins.mnemonic==ZYDIS_MNEMONIC_ENTER || ins.mnemonic==ZYDIS_MNEMONIC_LEAVE) return true;
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &arg=op.ops[i];
                if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    gpr_number(arg.reg.value)==4) return true;
            }
            return false;
        }
        void step(const Image &image,U32 ip,const FunctionOp &op) {
            if (ip<body || bytes<0) return;
            if (!stack_write(op)) {
                if (probe) {
                    if (!visible_data(op.ins)) probe=0;
                    for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                        const auto &v=op.ops[i];
                        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                            gpr_number(v.reg.value)==0) probe=0;
                    }
                }
                return;
            }
            const auto m=op.ins.mnemonic;
            const auto &dst=op.ops[0],&src=op.ops[1];
            const auto target=probe;
            probe=0;
            if (op.ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.reg.value==ZYDIS_REGISTER_RSP) {
                if (target && m==ZYDIS_MNEMONIC_SUB && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    src.reg.value==ZYDIS_REGISTER_RAX && verified_stack_descent(image,target)) return;
                if (m==ZYDIS_MNEMONIC_AND && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                    std::has_single_bit(0-src.imm.value.u)) return;
                if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) &&
                    src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    const auto delta=src.imm.value.s;
                    const auto space=std::int64_t(bytes)+(m==ZYDIS_MNEMONIC_SUB ? delta : -delta);
                    if (space>=0 && space<=INT32_MAX) {
                        bytes=static_cast<int>(space);
                        return;
                    }
                }
            }
            bytes=-1;
        }
    };
    using AreaPoint=TransferPoint<CallArea>;
    using AreaMap=std::optional<std::map<U32,AreaPoint>>;
    AreaMap call_areas,padded_areas;
    std::optional<bool> padded_checked;

    // A tail-recursive jump must return to the first push with the
    // original stack, not enter the prologue after its allocation.
    bool restored_entry(U32 ip,const Image::StackAllocation &frame) const {
        auto it=code.ops.find(ip);
        auto previous=[&]() -> const FunctionOp * {
            if (it==code.ops.begin() || it->second.incoming || it->second.non_branch_entry) return nullptr;
            const auto after=it->first;
            --it;
            return it->first+it->second.ins.length==after ? &it->second : nullptr;
        };
        for (const auto &[at,op]:code.ops) {
            if (at>=frame.body) break;
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_PUSH) continue;
            const auto *pop=previous();
            if (!pop || pop->ins.mnemonic!=ZYDIS_MNEMONIC_POP || pop->ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                pop->ops[0].reg.value!=op.ops[0].reg.value) return false;
        }
        const auto *add=previous();
        return add && add->ins.mnemonic==ZYDIS_MNEMONIC_ADD &&
            add->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && add->ops[0].reg.value==ZYDIS_REGISTER_RSP &&
            add->ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && add->ops[1].imm.value.u==frame.bytes;
    }

    // Most paths adjust RSP only during teardown. Allocate join state
    // only if such a change can precede a call or an internal edge.
    bool check_outgoing_stack(const Image::StackAllocation &frame,AreaMap *partial=nullptr) {
        auto &areas=partial ? *partial : call_areas;
        areas.reset();
        const auto body=frame.body;
        unsigned recursive=0;
        bool exiting=false,dynamic=false;
        U32 next=entry;
        for (const auto &[ip,op]:code.ops) {
            if (op.remote_label || op.indirect_entry || (ip!=entry && op.non_branch_entry) ||
                (ip<body && ip!=next)) return false;
            const auto &ins=op.ins;
            next=ip+ins.length;
            if (ip<body) {
                if (next>body || (ip!=entry && op.incoming)) return false;
                continue;
            }
            const auto kind=ins.meta.category;
            if (kind==ZYDIS_CATEGORY_CALL) {
                if (op.direct && *op.direct==next) return false;
                recursive+=op.direct && *op.direct==entry;
                dynamic|=exiting;
                continue;
            }
            if (kind==ZYDIS_CATEGORY_UNCOND_BR && op.direct && *op.direct==entry && restored_entry(ip,frame)) {
                ++recursive;
                exiting=false;
                continue;
            }
            if (kind==ZYDIS_CATEGORY_RET || (exiting && kind==ZYDIS_CATEGORY_UNCOND_BR &&
                (op.direct ? (*op.direct<entry || *op.direct>=*code.bound) :
                 ordinary_import_transfer(image,ip,ins,op.ops[0])))) {
                exiting=false;
                continue;
            }
            if (!exiting) exiting=CallArea::stack_write(op);
            if (exiting && (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR)) dynamic=true;
        }
        if (recursive!=code.ops.begin()->second.incoming) return false;
        if (!dynamic) return true;
        if (!code.jumps.empty() || code.ops.size()>8192 || frame.outgoing()>INT32_MAX) return false;
        auto &points=areas.emplace();
        const auto locate=[&](U32 ip,const FunctionOp &) -> AreaPoint & {return points[ip];};
        const auto probe=[&](U32 ip,const FunctionOp &op,unsigned) {
            if (ip<body || !op.direct || op.linked()) return 0u;
            return *op.direct;
        };
        return propagate_copies<CallArea>(image,code,*code.bound,static_cast<unsigned>(code.ops.size())*4+128,
            locate,[](U32,const FunctionOp &,const CallArea &){},probe,{body,static_cast<int>(frame.outgoing())});
    }
    bool space_at(Iter call,const Image::StackAllocation &frame,unsigned words,const AreaMap *partial=nullptr) const {
        const auto &areas=partial ? *partial : call_areas;
        const auto need=32+8*words;
        if (call->first<frame.body || !frame.bytes) return false;
        if (!areas) return frame.outgoing()>=need;
        const auto at=areas->find(call->first);
        return at!=areas->end() && at->second.reached && at->second.before.bytes>=static_cast<int>(need);
    }

    bool trial_area(Iter call,unsigned words,bool full) {
        if (outgoing_area(call,words)) return !caller_frame->probe_call || full;
        if (!full || caller_frame || !frame_checked || call->second.non_branch_entry ||
            call->second.remote_label || !code.local_branches_known()) return false;
        if (!extra_frame) {
            extra_frame=verified_outgoing_space(image,code);
            if (extra_frame->bytes && !check_outgoing_stack(*extra_frame)) extra_frame->bytes=0;
        }
        return space_at(call,*extra_frame,words);
    }

    bool frame_covers(Iter call,unsigned words) {
        if (!code.bound || *code.bound<=entry || code.windowed || code.fragment || code.inferred || code.overlap ||
            code.ops.begin()->first!=entry || code.resume_rva ||
            call->second.non_branch_entry || call->second.remote_label)
            return false;
        if (!frame_checked) {
            frame_checked=true;
            caller_frame=image.fixed_stack_allocation(*code.bound-1);
            if (!caller_frame) {
                if (const auto fp=checked_pointer_frame(image,entry,*code.bound,&code))
                    caller_frame=Image::StackAllocation{entry,fp->body,*code.bound,fp->bytes,fp->probe_call,fp->first_save};
            }
            if (caller_frame && caller_frame->probe_call) {
                const auto probe=code.ops.find(caller_frame->probe_call);
                if (probe==code.ops.end() || !probe->second.direct ||
                    !preserved_probe_call(image,probe->first,*probe->second.direct,96)) caller_frame.reset();
            }
            if (caller_frame && code.partial.empty() && !check_outgoing_stack(*caller_frame))
                caller_frame.reset();
        }
        return caller_frame && caller_frame->begin==entry && caller_frame->body<=call->first &&
               caller_frame->end==*code.bound && space_at(call,*caller_frame,words);
    }

    // A locally consumed address can still be the next argument. Look
    // past the final moves, up to the preceding call or block boundary.
    bool next_argument_used(Iter call,unsigned count,unsigned uncertain) const {
        if (count>=std::size(win)) return false;
        const unsigned mask=bit(win[count]);
        bool earlier=false;
        unsigned possible=0;
        for (unsigned i=count;i<std::size(win);++i)
            if (uncertain&(1u<<i)) possible|=bit(win[i]);
        for (unsigned left=48;left && call!=code.ops.begin();--left) {
            if (call->second.incoming || !fallthrough(call)) break;
            const auto &[pc,op]=*--call;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) break;
            if (!visible_data(op.ins)) continue;
            // A literal POP can finish the ordinary competition scan.
            // Behind it, check all still-open ordinals for an actual
            // setter, even if an intervening position is forwarded.
            earlier|=op.literal_pop;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (inputs(v)&mask) return true;
                if (earlier && v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && (bit(v.reg.value)&possible)) return true;
            }
        }
        return false;
    }

    struct CompetingInputs {
        bool bit_copy=false;
        bool stack_reload=false;
        unsigned next=0;
    };

    bool confirm_scalar(Iter call,const WinCallTrial &trial,CallInputs &out,FunctionCode::KnownCall &site,
                        unsigned &work,unsigned &lookups,std::optional<CallPeers> &peers,bool padded) {
        if (!trial || !work || code.inferred || code.fragment || code.overlap || (!code.partial.empty() && !padded) ||
            (code.windowed ? !code.window_incoming : !code.bound)) return false;
        CallInputs candidate;
        for (auto width:trial.bits) {
            if (!width) break;
            candidate.bits[candidate.count++]=width;
        }
        candidate.stack=trial.stack;
        candidate.stack_floating=out.stack_floating;
        candidate.vectors=trial.vectors;
        candidate.required=trial.required;
        candidate.resolved=true;
        // Only this call site can supply a forwarded register or a
        // matching scalar XMM setup. A similar caller is insufficient.
        const auto regs=slots(image);
        const bool integer=!candidate.vectors && !candidate.stack[0];
        const unsigned required=integer ? (1u<<candidate.count)-1 : candidate.required;
        // The local and forwarding checks may prove different positions.
        const auto local=local_definitions(call,candidate,required|trial.relayed,true);
        const bool full=(local&required)==required;
        // A local definition already closes its ordinal. Reserve the
        // shared path budget for the remaining forwarded positions.
        const unsigned inherited=!full && !integer ? required&~(prepared(call,candidate,regs,local)|local) : 0;
        if (inherited) {
            // A subsequent stack read fixes the earlier ordinals. Do
            // not borrow entry values for a mandatory full setup, or
            // combine a bypassed assignment with another branch.
            if (!body || !candidate.stack[0] || trial.site_only || (required|candidate.vectors)==15u ||
                !code.partial.empty() || (!code.switches.empty() && !code.switch_edges_closed)) return false;
            const auto *origins=focused_origins(image,code,*body,call->first);
            if (!origins) return false;
            for (auto bits=inherited;bits;bits&=bits-1) {
                const auto i=static_cast<unsigned>(std::countr_zero(bits));
                const auto copy=origins->inputs[i];
                if ((copy&Copies::slot)!=i+1 || ((copy&Copies::narrow) && candidate.bits[i]>32)) return false;
            }
        }
        const auto count=static_cast<unsigned>(std::ranges::count_if(candidate.stack,
            [](auto width){return width!=0;}));
        // A physical caller can corroborate the observed prefix without
        // another function nearby. Demand a fresh last register for an
        // integer prefix, or a real setup in addition to the stack stores.
        // Pure forwarding, mixed bit copies and recursion still need peers.
        const auto relay=[&] {
            if (!trial.relayed) return true;
            if (integer && !local) return false;
            remaining=96;
            for (unsigned i=0;i<candidate.count;++i)
                if ((trial.relayed&~local&(1u<<i)) &&
                    !before(call,regs[i],bytes(candidate.bits[i]),true,10)) return false;
            return true;
        };
        // A caller with a verified alignment gap can still establish
        // a completely local, mixed register bank. Check stack depth
        // on every path and keep the stricter next-slot veto below.
        // Do not share this partial frame proof with ordinary calls.
        const auto area=[&] {
            if (!padded) return trial_area(call,count,full);
            if (!trial.site_only || !full || count || !candidate.vectors ||
                (candidate.required|candidate.vectors)!=15u || trial.relayed ||
                !code.jumps.empty() || (!code.switches.empty() && !code.switch_edges_closed) ||
                !frame_covers(call,0)) return false;
            if (!padded_checked) padded_checked=check_outgoing_stack(*caller_frame,&padded_areas);
            return *padded_checked && space_at(call,*caller_frame,0,&padded_areas);
        };
        const bool local_only=(trial.open() || inherited) && !trial.recursive && !trial.typed_setup &&
            call->second.direct && *call->second.direct!=entry &&
            (!integer || ((local|trial.relayed)&(1u<<(candidate.count-1)))) &&
            (!trial.site_only || !(candidate.required&~local)) &&
            area() &&
            (!count || candidate.vectors || local_definitions(call,candidate,15,true)) &&
            (!integer || !out.unresolved || !next_argument_used(call,candidate.count,out.unresolved)) && relay();
        if (!local_only && (trial.site_only || (integer && !full))) return false;
        FunctionCode::KnownCall evidence;
        // The same ordinal may still be live in the integer bank
        // when an XMM argument is forwarded through an opaque helper.
        // A competing GPR setter rules out this interpretation, even
        // if another instruction also reads the register as scratch.
        candidate.alternatives=candidate.vectors!=0;
        CompetingInputs conflict;
        if (other_preparation(call,candidate,regs,work,padded,!code.windowed,&evidence,&trial,&conflict)) return false;
        candidate.alternatives=false;
        if (trial.site_only && conflict.bit_copy) return false;
        // A local read does not dispose of a live argument. The callee
        // can exclude the next register itself, or distinct caller
        // frames must corroborate the same shorter layout.
        const bool open_next=conflict.next && (out.count<candidate.count || (conflict.next>>16) ||
            (out.unresolved&(1u<<candidate.count)));
        // An unchanged entry register has to match the same physical
        // bank in the callee or a group of independent callers.
        const bool need_peers=((trial.peers || inherited) && !local_only) || (inherited&~trial.relayed);
        if (need_peers || conflict.bit_copy || conflict.stack_reload || open_next) {
            if (!peers) {
                if (!lookups) return false;
                --lookups;
                peers=win64_trial_peers(image,*call->second.direct,trial,entry);
            }
            if (integer) {
                if (!peers->supports(candidate.count) || !(peers->repeated&(1u<<candidate.count)) ||
                    (peers->stack_seen && (!out.closed_stack || peers->unpaired_stack))) return false;
            } else if (count) {
                if (!peers->supports_stack(count)) {
                    // Count an additional runtime owner only when this site
                    // supplies the verified stack group and fresh integer
                    // assignments. Every gap in the callee needs an exact
                    // local setter, even after a joined definition.
                    if (!peers->matching_owner || peers->matching_owner==entry || peers->stack_seen>>count ||
                        candidate.vectors || conflict.bit_copy || !code.bound || code.inferred ||
                        code.windowed || code.overlap || code.fragment || !code.partial.empty() ||
                        !code.jumps.empty() || (!code.switches.empty() && !code.switch_edges_closed)) return false;
                    const auto owner=image.runtime_piece(call->first);
                    if (!owner || owner->entry!=entry || owner->begin!=entry ||
                        owner->entry_end!=owner->end || owner->handler_flags) return false;
                    const auto fresh=local_definitions(call,candidate,15,true);
                    if ((candidate.required&~fresh) || std::popcount(fresh)<2) return false;
                }
            } else if (!peers->scalar_repeated || peers->scalar_longer || peers->stack_seen) return false;
        }
        site.prepared=candidate.required;
        site.prepared_values=std::move(evidence.prepared_values);
        site.stack=candidate.stack;
        out=candidate;
        return true;
    }

    // Repeated stores can be register spills in several wrappers with
    // the same frame layout. Exclude slots read by the caller anywhere,
    // including across a branch or after another call. An escaped
    // address can designate the beginning of a multi-slot object.
    unsigned local_stack_slots() const {
        if (code.ops.size()>8192) return ~0u;
        const auto fp=checked_pointer_frame(image,entry,*code.bound,&code);
        constexpr unsigned slots=WinStackWidths{}.size();
        unsigned used=0;
        for (const auto &[ip,op]:code.ops) {
            if (ip<caller_frame->body || address_hint(op.ins)) continue;
            const bool address=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full(v.reg.value)==ZYDIS_REGISTER_RSP &&
                    v.actions==ZYDIS_OPERAND_ACTION_READ) return ~0u;
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                    (!address && !(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) ||
                    (!i && fixed_memory_assignment(op.ins,op.ops))) continue;
                if (v.mem.base!=ZYDIS_REGISTER_RSP && (!fp || v.mem.base!=ZYDIS_REGISTER_RBP)) continue;
                if (v.mem.index!=ZYDIS_REGISTER_NONE || op.ins.address_width!=64) return ~0u;
                auto pos=v.mem.disp.value;
                if (v.mem.base==ZYDIS_REGISTER_RBP) pos+=fp->bias;
                if (pos>=32+8*slots) continue;
                const auto first=pos<32 ? 0u : static_cast<unsigned>(pos-32)/8;
                if (address) {
                    used|=~0u<<first;
                    continue;
                }
                const auto end=pos+v.size/8;
                if (end<=32) continue;
                const auto limit=std::min(slots,static_cast<unsigned>(end-32+7)/8);
                used|=(~0u<<first)&((1u<<limit)-1);
            }
        }
        return used;
    }

    // A compiler can leave the last argument unused in the target
    // while every caller still prepares it. Keep this evidence local
    // to one complete call. It cannot extend a declared prototype.
    bool stack_suffix(Iter call,const WinCallTrial &trial,CallInputs &input,FunctionCode::KnownCall &site,
                      unsigned &work,unsigned &checks) {
        // An unresolved observation is not an unused suffix. In
        // particular, a late read after passing &slot to a helper
        // may consume only a value produced by the helper.
        if (input.stack_use.declared || input.stack_use.physical ||
            (input.stack_use.count && (input.stack_use.recheck || input.stack_use.check_return))) return false;
        if (!checks || !work || !body || input.encoded || input.alternatives || input.closed_stack ||
            input.bounded_body || input.caller_trial || trial.recursive || !code.partial.empty() ||
            !code.jumps.empty() || (!code.switches.empty() && !code.switch_edges_closed)) return false;
        auto longer=trial;
        if (!longer) {
            if (input.required || input.count!=4) return false;
            for (unsigned i=0;i<4;++i) longer.bits[i]=static_cast<std::uint8_t>(input.bits[i]);
            longer.stack=input.stack;
            longer.vectors=static_cast<std::uint8_t>(input.vectors);
        }
        if (std::ranges::find(longer.bits,0)!=longer.bits.end()) return false;
        const unsigned count=static_cast<unsigned>(std::ranges::find(longer.stack,0)-longer.stack.begin());
        if (count==longer.stack.size() || (private_slots && (*private_slots&(1u<<count)))) return false;
        const int offset=32+8*static_cast<int>(count);
        if (!outgoing_area(call,count+1)) return false;
        unsigned width=0;
        auto it=call;
        for (unsigned left=16;left && work;--left) {
            --work;
            if (it->second.incoming || it->second.non_branch_entry || it->second.remote_label ||
                !fallthrough(it)) break;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            if (pc<caller_frame->body || ins.meta.category==ZYDIS_CATEGORY_CALL) break;
            if (address_hint(ins) || ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) continue;
            if (!visible_data(ins) || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                ins.address_width!=64) break;
            for (unsigned j=0;j<ins.operand_count_visible;++j) {
                const auto &v=op.ops[j];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full(v.reg.value)==ZYDIS_REGISTER_RSP &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.base!=ZYDIS_REGISTER_RSP) continue;
                if (v.mem.index!=ZYDIS_REGISTER_NONE) return false;
                const auto off=v.mem.disp.value;
                if (off>=offset+8 || off+v.size/8<=offset) continue;
                if (j || width || off!=offset || !v.size || v.size>64) return false;
                if (!fixed_memory_assignment(ins,op.ops) &&
                    (v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                     (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.ops) && !stack_setcc(ins,v))))
                    return false;
                width=v.size;
            }
        }
        if (!width) return false;
        if (!private_slots) private_slots=local_stack_slots();
        if (*private_slots&(1u<<count)) return false;
        longer.stack[count]=static_cast<std::uint8_t>(width);
        longer.peers=true;
        --checks;
        std::optional peers=win64_trial_peers(image,*call->second.direct,longer,entry);
        if (peers->stack_seen!=(1u<<count) || !peers->supports_stack(count+1)) return false;
        CallDefinitions isolated(image,code,entry,body,window);
        return isolated.confirm_scalar(call,longer,input,site,work,checks,peers,false);
    }

    // Ordinary field writes and spills frequently separate two calls.
    // This is only a check for a preparation at the current site. Leave
    // the store in the body, even when it cannot supply an ABI input.
    bool separate_store(const FunctionOp &op,Iter call) {
        const auto &ins=op.ins;
        if (ins.address_width!=64 || ins.operand_count_visible!=2 ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
        const auto &dst=op.ops[0];
        if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.index!=ZYDIS_REGISTER_NONE ||
            dst.actions!=ZYDIS_OPERAND_ACTION_WRITE || !dst.size || dst.size>128 ||
            (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(ins,op.ops))) return false;
        const auto base=dst.mem.base;
        if (base==ZYDIS_REGISTER_RIP) return true;
        if (base!=ZYDIS_REGISTER_RSP)
            return base!=ZYDIS_REGISTER_RBP && win64_nonvolatile_gpr(base);
        const auto off=dst.mem.disp.value;
        if (!frame_slot(dst,ins.address_width) || off<0 || off>INT32_MAX ||
            !frame_covers(call,0) || off+dst.size/8>caller_frame->bytes) return false;
        // The home area is scratch. Preserve any write intersecting
        // the next argument, even if it also covers an adjacent local.
        return off>=40 || off+dst.size/8<=32 || prologue_save(op);
    }

    // A saved input might still reach an empty destructor. A fresh
    // return consumed by the caller distinguishes a getter from this
    // case. Walk the straight continuation only, up to the first use,
    // clobber or alternate entry. Do not count a self-zeroing idiom.
    bool consumes_result(Iter at) const {
        auto it=std::next(at);
        for (unsigned n=0;n<16 && it!=code.ops.end();++n,++it) {
            const auto &[pc,op]=*it;
            if (op.incoming || op.remote_label || op.non_branch_entry || !fallthrough(it)) break;
            if (op.as_flow(pc,image.pe.subsystem).flow!=Flow::Next) {
                // Calling through a returned pointer or vtable uses
                // that result before the call overwrites RAX.
                if (!op.direct && !op.linked() && op.ins.operand_count_visible==1 &&
                    (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL || op.ins.mnemonic==ZYDIS_MNEMONIC_JMP) &&
                    op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && (inputs(op.ops[0])&1)) return true;
                break;
            }
            if (address_hint(op.ins)) continue;
            if (!visible_data(op.ins)) break;
            // A memory exchange consumes the old accumulator even
            // though it also replaces it. Register exchanges alone
            // are merely transports and carry no such evidence.
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_XCHG && op.ins.operand_count_visible==2) {
                for (unsigned i=0;i<2;++i) {
                    const auto &v=op.ops[i];
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(v.reg.value)==0 &&
                        v.size>=32 && op.ops[1-i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        (op.ops[1-i].actions&ZYDIS_OPERAND_ACTION_WRITE)) return true;
                }
            }
            if (op.ins.operand_count_visible==2 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op.ops[0].reg.value==op.ops[1].reg.value && bit(op.ops[0].reg.value)==1 &&
                (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || op.ins.mnemonic==ZYDIS_MNEMONIC_CMP || zero(op)))
                break;
            bool killed=false;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (!(inputs(v)&1)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return true;
                if (v.reg.value!=ZYDIS_REGISTER_AH && (v.actions&ZYDIS_OPERAND_ACTION_READ) &&
                    !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return true;
                killed|=(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)!=0;
            }
            if (killed) break;
        }
        return false;
    }

    // No consumed arguments is weaker than a declared empty list.
    // Trace each predecessor to a previous call or the function entry.
    // Only computations already consumed by the caller before a branch
    // can explain a write in the integer bank. An assignment afterwards
    // or a short or conditional write still conflicts with the trial.
    bool empty_setup(Iter at,unsigned &shared,unsigned &alternatives,const CallInputs &layout) {
        // Many independent cold arms can share one large function.
        // Reserve a short walk per site so an earlier wide join cannot
        // use up the allowance for even a direct guard at a later call.
        unsigned budget=shared+80;
        const bool terminal=layout.empty_trial && !layout.closed_stack;
        const bool declared=layout.resolved && layout.encoded && !layout.corroborate && !layout.alternatives;
        unsigned left=32;
        // On a dedicated edge into a verified terminal routine, a setup
        // for the continuing arm is not part of the terminal block.
        const auto separate=[&](Iter test,U32 path) {
            if ((!terminal && !declared) || !test->second.direct || !flag_branch(test->second.ins))
                return false;
            const auto fall=test->first+test->second.ins.length;
            if (path!=fall && path!=*test->second.direct) return false;
            const auto other=path==fall ? *test->second.direct : fall;
            // Follow either successor to an independent continuation.
            // A diamond that merely rejoins before the same call proves
            // nothing. The backward walk checks its incoming arms too.
            std::array<U32,12> work{other};
            unsigned size=1;
            for (unsigned j=0;j<size;++j) {
                // First follow the linear continuation through direct
                // jumps. Alternate paths have a separate allowance.
                auto &allowance=j ? alternatives : budget;
                unsigned steps=j ? 20 : 40;
                auto it=code.ops.find(work[j]);
                while (it!=code.ops.end() && steps && allowance) {
                    if (it==test || it==at || it->first==path) break;
                    --allowance;
                    --steps;
                    const auto &[pc,op]=*it;
                    const auto flow=op.as_flow(pc,image.pe.subsystem).flow;
                    if (flow==Flow::Call) {
                        if (!op.linked() && (!op.direct || *op.direct!=pc+op.ins.length)) return true;
                        break;
                    }
                    if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET) return true;
                    if (op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.direct) {
                        it=code.ops.find(*op.direct);
                        continue;
                    }
                    if (flow==Flow::Conditional && op.direct && flag_branch(op.ins) && size<work.size() &&
                        std::find(work.begin(),work.begin()+size,*op.direct)==work.begin()+size)
                        work[size++]=*op.direct;
                    if (flow!=Flow::Conditional && flow!=Flow::Next) break;
                    if (++it==code.ops.end() || it->first!=pc+op.ins.length) break;
                }
            }
            return false;
        };
        std::optional<bool> consumed;
        const auto from_entry=[&](bool saved) {
            if (layout.empty_peers) return false;
            if (!saved) return true;
            if (!consumed) consumed=layout.fresh_result && consumes_result(at);
            return *consumed;
        };
        const auto scan=[&](auto &self,Iter pos,unsigned used,bool guarded,bool saved) -> bool {
            for (;;) {
                if (!left || !budget) return false;
                --left;
                --budget;
                const auto &[ip,current]=*pos;
                if (current.non_branch_entry || current.remote_label) return false;
                if (current.incoming) {
                    unsigned seen=0;
                    for (auto edge=edges_into(ip);edge!=edges.end() && edge->to==ip;++edge) {
                        const auto src=code.ops.find(edge->from);
                        if (src==code.ops.end() || !src->second.direct || !visible_data(src->second.ins) ||
                            (!separate(src,ip) && !self(self,src,used,guarded ||
                                src->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR,saved)))
                            return false;
                        seen+=edge->count;
                    }
                    if (seen!=current.incoming) return false;
                }
                if (!fallthrough(pos)) return current.incoming || (ip==entry && from_entry(saved));
                const auto &[before,op]=*--pos;
                const auto kind=op.as_flow(before,image.pe.subsystem).flow;
                if (kind==Flow::Call) return pos!=at && !op.no_return && !op.linked() &&
                    (!op.direct || *op.direct!=before+op.ins.length);
                const auto m=op.ins.mnemonic;
                if (address_hint(op.ins) || m==ZYDIS_MNEMONIC_VZEROUPPER) continue;
                if (!visible_data(op.ins)) return false;
                if (kind==Flow::Conditional && op.direct) {
                    if (separate(pos,ip)) return true;
                    guarded=true;
                    continue;
                }
                if (kind!=Flow::Next) return false;
                if (m==ZYDIS_MNEMONIC_SUB && op.ins.operand_count_visible==2 &&
                    op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RSP)
                    return from_entry(saved) && private_frame(pos).has_value();
                const bool spill=!layout.empty_peers && separate_store(op,at);
                if (!declared && op.ins.operand_count_visible==2 &&
                    op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (spill || preserved_destination(op.ops[0]))) {
                    const auto reg=op.ops[1].reg.value;
                    const auto lane=xmm_id(reg);
                    saved|=std::ranges::find(win,full(reg))!=std::end(win) || (lane>=0 && lane<4);
                }
                if (spill) continue;
                if (!guarded || layout.empty_peers) {
                    if (!scratch_step(op)) return false;
                    continue;
                }
                unsigned reads=0,writes=0;
                for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                    const auto &v=op.ops[i];
                    // The value of a pure comparison or copy can still
                    // pass unchanged. Only count computation or addressing.
                    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY ||
                        ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && v.size>=32 && !zero(op) &&
                         m!=ZYDIS_MNEMONIC_TEST && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_MOV))
                        reads|=inputs(v);
                    if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
                    const auto reg=full(v.reg.value);
                    const auto lane=xmm_id(v.reg.value);
                    if (reg==ZYDIS_REGISTER_RSP || (lane>=0 && lane<4)) return false;
                    const unsigned mask=bit(reg);
                    writes|=mask;
                    if (std::ranges::find(win,reg)==std::end(win)) continue;
                    if (v.size<32 || (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) || zero(op) ||
                        (m==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 &&
                         op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) return false;
                    const auto flags=op.ins.cpu_flags;
                    if (!(used&mask) && !(flags && (flags->modified&op.live_flags_after))) return false;
                }
                used=(used&~writes)|reads;
            }
        };
        const bool matched=scan(scan,at,0,false,false);
        shared=std::min(shared,budget);
        return matched;
    }

    bool other_preparation(Iter at,const CallInputs &inputs,std::span<const Reg> args,unsigned &budget,
                           bool padded_extent=false,bool follow_branches=false,
                           FunctionCode::KnownCall *site=nullptr,const WinCallTrial *trial=nullptr,
                           CompetingInputs *conflict=nullptr);
};

// A fresh write to another ABI register or the first outgoing stack
// slot can establish a layout conflict. Retain the physical sequence
// when a stack store initializes a temporary passed through a register.
// A compiler may interleave private spills relative to RBP with the
// outgoing argument group. If the base has crossed a call, require
// the physical allocation and frame bias to match the unwind record.
// This only proves separation, never a reaching argument or a value.
unsigned biased_frame_size(const Image &image,const FunctionCode &code,U32 base) {
    if (!base || base>240 || (base&15) || image.sysv_abi() || code.inferred ||
        code.windowed || !code.bound || code.ops.empty()) return 0;
    const auto frame=checked_pointer_frame(image,code.ops.begin()->first,*code.bound,&code);
    return frame && frame->bias==base ? frame->bytes : 0;
}

// Logical XOR has no element conversion. Compilers can use XORPS for
// a double sign change (or XORPD for a float). The immutable low mask
// must match the scalar width already established by the callee.
static bool scalar_sign_toggle(const Image &image,U32 ip,const FunctionOp &op,const XmmWrite &effect,unsigned bits) {
    const auto &ins=op.ins;
    const auto need=bits==32 ? 1u : 3u;
    if ((bits!=32 && bits!=64) || !effect.known || effect.masked || op.names || (effect.affected&need)!=need ||
        (ins.operand_count_visible!=2 && ins.operand_count_visible!=3)) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_VXORPS:
    case ZYDIS_MNEMONIC_XORPD: case ZYDIS_MNEMONIC_VXORPD:
    case ZYDIS_MNEMONIC_PXOR: case ZYDIS_MNEMONIC_VPXOR: break;
    default: return false;
    }
    const auto &src=op.ops[ins.operand_count_visible-1];
    if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.size!=128) return false;
    const auto addr=xref::static_address(image,ip,ins,src);
    return addr && image.readonly_section(*addr,16) &&
           image.fixed_word(*addr,bits)==(std::uint64_t{1}<<(bits-1));
}

bool CallDefinitions::other_preparation(Iter at,const CallInputs &layout,std::span<const Reg> args,unsigned &budget,
                                        bool padded_extent,bool follow_branches,FunctionCode::KnownCall *site,const WinCallTrial *trial,
                                        CompetingInputs *conflict) {
    const bool sysv=image.sysv_abi();
    const auto al=sysv && !layout.encoded ? bit(ZYDIS_REGISTER_RAX) : 0u;
    unsigned extra=al,pointers=0;
    if (!layout.encoded) for (auto reg:args.subspan(layout.count)) extra|=bit(reg);
    else if (layout.count<args.size()) extra=bit(args[layout.count]);
    // A matching encoded layout has fixed integer classes. An extra
    // receiver or result-storage pointer consumes the next integer
    // slot, or the first stack slot after the integer bank fills.
    const bool stack=!layout.encoded || layout.count==args.size();
    for (unsigned i=0;i<layout.count;++i) {
        if (layout.vectors&(1u<<i)) extra|=bit(args[i]);
        else if (layout.bits[i]==64) pointers|=bit(args[i]);
    }
    const auto lane=[&](Reg r) {
        if (r==ZYDIS_REGISTER_AH) return 0u;
        const auto integer=bit(r)&extra;
        if (layout.encoded) return integer;
        const auto kind=ZydisRegisterGetClass(r);
        if (kind!=ZYDIS_REGCLASS_XMM && kind!=ZYDIS_REGCLASS_YMM && kind!=ZYDIS_REGCLASS_ZMM) return integer;
        const auto slot=ZydisRegisterGetId(r);
        return slot>=0 && slot<(sysv ? 8 : 4) && !(layout.vectors&(1u<<slot)) ? 1u<<(16+slot) : 0u;
    };
    struct Preparation {
        unsigned used=0,covered=0,changed_pointers=0,typed_slots=0;
        unsigned stack_needed=0,vectors_needed=0;
        // A complete reaching write can settle a partial update. Only
        // an independent final assignment can rule out a competing XMM.
        unsigned settled_gpr=0,partial_gpr=0,assigned_gpr=0;
        PreparedArguments::Path sources;
        unsigned stack_read=0;
        bool stack_write=false,stack_address=false;
        bool spill_blocked=false,hidden_writes=false;
        unsigned first_overlap=48;
        bool conflict() const { return stack_needed || vectors_needed || partial_gpr || (stack_write && !stack_address); }
    };
    // Win64 uses one ordinal for both banks. A vector consumed by
    // this caller can be scratch when a complete GPR write and an
    // independent callee read agree on the same integer position.
    const bool mixed=trial && trial->vectors && !layout.encoded && layout.resolved &&
                     !sysv && !padded_extent && !code.windowed;
    unsigned stack_count=0;
    while (stack_count<layout.stack.size() && layout.stack[stack_count]) ++stack_count;
    const auto first=sysv ? 0 : 32+8*int(stack_count);
    // A local read of the next position does not kill its value. Carry
    // this distinction through the same predecessor walk as the setters.
    const bool open=trial && trial->open() && !sysv;
    const unsigned next=open && layout.count<args.size() ?
        bit(args[layout.count]) | (1u<<(16+layout.count)) : 0u;
    std::optional<PreparedArguments> facts;
    std::optional<U32> frame_base,allocation;
    bool indirect_store=false;
    // Normalize aliases only for a verified stack prefix. For a
    // register-only call a local at RBP may be a saved register or
    // an object, not evidence of an otherwise unseen stack group.
    const auto frame_offset=[&](const Preparation &flow) -> U32 {
        if (!stack_count || !body || flow.hidden_writes ||
            (flow.changed_pointers&bit(ZYDIS_REGISTER_RBP))) return 0;
        if (!frame_base) {
            const auto *point=focused_frames(image,code,*body,at->first);
            frame_base=point ? point->base : 0;
        }
        return (*frame_base&FrameCopies::saved) ? 0 : *frame_base;
    };
    if (site && (stack_count || (layout.vectors && !site->incomplete))) facts.emplace(layout.stack);
    std::array<std::optional<Reload>,3> reloads;
    std::optional<unsigned> carried,local_gpr;
    const bool spills=stack && layout.closed_stack && !layout.bounded_body && !layout.caller_trial &&
        !padded_extent && !code.overlap && !code.windowed && !code.fragment;
    // Once all incoming values have been recorded, the remaining
    // walk only checks for competing preparations. Different arms of
    // a diamond often reach the same branch again with the same state.
    // Keep at most one proof per identical state. A longer lookback
    // covers a shorter one, never the other way around.
    struct Visit {
        U32 ip;
        unsigned used,covered,pointers,settled,assigned,flags,overlap,typed;
        bool operator==(const Visit &) const = default;
    };
    struct Check { Visit visit; unsigned left; };
    std::array<Check,12> checked;
    unsigned visits=0;
    const auto redundant=[&](U32 ip,const Preparation &f,unsigned left) {
        const unsigned flags=f.stack_read<<4 | unsigned(f.stack_address)<<1 |
            unsigned(f.hidden_writes)<<2 | unsigned(f.spill_blocked)<<3;
        const unsigned watched=mixed ? ~0u : pointers | (stack_count && body ? bit(ZYDIS_REGISTER_RBP) : 0);
        const Visit here{ip,f.used,f.covered,f.changed_pointers&watched,f.settled_gpr,f.assigned_gpr,
                         flags,f.first_overlap,f.typed_slots};
        for (unsigned i=0;i<visits;++i) {
            auto &prior=checked[i];
            if (prior.visit!=here) continue;
            if (prior.left>=left) return true;
            prior.left=left;
            return false;
        }
        if (visits<checked.size()) checked[visits++]={here,left};
        return false;
    };
    unsigned work=follow_branches ? branch_preparation_budget : preparation_budget;
    // A wide join can have all inputs in hand when the remaining
    // predecessor checks hit the limit. Allow only conflict checks
    // within the original instruction lookback. Do not take another
    // call's allowance or extend a pending argument across a loop.
    unsigned extra_paths=follow_branches && (stack_count || layout.vectors) ? branch_preparation_budget*2 : 0;
    const auto scan=[&](auto &self,Iter pos,unsigned left,Preparation flow) -> bool {
        // A partial or conditional GPR write still needs an earlier full
        // definition on each path, just like an outstanding scalar or slot.
        // Keep the same per-branch and per-function work bounds.
        while ((left || flow.stack_needed || flow.vectors_needed || flow.partial_gpr) && pos!=code.ops.begin()) {
            if (work) {
                if (!budget) return true;
                --work;
                --budget;
            } else {
                if (!left || !extra_paths || flow.stack_needed || flow.vectors_needed ||
                    flow.partial_gpr || flow.stack_write) return true;
                --extra_paths;
            }
            if (left) --left;
            const auto &[after,current]=*pos;
            if (current.non_branch_entry || current.remote_label) return true;
            // Never resolve a pending store, partial write or scalar
            // producer by following a back edge to the same question.
            if (follow_branches && (current.incoming || current.ins.meta.category==ZYDIS_CATEGORY_COND_BR) &&
                !(flow.stack_needed|flow.vectors_needed|flow.partial_gpr|flow.sources.pending) &&
                !flow.stack_write && redundant(after,flow,left)) return false;
            if (current.incoming) {
                unsigned n=0;
                for (auto e=edges_into(after);e!=edges.end() && e->to==after;++e) {
                    const auto from=code.ops.find(e->from);
                    if (from==code.ops.end()) return true;
                    auto branch=flow;
                    if (!visible_data(from->second.ins)) {
                        branch.changed_pointers=pointers;
                        branch.hidden_writes=true;
                        if (facts) branch.sources.finish(*facts);
                    }
                    if (self(self,from,left,branch)) return true;
                    n+=e->count;
                }
                if (n!=current.incoming) {
                    if (n>current.incoming || flow.conflict() || flow.stack_write ||
                        !clear_predecessors(after,current.incoming-n,left,stack,lane)) return true;
                    if (facts) flow.sources.finish(*facts);
                }
            }
            if (!fallthrough(pos)) {
                if (current.incoming) return false;
                break;
            }
            const auto &[ip,op]=*--pos;
            const auto kind=op.as_flow(ip,image.pe.subsystem).flow;
            if (kind==Flow::Call) break;
            if (kind!=Flow::Next) {
                if (!visible_data(op.ins)) {
                    flow.changed_pointers=pointers;
                    flow.hidden_writes=true;
                    if (facts) flow.sources.finish(*facts);
                }
                continue;
            }
            if (address_hint(op.ins) || op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROUPPER) continue;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(op.ins.mnemonic)) {
                if (flow.vectors_needed) return true;
                flow.hidden_writes=true;
                if (facts) flow.sources.finish(*facts);
            }
            if (stack && op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ins.operand_count_visible==2 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64 &&
                op.ins.address_width==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                op.ops[1].mem.index==ZYDIS_REGISTER_NONE) {
                const auto reg=bit(op.ops[0].reg.value);
                bool passed=(reg&pointers&~flow.changed_pointers)!=0;
                // A local object's address can itself be a stack argument.
                // Follow only a pending full-width store on this path. A
                // later assignment kills the source even if its name recurs.
                if (!passed && reg && !op.names && !padded_extent && layout.resolved &&
                    !layout.caller_trial && !layout.bounded_body) {
                    for (auto mask=flow.sources.pending&~flow.sources.vectors;mask;mask&=mask-1) {
                        const auto i=std::countr_zero(mask);
                        if (flow.sources.source[i]==reg && layout.stack[i]==64 && flow.sources.writes[i]==64) {
                            passed=true;
                            break;
                        }
                    }
                }
                const auto &src=op.ops[1].mem;
                if (passed && src.base==ZYDIS_REGISTER_RSP && src.disp.value==first) flow.stack_address=true;
                if (passed && src.base==ZYDIS_REGISTER_RBP) {
                    if (const auto offset=frame_offset(flow);offset && src.disp.value+offset==first)
                        flow.stack_address=true;
                }
            }
            if (!visible_data(op.ins)) {
                flow.changed_pointers=pointers;
                flow.spill_blocked=true;
                flow.hidden_writes=true;
                if (facts) flow.sources.finish(*facts);
                if ((padded_extent && stack) || flow.stack_needed || flow.vectors_needed) {
                    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
                    const auto operands=data_operands(image,ip,op,scratch);
                    if (!operands.data() || std::ranges::any_of(operands,[&](const auto &v) {
                        return v.visibility==ZYDIS_OPERAND_VISIBILITY_HIDDEN &&
                               (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                               (v.type==ZYDIS_OPERAND_TYPE_MEMORY || (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                (full(v.reg.value)==ZYDIS_REGISTER_RSP || (flow.vectors_needed && xmm_id(v.reg.value)>=0))));
                    })) return true;
                }
            }
            unsigned read=0,written=0,candidates=0;
            bool frame_change=false;
            for (unsigned n=0;n<op.ins.operand_count_visible;++n) {
                const auto &v=op.ops[n];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto position=lane(v.reg.value);
                    if (!zero(op) && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) {
                        if (!mixed || !(position>>16) ||
                            xmm_use_lanes(op.ins,op.ops,std::countr_zero(position)-16)!=15) read|=position;
                    }
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                        if (facts) flow.sources.written(*facts,layout.stack,image,ip,op,n);
                        if (mixed && !n && !position && direct_definition(op) &&
                            !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) && (v.size>=32 || low_register(v))) {
                            const auto reg=full(v.reg.value);
                            const auto i=static_cast<unsigned>(std::ranges::find(args,reg)-args.begin());
                            if (i<layout.count && !(flow.changed_pointers&bit(reg)) &&
                                (v.size>=32 || v.size>=layout.bits[i])) flow.assigned_gpr|=1u<<i;
                        }
                        if (trial && trial->open() && stack_count && !position) {
                            // A final partial register update needs a
                            // reaching definition for the remaining bytes.
                            const auto reg=full(v.reg.value);
                            if (const auto it=std::ranges::find(args,reg);it!=args.end()) {
                                const auto i=static_cast<unsigned>(it-args.begin());
                                const auto mask=1u<<i;
                                if (!(flow.settled_gpr&mask)) {
                                    if (!(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) &&
                                        (v.size>=32 || (v.size>=layout.bits[i] && low_register(v)))) {
                                        flow.settled_gpr|=mask;
                                        flow.partial_gpr&=~mask;
                                    } else flow.partial_gpr|=mask;
                                }
                            }
                        }
                        if (flow.vectors_needed) {
                            const auto id=xmm_id(v.reg.value);
                            if (id>=0 && id<4 && (flow.vectors_needed&(1u<<id))) {
                                // A memory MOVSS also clears the upper lanes.
                                // That does not prepare a double argument.
                                const auto need=layout.bits[id]==32 ? 1u : 3u;
                                const auto effect=xmm_write(op.ins,op.ops,need);
                                if (n || (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return true;
                                if (!xmm_argument_write(op.ins,effect,layout.bits[id],false) &&
                                    (trial || sysv || !layout.resolved || layout.unresolved || layout.encoded ||
                                     layout.alternatives || layout.caller_trial ||
                                     !scalar_sign_toggle(image,ip,op,effect,layout.bits[id]))) return true;
                                // A pair of raw bit copies does not by itself
                                // establish a float. Keep the local width proof
                                // and require two independent typed callers.
                                if (trial && (trial->typed_setup&(1u<<id)) &&
                                    !xmm_argument_write(op.ins,effect,layout.bits[id],true)) {
                                    if (!conflict) return true;
                                    conflict->bit_copy=true;
                                }
                                // The path check has already found this
                                // lane's reaching write. Merge exact bits
                                // across all paths, including signed zero.
                                if (facts) flow.sources.floating(*facts,FunctionCode::KnownCall::xmm_base+id,
                                    image,ip,op,layout.bits[id],effect);
                                // A typed load can consume the opposing GPR
                                // as its address. A later setter still vetoes.
                                if (mixed && !flow.hidden_writes && op.ins.address_width==64 &&
                                    op.ins.operand_count_visible==2 && op.ops[1].size==layout.bits[id] &&
                                    xmm_load_copy(op.ins,op.ops) && xmm_argument_write(op.ins,effect,layout.bits[id],true) &&
                                    op.ops[1].mem.base==args[id] && op.ops[1].mem.index==ZYDIS_REGISTER_NONE &&
                                    op.ops[1].mem.segment!=ZYDIS_REGISTER_FS && op.ops[1].mem.segment!=ZYDIS_REGISTER_GS)
                                    flow.covered|=bit(args[id]);
                                // Record a typed final write only for an independently
                                // consumed scalar. A raw bit copy can be a variadic pair.
                                if (mixed && !trial->open() && !(trial->typed_setup&(1u<<id)) &&
                                    xmm_argument_write(op.ins,effect,layout.bits[id],true))
                                    flow.typed_slots|=bit(args[id]);
                                flow.vectors_needed&=~(1u<<id);
                            }
                        }
                        written|=position;
                        flow.changed_pointers|=bit(v.reg.value);
                        // SysV AL can carry the variadic vector count. Other
                        // RAX assignments alone are ordinary scratch work.
                        if (!(position&al) || (n==0 && op.ins.operand_count_visible==2 &&
                            (zero(op) || (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                             op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.value.u<=8))))
                            candidates|=position;
                        frame_change|=full(v.reg.value)==ZYDIS_REGISTER_RSP;
                    }
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    read|=inputs(v)&extra;
                    if (!stack) continue;
                    const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
                    auto offset=v.mem.disp.value;
                    const bool exact=frame_slot(v,op.ins.address_width);
                    if (!exact || v.mem.base!=ZYDIS_REGISTER_RSP) {
                        if (!write) continue;
                        // A known RBP coordinate can also contradict a
                        // completed layout. Check the first extra slot
                        // independently of the order of the stores.
                        const auto delta=exact && v.mem.base==ZYDIS_REGISTER_RBP ? frame_offset(flow) : 0;
                        if (!delta) {
                            if (stack_count && !sysv && !layout.encoded &&
                                v.mem.base!=ZYDIS_REGISTER_RIP) indirect_store=true;
                            if (flow.stack_needed) {
                                if (!frame_base || !(*frame_base&FrameCopies::saved) ||
                                    !exact || v.mem.base!=ZYDIS_REGISTER_RBP || flow.hidden_writes ||
                                    (flow.changed_pointers&bit(ZYDIS_REGISTER_RBP)) ||
                                    !v.size || v.size%8 || v.size>128 || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                                    (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(op.ins,op.ops))) return true;
                                const auto base=*frame_base&~FrameCopies::saved;
                                if (!allocation) allocation=biased_frame_size(image,code,base);
                                const auto slot=offset+base;
                                if (!*allocation || slot<first+8 || slot+v.size/8>*allocation) return true;
                            }
                            flow.spill_blocked=true;
                            continue;
                        }
                        offset+=delta;
                    }
                    if (write && (flow.stack_needed || spills) && (!v.size || op.ins.mnemonic==ZYDIS_MNEMONIC_BTS ||
                        op.ins.mnemonic==ZYDIS_MNEMONIC_BTC || op.ins.mnemonic==ZYDIS_MNEMONIC_BTR)) {
                        if (flow.stack_needed) return true;
                        flow.spill_blocked=true;
                    }
                    // Unwind data proves the purpose of the store only.
                    // If additional incoming argument registers are live
                    // here, this could still forward an unread suffix.
                    if (write && !n && !flow.used && !flow.hidden_writes && layout.closed_stack &&
                        !padded_extent && prologue_save(op)) continue;
                    if (write && flow.stack_needed && offset<first && offset+v.size/8>32) {
                        // The closest reaching write must cover the complete
                        // observed scalar on this path, at the same RSP.
                        if (offset<32 || offset%8) return true;
                        const auto slot=static_cast<unsigned>((offset-32)/8);
                        if (v.size>64) {
                            // One unmasked copy can prepare adjacent scalar
                            // positions. Require complete ABI slots within
                            // the independently observed group. Do not
                            // publish a scalar value for an unknown lane.
                            if (n || v.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
                                offset+v.size/8>first || v.size%64 ||
                                !xmm_store_copy(op.ins,op.ops) || op.ops[1].size!=v.size ||
                                prologue_save(op)) return true;
                            const auto mask=((1u<<(v.size/64))-1u)<<slot;
                            if (facts) for (auto set=mask&flow.stack_needed;set;set&=set-1)
                                facts->record(std::countr_zero(set),{});
                            flow.stack_needed&=~mask;
                        } else if (flow.stack_needed&(1u<<slot)) {
                            if (n || v.size<layout.stack[slot]) return true;
                            if (!fixed_memory_assignment(op.ins,op.ops) &&
                                ((op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !stack_setcc(op.ins,v) &&
                                  (v.size!=layout.stack[slot] || !xmm_store_copy(op.ins,op.ops))) ||
                                 v.actions!=ZYDIS_OPERAND_ACTION_WRITE)) return true;
                            if (facts) flow.sources.store(*facts,ip,op,slot,layout.stack[slot],
                                                          flow.changed_pointers,flow.hidden_writes);
                            // A GPR can supply an outgoing stack slot
                            // while the actual register input at that
                            // ordinal comes from XMM. Only the closest
                            // full store on this path covers that use.
                            if (trial && layout.vectors && op.ins.operand_count_visible==2 &&
                                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
                                flow.covered|=bit(op.ops[1].reg.value)&extra;
                            flow.stack_needed&=~(1u<<slot);
                        }
                    }
                    // Two independent dword saves may share one ABI
                    // slot. A later write blocks only overlapping bytes.
                    if (write && spills && offset>32 && offset<flow.first_overlap)
                        flow.first_overlap=static_cast<unsigned>(offset);
                    if (write && spills && offset<=32 && offset+v.size/8>32) {
                        const bool save=!flow.spill_blocked && offset==32 && n==0 &&
                            (v.size==32 || v.size==64 || v.size==128) && 32u+v.size/8<=flow.first_overlap;
                        flow.spill_blocked=true;
                        // A reload alone does not exclude a fifth argument.
                        // Keep both physical moves and relax only this store
                        // when the callee also ruled out stack inputs.
                        if (save) {
                            auto &reload=reloads[v.size/64]; // 32, 64 and 128 bits
                            if (!reload) reload=stack_reload(image,code,at,32,v.size);
                            if (reload->matches(op)) continue;
                        }
                    }
                    if (padded_extent) {
                        if (!v.size || offset>=first+8 || offset+v.size/8<=first) continue;
                    } else if (layout.caller_trial) {
                        // Evidence from another caller cannot classify
                        // a stack store here as a private temporary.
                        if (offset+v.size/8<=first) continue;
                        if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return true;
                        continue;
                    // An 8- or 16-bit store in the next slot is still a
                    // competing preparation for an open layout.
                    } else if (open && layout.count==args.size()) {
                        if (!v.size || offset>=first+8 || offset+v.size/8<=first) continue;
                        // A right-justified value starts at the low byte.
                        // An adjacent local can share the upper bytes
                        // unless a reload spans the start of the slot.
                        if (offset>first && (!write || offset-first>=flow.stack_read)) continue;
                    } else if (offset!=first || (v.size<32 && !open)) continue;
                    if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
                        if (padded_extent) return true;
                        if (open && layout.count==args.size() && flow.stack_read) {
                            if (!conflict) return true;
                            conflict->stack_reload=true;
                        }
                        flow.stack_write|=!flow.stack_read;
                    }
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && offset<=first) {
                        const auto bytes=static_cast<unsigned>(offset+v.size/8-first);
                        flow.stack_read=std::max(flow.stack_read,bytes);
                    }
                }
            }
            // Walking backwards, these uses precede the final XMM
            // setter or supply it directly. Later integer assignments
            // have already vetoed this path. A mere MOV is ambiguous.
            if (flow.typed_slots && !flow.hidden_writes && (read&flow.typed_slots)) {
                unsigned consumed=0;
                switch (op.ins.mnemonic) {
                case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
                    if (op.live_flags_after) consumed=read;
                    break;
                case ZYDIS_MNEMONIC_CVTSI2SS: case ZYDIS_MNEMONIC_CVTSI2SD:
                case ZYDIS_MNEMONIC_VCVTSI2SS: case ZYDIS_MNEMONIC_VCVTSI2SD:
                    consumed=read;
                    break;
                default:
                    for (unsigned i=0;i<op.ins.operand_count_visible;++i)
                        if (op.ops[i].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA)
                            consumed|=inputs(op.ops[i]);
                }
                flow.covered|=flow.typed_slots&consumed&~written;
            }
            // An encoded prefix may still have an alternative ABI
            // position. Reading that register for local work does not
            // stop the same value from reaching the call in that slot.
            const unsigned consumed=mixed && !flow.hidden_writes ?
                ((flow.assigned_gpr&~(layout.vectors|layout.required))<<16)&flow.used : 0;
            auto excluded=flow.covered|((layout.alternatives || layout.caller_trial) ? consumed : flow.used);
            if (conflict) conflict->next|=next&candidates&flow.used&~flow.covered;
            // The integer setter can precede the consumed XMM scratch.
            // Ask for it only on an actual conflict, never across a join.
            if (mixed && !flow.hidden_writes && layout.alternatives) {
                const auto scratch=((candidates&flow.used&~excluded)>>16)&~(layout.vectors|layout.required);
                if (scratch) {
                    if (!local_gpr) local_gpr=local_definitions(at,layout,15u&~(layout.vectors|layout.required));
                    excluded|=(scratch&*local_gpr)<<16;
                }
            }
            if (const auto suspect=candidates&~excluded) {
                if (!layout.closed_stack || layout.corroborate || layout.encoded || layout.caller_trial ||
                    !layout.resolved || layout.vectors || layout.stack[0] ||
                    flow.hidden_writes || !op.ins.operand_count_visible ||
                    op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size<32 ||
                    (op.ops[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE) ||
                    lane(op.ops[0].reg.value)!=suspect) return true;
                if (!carried) carried=carried_temporaries(at,extra);
                if (suspect&~*carried) return true;
            }
            flow.used=(flow.used&~written)|read;
            flow.covered|=written;
            // The old stack boundary still ends the search for optional
            // extra positions. Cross a balanced pair when a required
            // stack store, XMM setter or full-width GPR is outstanding.
            if ((op.literal_pop && !flow.stack_needed && !flow.vectors_needed && !flow.partial_gpr) ||
                frame_change || op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH || op.ins.mnemonic==ZYDIS_MNEMONIC_POP) {
                // With an open extent, a different RSP epoch can place an
                // earlier write in the outgoing slot. Only the entry's
                // own private allocation ends this part of the proof.
                if (padded_extent && stack && !private_frame(pos)) return true;
                break;
            }
            if (!left && facts && flow.sources.pending && !flow.conflict() && code.partial.empty())
                flow.sources.older_literals(*facts,image,code,ip);
        }
        if (facts) flow.sources.finish(*facts);
        // A byte written at the next stack position may initialize a
        // local passed by address. The address can be copied through a
        // saved register or prepared before the current basic block.
        if (flow.stack_write && !flow.stack_address && pointers && body && !sysv &&
            !flow.stack_needed && !flow.vectors_needed && !flow.partial_gpr && !padded_extent &&
            !layout.caller_trial && !layout.alternatives && layout.resolved) {
            if (const auto *frames=focused_frames(image,code,*body,at->first)) {
                for (unsigned i=0;i<layout.count;++i) {
                    if ((pointers&bit(args[i])) && (frames->offsets[i]&~FrameCopies::saved)==unsigned(first)) {
                        flow.stack_address=true;
                        break;
                    }
                }
            }
        }
        return flow.conflict();
    };
    Preparation initial;
    initial.stack_needed=(1u<<stack_count)-1;
    initial.vectors_needed=layout.vectors;
    if (scan(scan,at,stack_count || layout.vectors ? 16 : 10,initial)) return true;
    // The ordinary backwards check may have completed the last slot
    // before seeing a write through a temporary frame alias.
    if (indirect_store && stack_calls.extra(image,code,entry,window,at->first,layout)) return true;
    if (facts) {
        using Value=PreparedArguments::Value;
        for (unsigned i=0;i<stack_count;++i) {
            auto &v=facts->values[i];
            const auto pc=facts->stores[i];
            if (facts->store_bits[i] && pc && pc!=UINT32_MAX &&
                (v.kind==Value::Missing || v.kind==Value::Register)) {
                if (v.kind==Value::Missing) v={Value::Store,0,facts->store_bits[i]};
                v.writer=pc;
            }
            // Never widen a numeric fact. At joins the low bytes may
            // agree while the rest of an otherwise equal-size store differs.
            if (facts->store_bits[i]>layout.stack[i] &&
                (v.kind==Value::Missing || v.kind==Value::Register))
                v.write_bits=facts->store_bits[i];
        }
        if (std::ranges::any_of(facts->values,[](const auto &v) {return v.kind!=Value::Missing || v.write_bits;}))
            site->prepared_values=std::make_shared<PreparedArguments::Values>(facts->values);
    }
    return false;
}

// The bounded target proof cannot see every callee stack access. Require
// a stable caller stack from a private allocation through this call.
bool bounded_call_preparation(const Image &image,const FunctionCode &code,U32 entry,
                              decltype(FunctionCode::ops)::const_iterator at) {
    if (!code.bound || !code.partial.empty() || code.windowed || code.fragment || code.inferred ||
        at->second.incoming || at->second.non_branch_entry || image.sysv_abi()) return false;
    auto it=code.ops.begin();
    if (it->first!=entry || it==at || it->second.incoming || it->second.non_branch_entry) return false;
    const auto begin=it;
    if (it->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) ++it;
    if (it==at || (it!=begin && begin->first+begin->second.ins.length!=it->first)) return false;
    const auto &frame=it->second;
    if (frame.incoming || frame.non_branch_entry || frame.ins.mnemonic!=ZYDIS_MNEMONIC_SUB ||
        frame.ins.operand_count_visible!=2 || frame.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        frame.ops[0].reg.value!=ZYDIS_REGISTER_RSP || frame.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        frame.ops[1].imm.value.u<32 || frame.ops[1].imm.value.u>4096 ||
        (frame.ops[1].imm.value.u&15)!=8) return false;
    auto next=std::uint64_t(it->first)+frame.ins.length;
    unsigned remaining=24;
    for (++it;it!=at && remaining;--remaining,++it) {
        const auto &[ip,op]=*it;
        if (ip!=next || op.incoming || op.non_branch_entry || !visible_data(op.ins) ||
            op.as_flow(ip,image.pe.subsystem).flow!=Flow::Next) return false;
        next+=op.ins.length;
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto kind=ZydisRegisterGetClass(v.reg.value);
                if (full(v.reg.value)==ZYDIS_REGISTER_RSP ||
                    ((kind==ZYDIS_REGCLASS_XMM || kind==ZYDIS_REGCLASS_YMM || kind==ZYDIS_REGCLASS_ZMM) &&
                     ZydisRegisterGetId(v.reg.value)<4)) return false;
            } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                       (!frame_slot(v,op.ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP ||
                        v.mem.disp.value<0 || v.mem.disp.value+v.size/8>32)) return false;
        }
    }
    return it==at && next==at->first;
}

// Padding may follow a returning call at the end of a runtime extent.
// Verify the exact gap to an independent entry. This only establishes the
// absence of another local edge in the gap; the caller body remains partial.
bool padded_call_extent(const Image &image,const FunctionCode &code,U32 entry) {
    if (image.sysv_abi() || !code.bound || code.resume_rva || code.switch_limited ||
        code.partial!="extent ends at fall-through") return false;
    const auto &[last,op]=*code.ops.rbegin();
    if (std::uint64_t(last)+op.ins.length!=*code.bound || op.ins.mnemonic!=ZYDIS_MNEMONIC_NOP) return false;
    return padded_runtime_exit(image,entry,*code.bound);
}
} // namespace

StackContinuation stack_continuation(const Image &image,const FunctionCode &code,U32 pc,U32 writer,
                                     unsigned offset,unsigned bits) {
    const auto call=code.ops.find(pc);
    if (call==code.ops.end() || call->second.no_return || code.overlap || code.fragment) return {};
    const auto load=stack_reload(image,code,call,offset,bits);
    if (!load.bits) return {};
    const auto save=code.ops.find(writer);
    if (save==code.ops.end() || !load.matches(save->second)) return StackContinuation::Read;
    const auto &dst=save->second.ops[0];
    if (load.destination!=save->second.ops[1].reg.value ||
        !frame_slot(dst,save->second.ins.address_width) || dst.mem.base!=ZYDIS_REGISTER_RSP ||
        dst.mem.disp.value!=offset) return StackContinuation::Read;
    return StackContinuation::Restored;
}

bool guarded_stack_reload(const Image &image,const FunctionCode &code,U32 pc,U32 writer,
                          unsigned offset,unsigned bits,int frame_base) {
    if (!writer || writer>=pc || code.windowed || code.overlap || code.fragment ||
        !code.local_dispatch_closed() ||
        !code.partial.empty() || (bits!=32 && bits!=64)) return false;
    const auto save=code.ops.find(writer),call=code.ops.find(pc);
    if (save==code.ops.end() || call==code.ops.end() || call->second.no_return) return false;
    const auto &store=save->second;
    if (store.ins.operand_count_visible!=2 || !frame_slot(store.ops[0],store.ins.address_width) ||
        store.ops[0].size!=bits) return false;
    const auto &dst=store.ops[0];
    if (dst.mem.base==ZYDIS_REGISTER_RBP && frame_base<0) return false;
    const auto disp=std::int64_t(offset)-(dst.mem.base==ZYDIS_REGISTER_RBP ? frame_base : 0);
    if (dst.mem.disp.value!=disp) return false;
    const auto next=[&](auto it) {
        return it!=code.ops.end() && !it->second.incoming && !it->second.remote_label &&
            !it->second.non_branch_entry && !it->second.indirect_entry && call_fallthrough(image,code,it);
    };
    auto test=std::next(call);
    if (!next(test)) return false;
    const auto &copy=test->second;
    if (copy.ins.mnemonic==ZYDIS_MNEMONIC_MOV && copy.ins.operand_count_visible==2 &&
        copy.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && copy.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        full(copy.ops[0].reg.value)!=ZYDIS_REGISTER_RSP &&
        full(copy.ops[0].reg.value)!=dst.mem.base && full(copy.ops[0].reg.value)!=ZYDIS_REGISTER_RAX &&
        (copy.ops[1].reg.value==ZYDIS_REGISTER_RAX || copy.ops[1].reg.value==ZYDIS_REGISTER_EAX)) {
        ++test;
        if (!next(test)) return false;
    }
    const auto &op=test->second;
    const auto &a=op.ops[0],&b=op.ops[1];
    if (op.ins.operand_count_visible!=2 || a.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (a.reg.value!=ZYDIS_REGISTER_EAX && a.reg.value!=ZYDIS_REGISTER_RAX) ||
        !((op.ins.mnemonic==ZYDIS_MNEMONIC_TEST && b.type==ZYDIS_OPERAND_TYPE_REGISTER &&
           b.reg.value==a.reg.value) || (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
           b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !b.imm.value.u))) return false;
    const auto branch=std::next(test);
    if (!next(branch) || !branch->second.direct || !branch->second.destination ||
        (branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JZ &&
         branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ &&
         branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JS &&
         branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNS)) return false;
    const auto load=stack_reload(image,code,branch,disp,bits,dst.mem.base,true);
    return load.bits==bits && load.matches(store) && load.destination==store.ops[1].reg.value;
}

bool padded_runtime_exit(const Image &image,U32 entry,U32 end,U32 last,unsigned length) {
    if (std::uint64_t(last)+length!=end) return false;
    ZydisDecodedInstruction ins;
    return intel_decoder().read(image.at(last,true),ins,nullptr) &&
        ins.mnemonic==ZYDIS_MNEMONIC_NOP && ins.length==length &&
        padded_runtime_exit(image,entry,end);
}

bool padded_runtime_exit(const Image &image,U32 entry,U32 end) {
    const auto own=image.runtime_piece(entry);
    if (!own || own->entry!=entry || own->begin!=entry || own->end!=end) return false;
    auto ip=std::uint64_t{end};
    const auto limit=ip+64;
    const auto &decoder=intel_decoder();
    for (;ip<limit && ip<image.pe.image_size;) {
        FunctionOp next;
        const auto addr=static_cast<U32>(ip);
        if (!decoder.read(image.at(addr,true),next.ins,nullptr)) return false;
        if (const auto piece=image.runtime_piece(addr)) {
            return piece->entry==addr && piece->begin==addr &&
                ip+next.ins.length<=piece->end &&
                next.as_flow(addr,image.pe.subsystem).flow==Flow::Next &&
                next.ins.meta.category!=ZYDIS_CATEGORY_INTERRUPT &&
                next.ins.meta.category!=ZYDIS_CATEGORY_SYSCALL &&
                next.ins.meta.category!=ZYDIS_CATEGORY_SYSTEM && next.ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN;
        }
        if (next.ins.mnemonic!=ZYDIS_MNEMONIC_NOP || ip+next.ins.length>limit) return false;
        ip+=next.ins.length;
    }
    return false;
}

namespace {
Signature open_call_signature(const Image &image,U32 target,bool dwarf,bool pdb) {
    if (image.debug && (image.symbols || image.pdb || !image.input_path)) return signature(image,target);
    Signature result;
    // Inspect an open source without initializing another source for an
    // observed call.
    auto other=DebugTypes::EntryEvidence::Unavailable;
    if (dwarf) image.debug->lookup(image,target,nullptr,nullptr,false,&result.evidence);
    if (pdb) image.pdb->lookup(image,target,nullptr,nullptr,&other);
    result.evidence=std::max(result.evidence,other);
    return result;
}

// The call walkers share register definitions, path joins and stack
// aliases. Expose a matched PUSH/POP as [rsp-8]=imm; dst=imm for
// this pass only. Keep both instruction addresses and lengths. The
// cached assembly, entry state and subsequent queries use the originals.
class StackImmediates {
    struct Pair {
        FunctionOp *push,*pop;
        ZydisDecodedOperand literal;
        ZyanU8 push_count,pop_count;
    };
    std::vector<Pair> pairs;

    void match(FunctionOp &push,FunctionOp &pop) {
        pairs.push_back({&push,&pop,push.ops[0],push.ins.operand_count,pop.ins.operand_count});
        auto source=push.ops[0];
        source.id=1;
        source.size=64;
        source.imm.value.u=pushed_number(push);
        for (auto *op:{&push,&pop}) {
            op->ins.mnemonic=ZYDIS_MNEMONIC_MOV;
            op->ins.meta.category=ZYDIS_CATEGORY_DATAXFER;
            op->ins.operand_count=op->ins.operand_count_visible=2;
            op->ops[1]=source;
        }
        auto &slot=push.ops[0];
        slot={};
        slot.visibility=ZYDIS_OPERAND_VISIBILITY_EXPLICIT;
        slot.actions=ZYDIS_OPERAND_ACTION_WRITE;
        slot.size=64;
        slot.type=ZYDIS_OPERAND_TYPE_MEMORY;
        slot.mem.type=ZYDIS_MEMOP_TYPE_MEM;
        slot.mem.segment=ZYDIS_REGISTER_SS;
        slot.mem.base=ZYDIS_REGISTER_RSP;
        slot.mem.disp.has_displacement=true;
        slot.mem.disp.value=-8;
        pop.literal_pop=true;
    }
public:
    void apply(const Image &image,FunctionCode &code) {
        for (auto it=code.ops.begin();it!=code.ops.end();++it) {
            auto &push=it->second;
            if (!pushed_literal(push.ins,push.ops) || push.names || push.folded) continue;
            auto next=std::next(it);
            auto end=it->first+push.ins.length;
            for (unsigned left=8;left && next!=code.ops.end() && next->first==end;++next,--left) {
                auto &op=next->second;
                if (op.incoming || op.non_branch_entry || op.remote_label || op.names || op.folded) break;
                if (popped_gpr(op.ins,op.ops)) {
                    match(push,op);
                    it=next;
                    break;
                }
                if (op.as_flow(next->first,image.pe.subsystem).flow!=Flow::Next ||
                    !between_stack_copies(op.ins,op.ops)) break;
                end+=op.ins.length;
            }
        }
    }
    ~StackImmediates() {
        for (const auto &[push,pop,literal,pushed,popped]:pairs) {
            push->ins.mnemonic=ZYDIS_MNEMONIC_PUSH;
            push->ins.meta.category=ZYDIS_CATEGORY_PUSH;
            push->ins.operand_count=pushed;
            push->ops[0]=literal;
            pop->ins.mnemonic=ZYDIS_MNEMONIC_POP;
            pop->ins.meta.category=ZYDIS_CATEGORY_POP;
            pop->ins.operand_count=popped;
            pop->literal_pop=false;
            push->ins.operand_count_visible=pop->ins.operand_count_visible=1;
            push->ops[1]=pop->ops[1]={};
        }
    }
};

// A register exit with a checked stack teardown is disjoint from
// the preceding ordinary call path. Whole-body and focused views
// must agree on which local writes they can rely on.
static bool local_call_writes(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!body.call_exits && !code.windowed && !code.partial.empty() && code.bound && !code.ops.empty()) {
        body.call_exits=restored_caller_writes(image,code) ||
            (!code.overlap && !code.fragment && !code.resume_rva && !code.switch_limited &&
             !code.switches.empty() && code.jumps.empty() && switch_call_writes(image,code.switches,code.partial,
                                                       code.ops.begin()->first,*code.bound));
    }
    return body.call_exits.value_or(false);
}

// Layout and presentation have separate gates. A known callee may read
// registers even when the caller's surrounding paths are incomplete.
void observed_calls(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry,
                    std::span<const KnownCalls *const> checked={},std::span<const U32> roots={},
                    const CallWindow *view=nullptr) {
    if (image.project || code.overlap || code.ops.empty()) return;
    const bool unwind=!roots.empty();
    StackImmediates pairs;
    if (body.has_immediate_push && !unwind && !image.sysv_abi() && !code.fragment && !code.windowed &&
        code.bound && !code.inferred && code.local_branches_known() && code.partial.empty()) pairs.apply(image,code);
    const auto args=slots(image);
    const bool dwarf=image.debug && image.debug->available();
    const bool pdb=image.pdb && image.pdb->available();
    struct Layout {
        CallInputs input;
        std::optional<CallPeers> peer_support,trial_support;
        std::optional<bool> fixed_bank;
    };
    std::map<U32,Layout> layouts;
    CallDefinitions definitions(image,code,entry,
        !unwind && !code.inferred && !code.windowed && code.bound && !image.sysv_abi() ? &body : nullptr,
        code.window_incoming ? view : nullptr);
    // A loop with several incoming edges can use the whole local scan.
    // Give each site its own allowance independent of how many calls
    // follow it. Count failed attempts toward the overall work bound.
    unsigned other_budget=observed_site_limit*branch_preparation_budget;
    // Trials already pay for a local proof and a bounded peer lookup.
    // Keep those charges independent of ordinary sites. Otherwise one
    // newly recovered hot target can suppress hundreds of later calls.
    unsigned trial_work=observed_site_limit*branch_preparation_budget,trial_lookups=24;
    unsigned checks=96,literal_checks=96,metadata_checks=4,sites=observed_site_limit;
    // Bound target discovery separately from per-call work. Repeated
    // calls to one helper must not displace later distinct targets.
    // After the site budget, require an independently checked trial
    // or a closed layout with local proof.
    const bool reuse_layout=!image.sysv_abi() && code.bound && !code.inferred && !code.fragment &&
        !code.windowed && code.partial.empty() && !unwind && !code.resume_rva;
    const bool window_inputs=code.window_incoming && !image.sysv_abi() && !code.overlap;
    unsigned peer_checks=24,scalar_imports=32,import_work=1024,empty_work=1024;
    unsigned empty_alternatives=1024,empty_lookups=8,empty_peer_work=512;
    unsigned suffix_work=4096,suffix_checks=24;
    std::optional<bool> padded_extent,restored_exits;
    const auto verified_tail=[&] {
        if (!padded_extent) padded_extent=padded_call_extent(image,code,entry);
        return *padded_extent;
    };
    const auto allows=[&](U32 target,const CallInputs &input) {
        if (!dwarf && !pdb) return true;
        const Signature *declaration=nullptr;
        for (const auto *calls:checked) {
            const auto known=calls->cache.find(target);
            if (known!=calls->cache.end()) {
                declaration=&known->second;
                break;
            }
        }
        Signature local;
        if (!declaration) {
            if (!metadata_checks) return false;
            --metadata_checks;
            local=open_call_signature(image,target,dwarf,pdb);
            declaration=&local;
        }
        if (declaration->evidence==DebugTypes::EntryEvidence::Absent) return true;
        if (input.stack[0] || input.vectors) return false;
        // A compatible, independently checked declaration can support
        // physical input display even if its result is unused or unknown.
        return !declaration->name.empty() && declaration->count==input.count && declaration->widths==input.bits;
    };
    // A recovered switch can introduce dozens of distinct targets.
    // First finish every call to layouts already admitted. Use only
    // the remaining site and preparation budgets for deferred rows,
    // so fresh targets never displace later uses of known helpers.
    constexpr auto target_limit=48u;
    const bool defer=!image.sysv_abi() && code.bound && !code.inferred && !code.fragment &&
        !code.windowed && !unwind;
    std::vector<BodyRow *> deferred;
    const auto rows=body.rows.size();
    for (std::size_t i=0;i<rows+deferred.size();++i) {
        const bool late=i>=rows;
        if (late && !sites) break;
        if (!sites && !code.windowed && (!reuse_layout || (!other_budget && !trial_work))) break;
        auto &row=late ? *deferred[i-rows] : body.rows[i];
        const bool setup=row.kind==BodyRowKind::CallSetup;
        if (row.region!=RegionForm::None ||
            (!setup && row.kind!=BodyRowKind::Statement && row.kind!=BodyRowKind::ShortAssembly) ||
            !row.op || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL) continue;
        const auto &op=*row.op;
        if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) continue;
        if (op.direct) {
            if (op.ins.length!=5 || !op.ins.raw.imm[0].is_relative) continue;
        } else if (!sites || image.sysv_abi() || op.linked() ||
                   op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ops[0].mem.base!=ZYDIS_REGISTER_RIP ||
                   !image.import_directory.present) continue;
        const bool recursive=op.direct && *op.direct==entry && !image.sysv_abi() && code.bound && !code.inferred &&
            !code.fragment && !code.windowed && !op.remote_label && code.ops.begin()->first==entry;
        if (op.direct && !recursive && (op.linked() || code.ops.contains(*op.direct))) continue;
        const auto begin=code.ops.find(row.rva);
        if (begin==code.ops.end()) continue;
        const auto count=setup ? unsigned(row.count) : 0u;
        const auto call=std::next(begin,count);
        if (call==code.ops.end() || &call->second!=&op || (op.direct && *op.direct==call->first+5) ||
            code.transfers.contains(call->first)) continue;
        const auto prior=code.known_calls.find(call->first);
        if (prior!=code.known_calls.end() && prior->second.count) continue;
        auto saved=layouts.end();
        const bool reused=!sites && reuse_layout;
        CallInputs input;
        std::string imported;
        if (op.direct) {
            saved=layouts.find(*op.direct);
            if (saved==layouts.end()) {
                if (layouts.size()>=target_limit && !late) {
                    if (defer && sites && deferred.size()<observed_site_limit) deferred.push_back(&row);
                    continue;
                }
                if (layouts.size()>=2*target_limit || (!sites && !reused)) continue;
                input=call_inputs(image,*op.direct);
                if ((input.count || input.resolved) && !allows(*op.direct,input)) input={};
                saved=layouts.emplace(*op.direct,Layout{input,{},{},{}}).first;
            } else input=saved->second.input;
        } else {
            imported=ordinary_import_target_name(image,call->first,op.ins,op.ops[0]);
            if (imported.empty()) continue;
            input=scalar_import_inputs(imported);
            if (input.vectors) {
                if (!scalar_imports) continue;
            } else {
                if (unwind || op.no_return || op.remote_label || code.automatic_types ||
                    prior!=code.known_calls.end() || code.windowed || code.fragment) continue;
                input=win64_header_inputs(imported,WinStackWidths{}.size());
                if (!input.resolved || (setup && !input.count)) continue;
            }
        }
        if (input.unsupported_vectors) continue;
        const auto reused_vectors=input.reused_slot_vectors;
        if (!sites && !reused) {
            const bool local=window_inputs && ((trial_work && (input.trial || input.stack_use)) || (other_budget && input.resolved &&
                !input.alternatives && (input.stack[0] || input.vectors || (input.encoded && !input.required))));
            if ((setup && !window_inputs) || (!local && !input.caller_trial)) continue;
        }
        auto site=prior==code.known_calls.end() ? FunctionCode::KnownCall{} : prior->second;
        const bool fixed_import=!op.direct && !input.vectors;
        if (fixed_import) {
            if (!definitions.stack_calls.imported(image,code,entry,call->first,site)) continue;
            if (!input.count) {
                site.name="iat["+imported+"]";
                code.known_calls.emplace(call->first,std::move(site));
                row.kind=BodyRowKind::ForwardCall;
                continue;
            }
        }
        const bool named_layout=input.encoded || input.stack_use.declared;
        const bool padded_inputs=!code.partial.empty() && !unwind && !recursive && !code.windowed &&
            !code.inferred && !code.fragment && code.ops.begin()->first==entry && !op.remote_label &&
            !op.incoming && !op.non_branch_entry && (input.trial || input.stack[0] || input.vectors) && verified_tail();
        const bool recursive_trial=recursive && input.trial.recursive && code.partial.empty() &&
            !code.overlap && code.jumps.empty() && (code.switches.empty() || code.switch_edges_closed) &&
            !op.non_branch_entry && (!op.incoming || !input.trial.peers);
        if (!input.count && !input.trial && !input.stack[0] && !input.audit_empty_vectors &&
            !input.ambiguous_empty && (input.empty_trial ||
             (input.resolved && input.closed_stack && !input.unresolved &&
              !image.sysv_abi() && definitions.frame_covers(call,0)) ||
             (input.empty_peers && definitions.outgoing_area(call,0))) &&
            code.bound && !code.inferred && !code.fragment && (!code.windowed || code.window_incoming) &&
            !unwind && !code.resume_rva && !setup && op.direct && !recursive && !dwarf && !pdb &&
            prior==code.known_calls.end() &&
            (code.local_branches_known() || (!code.overlap && !code.separate_cleanup &&
             code.breakpoints!=FunctionCode::Breakpoints::Rejoined &&
             (input.closed_stack || (input.empty_trial && code.jumps.empty() && code.switches.empty())))) &&
            definitions.empty_setup(call,input.empty_peers ? empty_peer_work : empty_work,
                                    empty_alternatives,input)) {
            bool accepted=true;
            if (input.empty_peers) {
                auto &support=saved->second.trial_support;
                if (!support) {
                    if (!empty_lookups) continue;
                    --empty_lookups;
                    support=win64_call_peers(image,*op.direct,&input.trial);
                }
                if ((support->counts&~1u) || support->stack_seen) continue;
                if (!support->counts) {
                    // The target window may not reach the caller.
                    // Only an empty declaration can request a full
                    // remote projection after the register audit.
                    const auto symbol=win64_site_encoding(image,*op.direct);
                    if (symbol.incompatible || !symbol.layout || symbol.layout->count) continue;
                }
                accepted=(support->repeated&1)!=0;
            }
            if (accepted) {
                site.observed=true;
                code.known_calls.emplace(call->first,std::move(site));
                row.kind=BodyRowKind::ForwardCall;
                continue;
            }
        }
        // One consumed register followed by untouched slots is a common
        // open prefix. Keep the candidate local to this instruction.
        auto trial=input.trial;
        // A cleanup may call a recursive helper whose first pointer
        // is handed back unchanged while a later register is consumed.
        // The physical trial can require local setters for such gaps.
        // A landing pad cannot borrow them from an ordinary caller.
        // Keep the layout unresolved and let fresh_setup below check
        // all assignments up to each real root or returning call.
        if (unwind && op.direct && !recursive && !dwarf && !pdb && !image.sysv_abi() &&
            !setup && !input.resolved && !input.encoded && !input.unresolved && !input.alternatives &&
            !input.bounded_body && !input.entry_reads && !input.stack[0] && !input.vectors &&
            input.count>1 && input.count<std::size(win) && trial.site_only && trial.required &&
            !trial.peers && !trial.recursive && !trial.typed_setup && !trial.stack[0] && !trial.vectors &&
            !trial.relayed && !trial.forwardable && !trial.bits[input.count] &&
            input.bits[input.count-1] && !(trial.required>>(input.count-1))) {
            const auto frame=image.fixed_stack_allocation(call->first);
            bool matches=frame && frame->outgoing()>=32;
            for (unsigned j=0;j<input.count && matches;++j) {
                const auto width=trial.bits[j];
                matches=(width==32 || width==64) && (input.bits[j]==width ||
                    (!input.bits[j] && (trial.required&(1u<<j))));
            }
            if (matches) {
                input.caller_trial=true;
                input.required|=trial.required;
                std::copy_n(trial.bits.begin(),input.count,input.bits.begin());
            }
        }
        if (op.direct && !trial && input.caller_trial && !input.encoded && !input.required && !input.vectors &&
            !input.stack[0] && input.count && input.count<std::size(win) && !image.sysv_abi() && !recursive &&
            !unwind && !dwarf && !pdb && definitions.trial_area(call,0,true)) {
            for (unsigned i=0;i<input.count;++i) trial.bits[i]=static_cast<std::uint8_t>(input.bits[i]);
            trial.peers=true;
        }
        bool confirmed=op.direct && trial && (!recursive || recursive_trial) && !unwind && !dwarf && !pdb &&
            definitions.confirm_scalar(call,trial,input,site,trial_work,trial_lookups,
                                       saved->second.trial_support,padded_inputs);
        if (recursive && !confirmed && !unwind && !dwarf && !pdb && !op.no_return &&
            !op.incoming && !op.non_branch_entry && !code.overlap && code.partial.empty() &&
            code.jumps.empty() && code.switches.empty() && input.count && input.count<=4 &&
            (input.resolved || trial) && !input.closed_stack && !input.encoded && !input.vectors &&
            !input.stack[0] && !trial.stack[0] && !input.bounded_body && !input.entry_reads &&
            trial_work>win64_read_limit) {
            // The reduction walk verifies *each* self edge, including
            // its private saves and arithmetic result consumer. Never
            // publish the site's evidence as a recursive prototype.
            --trial_work;
            const auto frame=image.runtime_piece(entry);
            if (frame && !frame->handler_flags && frame->end==*code.bound) {
                const auto reads=cached_stack_reads(image,entry,trial_work);
                const auto use=win64_register_use(image,entry,input,reads);
                if (use.valid && use.self_scalar && use.count==input.count) {
                    input={};
                    input.count=use.count;
                    std::copy_n(use.bits.begin(),use.count,input.bits.begin());
                    confirmed=input.closed_stack=input.resolved=true;
                }
            }
        }
        confirmed|=fixed_import;
        const bool extension=op.direct && !confirmed && !unwind && !recursive && !dwarf && !pdb &&
            !image.sysv_abi() && !code.windowed && !code.inferred;
        if (extension && !input.resolved)
            confirmed=definitions.stack_suffix(call,trial,input,site,suffix_work,suffix_checks);
        // Keep the cheap local proof first. The caller data flow is
        // shared by all unresolved stack sites in this body. In
        // particular a missing bank may leave no ordinary count yet.
        const bool stack_candidate=op.direct && !confirmed && !unwind && !dwarf && !pdb &&
            !image.sysv_abi() && !code.inferred && (input.stack_use || input.trial.stack[0] || input.stack[0]);
        bool bound=stack_candidate && !input.resolved &&
            definitions.stack_calls.bind(image,code,entry,view,call->first,input,site);
        confirmed|=bound;
        // Reuse the caller-wide join for the register bank only
        // when a shorter proof is insufficient. Do not transfer a
        // site-specific result to any other call or named prototype.
        const bool register_candidate=op.direct && !confirmed && !unwind && !dwarf && !pdb &&
            !image.sysv_abi() && !code.inferred && !recursive && prior==code.known_calls.end() &&
            !input.stack[0] && !input.trial.stack[0] && !input.stack_use.count;
        const auto bind_registers=[&] {
            const bool result_used=!input.count && input.closed_stack &&
                !setup && definitions.consumes_result(call);
            return definitions.stack_calls.bind_registers(image,code,entry,view,call->first,input,site,setup,result_used);
        };
        if (register_candidate && (!input.resolved || !input.count) && bind_registers()) {
            bound=confirmed=true;
            if (!input.count) {
                code.known_calls.emplace(call->first,std::move(site));
                row.kind=BodyRowKind::ForwardCall;
                continue;
            }
        }
        if (reused && !confirmed && (!other_budget || !input.resolved || !input.count || input.required ||
            input.unresolved || input.alternatives || input.bounded_body || input.encoded ||
            input.corroborate || input.caller_trial)) continue;
        if (recursive && (!input.resolved || input.unresolved || !input.count ||
            (!input.encoded && (input.bounded_body || input.required || !code.partial.empty())))) continue;
        if (input.count>args.size() || (!input.count && !(input.encoded && input.resolved))) continue;
        if (op.direct && !reused && !confirmed && !setup && !dwarf && !pdb && !input.vectors &&
            definitions.forwards_extra(call,input,*op.direct))
            input.bits[input.count++]=64;
        site.count=input.count;
        site.vectors=input.vectors;
        site.entry_reads=0;
        site.negative_literals=0;
        site.observed=true;
        if (!confirmed) site.prepared=definitions.prepared(call,input,args);
        // Qualified members with identical owner and arguments can
        // forward a receiver the target itself never reads. Require
        // the entire original bank on every predecessor. An omitted
        // this cannot come from a fresh or unrelated scratch register.
        if (!setup && !confirmed && !unwind && !recursive && !dwarf && !pdb && !code.windowed &&
            code.partial.empty() && !code.fragment && !code.inferred && op.direct &&
            input.encoded && input.resolved && input.required==1 && !site.prepared &&
            win64_same_member_inputs(image,entry,*op.direct,input,trial_work)) {
            const auto *from=focused_origins(image,code,body,call->first);
            bool original=from!=nullptr;
            for (unsigned j=0;j<input.count && original;++j) original=from->inputs[j]==j+1;
            if (original) input.required=0;
        }
        const bool open_caller=!code.partial.empty() || code.windowed || code.fragment;
        const bool padded=padded_inputs && (confirmed || input.stack[0] || input.vectors);
        const bool local_gap=open_caller && !unwind && !code.fragment && !code.windowed &&
            !code.inferred && !input.encoded && !input.stack[0] && !input.vectors && !input.bounded_body &&
            !input.required && code.ops.begin()->first==entry && !op.remote_label && verified_tail();
        // A complete teardown also separates a register jump from
        // earlier local preparations. Do not propagate constants across
        // an unresolved jump or infer where it leads.
        if (input.caller_trial && !unwind && !restored_exits && code.partial=="unresolved indirect jump" &&
            code.ops.begin()->first==entry) restored_exits=restored_register_exits(image,code);
        const bool fresh=op.direct && (sites || !setup) && (input.caller_trial || (input.resolved && input.count &&
            ((unwind && !input.encoded) ||
             (open_caller && input.count<args.size() && (input.encoded ||
                (input.corroborate && !input.bounded_body && !input.required))) ||
             (input.encoded && (input.required&~site.prepared))))) &&
            definitions.fresh_setup(call,input,*op.direct,peer_checks,saved->second.peer_support,roots,
                                    local_gap || (input.caller_trial && restored_exits.value_or(false)));
        if (!sites && !reused && !fresh && !window_inputs) continue;
        if (fresh) site.prepared|=input.required;
        const auto missing=input.required&~site.prepared;
        auto used=args.first(input.count);
        auto widths=input.bits;
        for (unsigned i=0;i<input.count;++i) {
            if (input.bits[i] && !(missing&(1u<<i))) site.inputs|=1u<<i;
        }
        // The operand of this decoded CALL and the closed target layout
        // can establish physical inputs independently of another path
        // in the caller. A terminal breakpoint can also leave all local
        // predecessors known, so the usual extra-position check applies.
        const bool local_call=!setup && code.bound && !code.windowed && !code.fragment &&
            !input.required && !op.incoming && !op.non_branch_entry;
        const bool local_inputs=local_call && ((!input.corroborate && (input.encoded || code.partial!="interrupt transfer")) ||
                                               code.local_branches_known());
        const bool tail=local_call && !local_inputs && input.resolved && !input.alternatives &&
                        (local_gap || (input.encoded && verified_tail()));
        // A named Win64 target can independently establish every physical
        // register even when an unrelated exit leaves the caller open.
        // A full bank requires an unambiguous fixed declaration, since an
        // optional receiver can shift a parameter onto the stack. Retain
        // the check for an outgoing stack argument in other_preparation.
        // This proves locations only, never values from an unseen edge.
        const auto fixed_bank=[&] {
            if (!op.direct || image.sysv_abi() || !input.corroborate || !input.resolved) return false;
            auto &fixed=saved->second.fixed_bank;
            if (!fixed) {
                const auto encoding=call_input_encoding(image,*op.direct);
                fixed=!encoding.incompatible && encoding.layout && !encoding.layout->optional_object &&
                    encoding.layout->count==args.size() &&
                    std::equal(input.bits.begin(),input.bits.end(),encoding.layout->bits.begin());
            }
            return *fixed;
        };
        const bool register_layout=open_caller && (local_call || unwind) && !image.symbols && !code.inferred &&
            input.encoded && input.count && !input.alternatives && !input.required && !input.bounded_body &&
            !op.remote_label && code.ops.begin()->first==entry && (input.count<args.size() || fixed_bank());
        // A split renderer retains incoming counts for the whole graph.
        // Local predecessor checks fail closed if any edge starts in
        // another window. Never treat the window start as a definition.
        const bool local_window=window_inputs && input.resolved && !unwind && !recursive &&
            !input.alternatives && !input.bounded_body && !code.inferred && !op.remote_label &&
            (confirmed || input.stack[0] || input.vectors || (input.encoded && !input.required));
        site.incomplete=(!(fresh && input.caller_trial) && (!input.resolved || input.unresolved)) ||
                        site.inputs!=(1u<<input.count)-1 ||
                        ((input.stack[0] || input.vectors) && !local_window && !padded &&
                            (!code.bound || open_caller || code.inferred || unwind || (recursive && !confirmed))) ||
                        (open_caller && !(local_inputs || tail || register_layout || fresh || local_window || padded)) ||
                        (input.bounded_body && !bounded_call_preparation(image,code,entry,call));
        if (open_caller) site.forwarded={};
        if (bound) site.incomplete=!input.resolved;
        const bool partial_stack=site.incomplete && input.stack[0] && !input.resolved && code.bound &&
            !open_caller && !code.inferred && !unwind && !recursive;
        if (!confirmed && (!site.incomplete || partial_stack) && !fresh && (!input.encoded || input.corroborate)) {
            const bool follow_branches=image.sysv_abi() ?
                code.partial.empty() && input.encoded && input.count<args.size() : !code.windowed && !code.fragment;
            if (definitions.other_preparation(call,input,args,other_budget,tail || padded,follow_branches,&site)) {
                // An opaque helper can leave just the observed integer
                // prefix. Proving that it overwrites the remaining slots
                // must not discard a valid independent caller proof.
                // Try that proof only after the ordinary check failed.
                site.incomplete=true;
                if (op.direct && !open_caller && !unwind && !recursive && !image.sysv_abi() && !input.encoded &&
                    input.resolved && input.corroborate && !input.required && !input.unresolved &&
                    !input.bounded_body && !input.vectors && !input.stack[0] &&
                    input.count && input.count<args.size()) {
                    auto trial=input;
                    trial.caller_trial=true;
                    if (definitions.fresh_setup(call,trial,*op.direct,peer_checks,saved->second.peer_support,roots,false))
                        site.incomplete=false;
                }
            } else site.stack=input.stack;
        }
        if (extension && !confirmed && site.incomplete && input.resolved && input.count==4 && !input.unresolved &&
            !input.required && input.vectors==trial.vectors &&
            definitions.stack_suffix(call,trial,input,site,suffix_work,suffix_checks)) {
            confirmed=true;
            site.incomplete=false;
            site.inputs=15;
            widths=input.bits;
        }
        if (stack_candidate && !confirmed && site.incomplete && input.resolved && input.count==4 &&
            input.stack[0] && definitions.stack_calls.bind(image,code,entry,view,call->first,input,site)) {
            confirmed=true;
            widths=input.bits;
        }
        // A shifted declaration can be corroborated for individual
        // registers even when the stack setup remains incomplete.
        if (site.incomplete && input.corroborate && input.stack[0] && !site.stack[0]) {
            auto trial=input;
            trial.required=site.inputs&~site.prepared&~site.vectors;
            site.prepared|=definitions.prepared(call,trial,args);
        }
        if (register_candidate && !confirmed && site.incomplete && input.resolved && input.count &&
            input.count==saved->second.input.count && bind_registers()) {
            confirmed=true;
            bound=true;
            widths=input.bits;
            used=args.first(input.count);
        }
        if (input.vectors && site.incomplete && !bound) continue;
        if (!site.incomplete) site.stack_floating=input.stack_floating;
        if (!op.direct) {
            site.name="iat["+imported+"]";
            site.show_target=false;
        }
        // A fixed import already establishes the positions. Optionally
        // supply exact values from the usual all-predecessor walk.
        if (input.encoded && input.vectors && !input.corroborate && !open_caller && import_work)
            definitions.other_preparation(call,input,args,import_work,false,true,&site);
        if (!site.inputs && (site.incomplete || setup)) continue;
        const auto leading=setup ? (row.entry_inputs>>update_shift)&3u : 0u;
        site.sequence_setup=setup && (row.entry_inputs>>prefix_shift);
        unsigned ordered=0,supplied=0,assigned=0,replaceable=0;
        // Reversed pure register assignments may be shown in ABI order.
        // Check dependencies in both directions, including LEA bases.
        bool independent=!leading && !site.sequence_setup && !image.sysv_abi() && !row.entry_inputs;
        bool reversed=false,stack_assignment=false;
        unsigned setup_reads=0,setup_writes=0;
        FunctionCode::KnownCall::Literals literal_writes;
        for (auto it=begin;it!=call;) {
            const auto group=it==begin && leading ? leading : 1u;
            const auto &move=std::next(it,group-1)->second;
            const auto &dst=move.ops[0];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER) {
                // Keep the write explicit. A single independent store can
                // occupy its argument position without repeating the slot
                // and every register assignment ahead of the call.
                if (independent && !site.incomplete && !stack_assignment && site.stack[0] &&
                    group==1 && move.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    frame_slot(dst,move.ins.address_width) && dst.mem.base==ZYDIS_REGISTER_RSP &&
                    dst.mem.disp.value==32 && dst.size==site.stack[0]) {
                    stack_assignment=true;
                    const auto source=inputs(move.ops[1])|inputs(dst);
                    independent=!(source&setup_writes);
                    setup_reads|=source;
                } else site.sequence_setup=true;
                it=std::next(it,group);
                continue;
            }
            const auto reg=full(dst.reg.value);
            const auto pos=std::find(used.begin(),used.end(),reg);
            if (pos==used.end() || (input.vectors&(1u<<(pos-used.begin())))) {
                site.sequence_setup=true;
                if (image.sysv_abi() && reg==ZYDIS_REGISTER_RAX) site.incomplete=true;
                it=std::next(it,group);
                continue;
            }
            const auto index=static_cast<unsigned>(pos-used.begin());
            // A physical setter can supply a wider value than the part
            // consumed by an anonymous callee. Keep the submitted value.
            auto &width=widths[index];
            if (!input.encoded && width) width=std::max<unsigned>(width,dst.size);
            assigned|=1u<<index;
            if (snapshot_covers(dst.size,width)) supplied|=1u<<index;
            if (!site.incomplete && !site.sequence_setup && checks && !move.names && dst.size>=32) {
                --checks;
                if (dead_from(image,code,call->first+op.ins.length,reg)) site.omit|=bit(reg);
            }
            const bool kept=!(site.omit&bit(reg));
            if (width!=dst.size && kept) site.sequence_setup=true;
            bool read=false,address=false,flags=false;
            for (unsigned n=0;n<group;++n,++it) {
                const auto &step=it->second;
                address|=step.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
                read|=step.ins.mnemonic!=ZYDIS_MNEMONIC_LEA && step.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
                if (const auto *f=step.ins.cpu_flags)
                    flags|=(step.live_flags_after&(f->modified|f->set_0|f->set_1|f->undefined))!=0;
            }
            const auto mnemonic=move.ins.mnemonic;
            if (independent) {
                const unsigned source=zero(move) ? 0u : inputs(move.ops[1]);
                const auto write=bit(reg);
                independent=!flags && !read && group==1 && !move.names && write && dst.size>=32 &&
                    (mnemonic==ZYDIS_MNEMONIC_MOV || mnemonic==ZYDIS_MNEMONIC_LEA || zero(move)) &&
                    !(source&setup_writes) && !(write&(setup_reads|setup_writes));
                setup_reads|=source;
                setup_writes|=write;
            }
            const bool literal=group==1 && (zero(move) ||
                (mnemonic==ZYDIS_MNEMONIC_MOV && move.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE));
            if (literal && width && (width<=dst.size || dst.size==32)) {
                const auto bits=std::min<unsigned>(width,dst.size);
                const auto mask=bits<64 ? (std::uint64_t{1}<<bits)-1 : UINT64_MAX;
                literal_writes.mask|=1u<<index;
                literal_writes.values[index]=zero(move) ? 0 : move.ops[1].imm.value.u&mask;
                // Dropping the destination of MOV EDX,-1 would make
                // its zero extension indistinguishable from MOV RDX,-1.
                if (!kept && !input.encoded && !image.project && !code.automatic_types && !image.sysv_abi() &&
                    width==dst.size && bits>=32 && (literal_writes.values[index]>>(bits-1)))
                    site.negative_literals|=1u<<index;
            }
            if (!read && !address && !flags && !literal && !move.names) replaceable|=1u<<index;
            if (kept || read) {
                if (ordered>index) reversed=true;
                ordered=index+1;
            }
        }
        site.sequence_setup|=(reversed || stack_assignment) && !independent;
        if (site.incomplete && !site.stack[0] && !(site.inputs&~supplied)) continue;
        // Retain liveness proofs for the independent subset of an ordered
        // group. The renderer still spells every write kept before CALL.
        if (site.incomplete) site.omit=0;
        // The existing scalar proof joins all visible predecessors and
        // stops at clobbers. Keep original rows for nonadjacent writes.
        // An address or observable load keeps its physical expression.
        auto candidates=site.inputs&~assigned;
        if (!site.incomplete && !site.sequence_setup) candidates|=site.inputs&replaceable;
        candidates&=~input.vectors;
        // An independently checked bare call may use local definitions.
        // An incomplete caller still cannot supply values across edges.
        const bool straight_line=open_caller && (local_inputs || tail || padded || (fresh && local_gap)) && !site.incomplete &&
            (code.local_branches_known() || verified_tail());
        const bool window_literals=window_inputs && (site.incomplete || setup || local_window);
        const bool replay=open_caller && !straight_line && !window_literals && candidates &&
            !site.incomplete && !setup && !unwind && !recursive && !code.windowed && !code.fragment &&
            !code.inferred && op.direct && !image.sysv_abi() && !code.apx &&
            local_call_writes(image,code,body);
        if (open_caller && !straight_line && !window_literals && !replay) candidates=0;
        // Sequenced writes retain their physical destination and order.
        // Their exact immediate still belongs in the argument it supplies.
        auto literals=site.sequence_setup && !site.incomplete ? literal_writes : FunctionCode::KnownCall::Literals{};
        // A caller-wide proof can outlive the current rendering window.
        // Keep grouped assignments in their original order, and reuse
        // only full-register values not represented in that group.
        if (confirmed && site.literals) {
            for (auto bits=site.literals->mask&candidates&~assigned;!replay && bits;bits&=bits-1) {
                const auto i=std::countr_zero(bits);
                const auto value=site.literals->values[i];
                if (widths[i]<64 && (value>>widths[i])) widths[i]=64;
                literals.values[i]=value;
                literals.mask|=1u<<i;
            }
            candidates&=~literals.mask;
            site.literals.reset();
        }
        // Direct writes in a straight line require no predecessor search.
        // A grouped setup can have a separate setter before its first
        // row. Preserve that row. A literal never closes a partial layout.
        const bool local_only=window_literals || reused || !literal_checks || replay;
        // The last global lookup can land in the middle of this call.
        // Keep the straight-line proof for every remaining slot.
        const bool fallback=local_only || static_cast<unsigned>(std::popcount(candidates))>literal_checks;
        const bool literal_run=!open_caller && !setup && !site.incomplete && !unwind &&
            !recursive && op.direct && !image.sysv_abi() && !dwarf && !pdb && !code.automatic_types;
        CallWrites local;
        local.verified_local=replay;
        const auto nearby=(fallback || literal_run) && candidates && (replay || window_literals || !open_caller) ?
            nearby_call_literals(image,code,call,used,candidates,replay ? &local : nullptr) :
            FunctionCode::KnownCall::Literals{};
        if (!sites && !reused && !fresh && !local_window && !nearby.mask) continue;
        for (unsigned i=0;i<input.count && candidates && ((!local_only && literal_checks) || nearby.mask);++i) {
            const auto mask=1u<<i;
            if (!(candidates&mask)) continue;
            candidates&=~mask;
            // An adjacent setter is already the preceding row in a
            // partial listing. A focused query can quote it there.
            if (replay && (nearby.mask&mask) && call!=code.ops.begin() &&
                std::prev(call)->first==local.gpr[i]) continue;
            if (!local_only && literal_checks) --literal_checks;
            else if (!(nearby.mask&mask)) continue;
            ZydisDecodedOperand src{};
            src.type=ZYDIS_OPERAND_TYPE_REGISTER;
            // For an unnamed argument away from its setter, a low-bit
            // proof cannot turn a wider literal into a different value.
            src.size=static_cast<ZyanU16>(input.encoded || (assigned&mask) ? widths[i] : 64u);
            src.reg.value=physical_register(args[i],src.size);
            bool unchanged_entry=false;
            // A checked relay exposes an untouched suffix even
            // when a neighboring register was just prepared.
            const bool prefix=(input.entry_reads&mask) && site.incomplete &&
                (image.sysv_abi() ? widths[i]==32 :
                    widths[i]==64 && (!setup || input.closed_stack) && !code.inferred &&
                    !unwind && !op.remote_label) &&
                !open_caller && !op.incoming && !op.non_branch_entry &&
                code.bound && !code.ops.empty() && code.ops.begin()->first==entry;
            unsigned offset=0;
            const bool address=widths[i]==64 && !site.incomplete && !site.sequence_setup &&
                !open_caller && !image.sysv_abi() && !code.inferred && !image.project && !code.automatic_types;
            const auto n=nearby.mask&mask ?
                std::optional{nearby.values[i]&(src.size<64 ? (std::uint64_t{1}<<src.size)-1 : UINT64_MAX)} :
                register_literal(image,code,call->first,src,straight_line,prefix ? &unchanged_entry : nullptr,
                                 address ? &offset : nullptr);
            if (unchanged_entry) site.entry_reads|=mask;
            if (n) {
                literals.values[i]=*n;
                literals.mask|=mask;
                if (widths[i]<64 && (*n>>widths[i])) widths[i]=src.size;
            } else if (offset) {
                literals.values[i]=offset;
                literals.mask|=mask;
                literals.stack_addresses|=mask;
            }
        }
        if (reuse_layout && op.direct && !recursive)
            definitions.earlier_literals(call,site.inputs&~(input.vectors|assigned|literals.mask),
                                         input,widths,literals);
        for (unsigned i=0;i<input.count;++i) {
            if (widths[i]==64) site.wide|=1u<<i;
            if (widths[i]==16) site.words|=1u<<i;
            if (widths[i]==8) site.bytes|=1u<<i;
        }
        // Keep actual loads, stores and register views at machine width.
        // A promoted constant can use the declared width losslessly.
        if (site.prepared_values && !site.incomplete)
            for (unsigned i=0;i<site.stack.size() && site.stack[i];++i) {
                const auto width=input.promoted_stack[i];
                const auto &v=(*site.prepared_values)[i];
                if (v.kind!=PreparedArguments::Value::Number) continue;
                if (width) {
                    if (!(v.value>>width)) site.stack[i]=width;
                } else if (site.stack[i]<32 && v.write_bits==32 && !named_layout &&
                           !(site.stack_floating&(1u<<i))) {
                    // A narrow test doesn't imply a narrow parameter.
                    // Retain a proven dword when both readings agree.
                    // Other high bits may carry unrelated packed data.
                    const auto high=UINT32_MAX<<site.stack[i];
                    const auto sign=1u<<(site.stack[i]-1);
                    if (!(v.value&high) || (v.value&(high|sign))==(high|sign))
                        site.stack[i]=32;
                }
            }
        if (reused_vectors) {
            if (site.incomplete || !site.observed || !site.stack[0] || saved==layouts.end() ||
                site.stack!=saved->second.input.stack) continue;
            site.reused_slot_vectors=reused_vectors;
        }
        if (literals.mask) site.literals=std::make_shared<FunctionCode::KnownCall::Literals>(literals);
        code.known_calls.insert_or_assign(call->first,std::move(site));
        if (!op.direct && !fixed_import) --scalar_imports;
        else if (sites && !confirmed) --sites;
        if (!setup) row.kind=BodyRowKind::ForwardCall;
    }
}

// A direct jump can reuse the physical assignment list, but does
// not imply a call, a prototype, or a result. Reject interior labels
// and chained pieces belonging to another function's primary range.
bool external_jump(const Image &image,const FunctionCode &code,U32 entry,const BodyRow &row) {
    const auto &op=*row.op;
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !op.direct || op.linked() || op.incoming ||
        row.compact_exit() || code.inferred || !code.bound || !code.partial.empty() ||
        !code.transfers.empty() || code.ops.begin()->first!=entry) return false;
    const auto dst=*op.direct;
    if (dst>=entry && dst<*code.bound) return false;
    const auto source=image.runtime_piece(entry),target=image.runtime_piece(dst);
    return source && source->begin==entry && source->entry==entry && source->end==*code.bound &&
           target && target->begin==dst && target->entry==dst && (dst>=source->end || target->end<=entry);
}

// Short, terminated read-only bytes can explain an address load. Keep
// its original address and avoid inferring the pointed-to type. Choose the
// first occurrence once for the whole function, independently of paging.
struct Previews {
    struct Wide { U32 addr; unsigned input; };
    struct Pending { std::size_t index; Wide wide; };
    std::array<U32,8> used{};
    std::array<Pending,16> pending;
    unsigned queued=0;
    // Spend the same per-function byte allowance on fewer, clearer
    // labels when calls carry descriptions longer than a short name.
    unsigned count=0,probes=16,remaining=18*8;
    static bool address(const FunctionOp &op) {
        return op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ops[0].size==64 &&
               op.ins.address_width==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
               op.ops[1].mem.base==ZYDIS_REGISTER_RIP;
    }
    bool seen(U32 addr) const {
        return std::find(used.begin(),used.begin()+count,addr)!=used.begin()+count;
    }
    bool accept(U32 addr,std::string_view preview) {
        // The encoding prefix is metadata, not a letter in the string.
        const auto literal=preview.substr(preview.starts_with("u\"") ? 1u : 0u);
        // Long pathnames and symbol names obscure the actual arguments.
        // Reserve the larger allowance for readable phrases.
        if (literal.empty() || literal.size()>50 || preview.size()>remaining ||
            (literal.size()>18 && (literal.find(' ')==literal.npos ||
             literal.find('/')!=literal.npos || literal.find("\\\\")!=literal.npos)) ||
            std::none_of(literal.begin(),literal.end(),[](unsigned char c) {
                return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') || c>=128;
            })) return false;
        used[count++]=addr;
        remaining-=static_cast<unsigned>(preview.size());
        return true;
    }
    Wide select(const Image &image,std::span<const BodyRow> assigned,BodyRow &row) {
        Wide wide{};
        for (unsigned i=0;i<assigned.size() && count<used.size() && probes;++i) {
            const auto &op=*assigned[i].op;
            if (!address(op)) continue;
            --probes;
            const auto addr=xref::static_address(image,assigned[i].rva,op.ins,op.ops[1]);
            if (!addr || seen(*addr)) continue;
            const auto preview=image.literal(*addr);
            if (preview.starts_with("u\"")) {
                if (!wide.input) wide={*addr,i+1};
                continue;
            }
            if (!accept(*addr,preview)) continue;
            row.preview_input=i+1;
            return {};
        }
        return wide;
    }

    // Keep a short list of address loads that survive call grouping. A
    // scheduled store or unrelated arithmetic need not hide their text.
    void remember(std::size_t index,const BodyRow &row,Wide wide) {
        while (queued && pending[queued-1].index>=index) --queued;
        if (queued<pending.size() && (wide.input || (row.kind==BodyRowKind::Statement &&
            row.count==1 && address(*row.op) && !row.op->names))) pending[queued++]={index,wide};
    }
    static bool reaches_call(const Image &image,const FunctionCode &code,const BodyRow &source) {
        auto it=code.ops.find(source.rva);
        if (it==code.ops.end() || &it->second!=source.op) return false;
        const auto dst=source.op->ops[0].reg.value;
        if (dst<ZYDIS_REGISTER_RAX || dst>ZYDIS_REGISTER_R15 || dst==ZYDIS_REGISTER_RSP) return false;
        Copies live;
        live.regs[dst-ZYDIS_REGISTER_RAX]=1;
        for (unsigned n=0;n<12;++n) {
            const auto next=std::uint64_t(it->first)+it->second.ins.length;
            if (++it==code.ops.end() || it->first!=next) break;
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (op.incoming || op.non_branch_entry || op.remote_label) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_CALL) {
                if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                    !ins.operand_count_visible || op.destination || op.direct==ip+ins.length) break;
                const auto target=inputs(op.ops[0]);
                for (const auto arg:slots(image))
                    if (!(target&bit(arg)) && live.regs[arg-ZYDIS_REGISTER_RAX]==1) return true;
                break;
            }
            if (op.as_flow(ip,image.pe.subsystem).flow!=Flow::Next || op.no_return ||
                ins.meta.category==ZYDIS_CATEGORY_SYSRET || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) break;
            // Copies tracks conditional, partial and implicit writes too.
            // A 32-bit copy carries its narrow flag and cannot prove a pointer.
            live.step(image,ip,op);
            if (std::find(live.regs.begin(),live.regs.end(),1)==live.regs.end()) break;
        }
        return false;
    }
    void finish(const Image &image,const FunctionCode &code,std::span<BodyRow> rows) {
        for (unsigned i=0;i<queued && count<used.size();++i) {
            const auto [index,wide]=pending[i];
            auto &row=rows[index];
            if (wide.input) {
                if (!seen(wide.addr) && accept(wide.addr,image.literal(wide.addr))) row.late_preview=wide.input;
            } else if (probes && reaches_call(image,code,row)) {
                --probes;
                const auto &op=*row.op;
                const auto addr=xref::static_address(image,row.rva,op.ins,op.ops[1]);
                if (addr && !seen(*addr) && accept(*addr,image.literal(*addr))) row.late_preview=1;
            }
        }
    }
};
} // namespace

std::unique_ptr<Project> call_result_layout(const Image &image,U32 target) {
    std::unique_ptr<Project> layout;
    signature(image,target,&layout);
    return layout;
}

// A callee can establish the return register even if argument forwarding
// cannot be proved. Never turn this information into a call prototype.
unsigned call_result_width(const Image &image,U32 target,bool floating) {
    if (!callable(image,target)) return 0;
    if (image.project) {
        if (image.project->typed(target)) return floating ? 0 : image.project->return_width(target);
        if (!image.project->label(target).empty()) return 0;
    }
    DebugTypes::ReturnHint hint;
    auto info=Project::automatic(image,target,&hint,false);
    if (!info) return floating ? hint.floating_bits() : hint.gpr_bits();
    Signature identity;
    if (floating || !target_name(image,target,info.get(),info.get(),identity)) return 0;
    return info->return_width(target);
}

bool accepts_call_projection(const Image &image,const FunctionCode &code,U32 entry,U32 call,U32 target,
                             const std::array<unsigned,6> &widths) {
    const auto args=slots(image);
    const auto end=std::find(widths.begin(),widths.end(),0u);
    const auto count=static_cast<unsigned>(end-widths.begin());
    if (count>args.size() || std::any_of(end,widths.end(),[](auto width){return width!=0;})) return false;
    if (image.project && image.project->typed(target)) {
        const auto &project=*image.project;
        for (unsigned i=0;i<count;++i) if (project.parameter(target,i).bits!=widths[i]) return false;
        return project.return_width(target) && !project.parameter(target,count).bits;
    }

    const auto encoding=call_input_encoding(image,target);
    if (encoding.incompatible) return false;
    if (encoding.layout) {
        const auto expected=call_inputs(image,target);
        if (!expected.encoded || !expected.resolved || expected.required || expected.unresolved ||
            expected.alternatives || expected.bits!=widths) return false;
    }
    const bool dwarf=image.debug && image.debug->available();
    const bool pdb=image.pdb && image.pdb->available();
    if (dwarf || pdb) {
        const auto declared=open_call_signature(image,target,dwarf,pdb);
        if (declared.evidence!=DebugTypes::EntryEvidence::Absent)
            return !declared.name.empty() && declared.result_bits && declared.widths==widths;
    }
    if (encoding.layout) return true;

    const auto at=code.ops.find(call);
    if (at==code.ops.end()) return false;
    CallInputs physical;
    physical.bits=widths;
    physical.count=count;
    unsigned budget=preparation_budget;
    return !CallDefinitions(image,code,entry).other_preparation(at,physical,args,budget);
}

void observe_unwind_calls(const Image &image,FunctionCode &code,FunctionBody &body,std::span<const U32> roots) {
    // Only physical input locations can be shared with an exceptional
    // entry. A fragment cannot borrow normal definitions or call results.
    if (!code.fragment || code.ops.empty()) return;
    observed_calls(image,code,body,code.ops.begin()->first,{},roots);
}

void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry,const CallWindow *view) {
    if (code.fragment || !code.local_branches_known()) {
        observed_calls(image,code,body,entry,{},{},view);
        if (image.is_elf() && !code.inferred && !code.apx) bind_sysv_imports(image,code,body);
        return;
    }
    if (code.overlap) return;
    unsigned possible=0;
    for (auto reg:slots(image)) possible|=bit(reg);
    // Only the caller's own automatic integer/pointer result excludes a
    // secondary RDX return. A user alias or target declaration cannot do so.
    const bool scalar=code.automatic_types && code.automatic_types->return_width(entry) &&
                       (image.sysv_abi() || !image.vectorcall_entry(entry));
    KnownCalls known{image,code,scalar,{}};
    // Previously plain calls get a small separate budget. They must not
    // evict a later proven signature from the ordinary setup cache.
    KnownCalls standalone{image,code,scalar,{},16,4};
    KnownCalls fresh{image,code,scalar,{},12,4};
    const bool untyped=!image.project && !code.automatic_types;
    // An unsupported caller (for example, a variadic wrapper) can
    // still call an ordinary function with a complete debug signature.
    // Consult only a debug source already opened for this exact body.
    const bool debug_targets=untyped && ((image.pdb && image.pdb->available()) ||
        (image.debug && image.debug->available())) && !code.inferred && code.bound &&
        code.partial.empty() && !code.ops.empty() && code.ops.begin()->first==entry &&
        !image.go_code(entry) && (image.sysv_abi() || !image.vectorcall_entry(entry));
    bool objects=false;
    U32 last_copy=0;
    unsigned project_probes=12;
    Previews previews;
    std::vector<std::size_t> pending;
    auto &rows=body.rows;
    std::size_t out=0;
    for (std::size_t i=0;i<rows.size();++i) {
        auto &row=rows[i];
        Previews::Wide wide{};
        if (untyped && !objects && !code.inferred && row.kind==BodyRowKind::Statement &&
            row.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && row.op->ops[0].size==64 &&
            register_copy(*row.op) && (bit(row.op->ops[1].reg.value)&possible)) objects=true;
        if (row.region==RegionForm::None && (row.kind==BodyRowKind::Statement || row.kind==BodyRowKind::ShortAssembly) &&
            out && (row.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL || external_jump(image,code,entry,row))) {
            const bool jump=row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP;
            const auto prior=std::span(rows).first(out);
            unsigned leading=0;
            PriorCopy copy=PriorCopy::None;
            // A jump retains every assignment in order. Stack stores,
            // SysV EAX, and pending reorderings stay outside the group.
            const bool extend=!jump && !untyped && !image.project;
            const bool project=!jump && image.project && row.op->direct && project_probes &&
                               code.ops.begin()->first==entry;
            auto count=setup(image,code,prior,row,possible,untyped && !jump,leading,copy,
                             project ? Setup::Project : Setup::Ordinary);
            unsigned prefix=0;
            if (untyped && !jump && !debug_targets && !leading && copy==PriorCopy::None) {
                const auto next=i+1<rows.size() ? &rows[i+1] : nullptr;
                const auto more=ordered_setup(image,code,prior,row,possible,count,next);
                prefix=more-count;
                count=more;
            }
            const bool projected=project && count==1 && !leading &&
                                 projected_input(image,code,entry,prior.back(),row,possible,project_probes);
            // Restore separate statements for any failed tentative probe.
            if (project && count==1 && !projected && (prior.back().op->ops[0].size<32 ||
                (prior.back().rva==entry && image.project->typed(entry)))) count=0;
            if (count || extend) {
                auto assigned=prior.last(count);
                if (jump) {
                    // A lone assignment in straight-line code is usually
                    // cheaper on its own. In a guard it can remove braces.
                    if (count==1 && !row.indented) assigned={};
                } else if (untyped) {
                    // A pending input may extend the snapshot below.
                    // Extra stack or EAX writes must remain explicit.
                    if (debug_targets && row.op->direct && copy==PriorCopy::None &&
                        std::all_of(assigned.begin(),assigned.end(),[&](const auto &item) {
                            const auto &v=item.op->ops[0];
                            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (bit(v.reg.value)&possible);
                        })) known.bind(assigned,row);
                    if (copy==PriorCopy::Pending) pending.push_back(out-count);
                } else if (count && !projected) {
                    const bool named=copy==PriorCopy::Named;
                    const bool extended=leading || named || assigned.front().op->ops[0].size<32;
                    auto &pool=extended && count==1 ? standalone : known;
                    const auto checks=pool.checks,narrow_checks=pool.narrow_checks;
                    pool.bind(assigned,row);
                    // A wider call snapshot must not displace a proven
                    // invocation, e.g. when the update writes an extra slot.
                    if (extended && row.op->direct) {
                        const auto sig=pool.cache.find(*row.op->direct);
                        const auto site=code.known_calls.find(row.rva);
                        const bool retry=sig!=pool.cache.end() && sig->second.count && (named || !sig->second.narrow);
                        const bool old_forward=count==1 && site!=code.known_calls.end() &&
                                               (leading || sig==pool.cache.end());
                        if (site!=code.known_calls.end() && site->second.count) {
                            // Charge a pre-existing setup for its original
                            // slots. At most one new liveness walk per setup.
                            if (count>1 && retry) ++(sig->second.narrow ? pool.narrow_checks : pool.checks);
                        } else if (retry || old_forward) {
                            leading=0;
                            assigned=assigned.subspan(1);
                            pool.checks=checks;
                            pool.narrow_checks=narrow_checks;
                            if (!assigned.empty()) known.bind(assigned,row);
                        }
                    }
                }
                const bool update=leading==1 && !jump && !image.project;
                if ((update || (extend && !leading)) && copy==PriorCopy::None && assigned.size()==count) {
                    const auto next=i+1<rows.size() ? &rows[i+1] : nullptr;
                    const auto more=extra_setup(image,code,prior,row,possible,count,next,update);
                    if (more>count) {
                        assigned=prior.last(more);
                        leading=0;
                    }
                }
                if (!assigned.empty()) {
                    if (untyped && !jump && (copy==PriorCopy::Pending ||
                        std::any_of(assigned.begin(),assigned.end(),[](const auto &r) {
                            return register_copy(*r.op);
                        }))) last_copy=std::max(last_copy,row.rva);
                    // The signature check can trim the leading assignment.
                    // Keep previews indexed by the final physical writes,
                    // before any argument reordering in the renderer.
                    if (!jump && !image.project) {
                        // Wider snapshots must not displace existing previews.
                        wide=previews.select(image,assigned.subspan(prefix),row);
                        if (row.preview_input) row.preview_input+=prefix;
                        if (wide.input) wide.input+=prefix;
                    }
                    out-=assigned.size();
                    row.rva=rows[out].rva;
                    row.kind=BodyRowKind::CallSetup;
                    row.entry_inputs=(leading<<update_shift)|(prefix<<prefix_shift);
                    row.count=static_cast<std::uint8_t>(assigned.size()+(leading ? leading-1 : 0));
                }
            }
        }
        if (untyped) previews.remember(out,row,wide);
        if (out!=i) rows[out]=std::move(row);
        ++out;
    }
    rows.resize(out);
    if (untyped) previews.finish(image,code,rows);
    if (last_copy || objects) entry_copies(image,code,body,entry,last_copy,objects,pending);
    if (!untyped || debug_targets) forward_calls(image,code,body,entry,known,fresh,debug_targets);
    const std::array<const KnownCalls *,3> checked{&known,&standalone,&fresh};
    observed_calls(image,code,body,entry,checked,{},view);
    if (untyped && !debug_targets && image.sysv_abi()) bind_sysv_calls(image,code,body,entry);
}

bool ordered_call_setup(const BodyRow &row) {
    return row.kind==BodyRowKind::CallSetup && (row.entry_inputs>>prefix_shift)!=0;
}

static unsigned physical_width(const FunctionCode::KnownCall &site,unsigned index) {
    const auto mask=1u<<index;
    if (site.wide&mask) return 64;
    if (site.words&mask) return 16;
    if (site.bytes&mask) return 8;
    return 32;
}

static std::string call_number(std::uint64_t value) {
    return value<1000 ? std::to_string(value) : "0x"+hex_rva(value);
}

static std::string call_literal(const FunctionCode::KnownCall &site,unsigned index,bool show_frame_addresses=false) {
    if (!site.literals || !(site.literals->mask&(1u<<index))) return {};
    const auto value=site.literals->values[index];
    if (site.literals->stack_addresses&(1u<<index))
        return show_frame_addresses ? "rsp+"+std::to_string(value) : std::string{};
    return call_number(value);
}

static unsigned focused_preserved(const Image &image,U32 ip,const FunctionOp &op,unsigned live,unsigned &probes) {
    const auto preserved=preserved_call_registers(image,ip,op,live,probes);
    if (live==preserved || op.linked() || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || op.ins.operand_width!=64 ||
        op.ins.operand_count_visible!=1 || image.go_code(ip)) return preserved;
    if (op.direct) {
        const auto target=*op.direct;
        if (image.go_code(target) || (image.has_entry() && target==image.pe.entry_rva) ||
            (!image.sysv_abi() && image.vectorcall_entry(target))) return preserved;
        const auto owner=image.function_home(target);
        if (owner && owner->first!=target) return preserved;
    }
    // 'live' contains nonvolatile GPRs only. An ordinary import
    // lacks a body to check, so mark the displayed result as
    // conditional on the platform's callee-save convention.
    if (image.sysv_abi())
        return op.direct && !import_thunk_name(image,*op.direct).empty() ? live : preserved;
    if (!windows_user_subsystem(image.pe.subsystem)) return preserved;
    const bool imported=op.direct ? !ordinary_import_thunk_name(image,*op.direct).empty() :
        !ordinary_import_target_name(image,ip,op.ins,op.ops[0]).empty();
    return imported ? live : preserved;
}

template<class State>
static std::vector<TransferPoint<State>> focused_points(const Image &image,const FunctionCode &code,
        std::vector<FunctionBody::StoreOrigin> *stores=nullptr) {
    std::vector<U32> joins;
    bool possible=!std::is_same_v<State,FrameCopies>;
    for (const auto &[ip,op]:code.ops) {
        if (op.non_branch_entry || op.remote_label) return {};
        if (op.incoming || op.ins.meta.category==ZYDIS_CATEGORY_CALL) joins.push_back(ip);
        if constexpr (std::is_same_v<State,Copies>) {
            if (stores && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ops[0].mem.base==ZYDIS_REGISTER_RSP &&
                op.ops[0].mem.disp.value>=32 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                bit(op.ops[1].reg.value) && !fixed_width::byte_shift(op.ops[1].reg.value))
                stores->push_back({ip});
        }
        if (!possible && op.ins.operand_count_visible==2) {
            const auto &src=op.ops[1];
            possible=(op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                      src.mem.base==ZYDIS_REGISTER_RSP) ||
                     (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                      op.ops[0].reg.value==ZYDIS_REGISTER_RBP && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                      src.reg.value==ZYDIS_REGISTER_RSP);
        }
    }
    if (!possible) return {};
    using Point=TransferPoint<State>;
    std::vector<Point> points(joins.size());
    const auto at=[&](U32 ip,const FunctionOp &) -> Point & {
        return points[std::lower_bound(joins.begin(),joins.end(),ip)-joins.begin()];
    };
    unsigned probes=96;
    const auto keep=[&](U32 ip,const FunctionOp &op,unsigned live) {
        return focused_preserved(image,ip,op,live,probes);
    };
    const auto observe=[&](U32 ip,const FunctionOp &op,const State &state) {
        if constexpr (std::is_same_v<State,Copies>) {
            if (!stores || stores->empty() || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY) return;
            // Each visit follows a change in the merged state of the
            // predecessor block. The final visit supersedes earlier ones.
            const auto pos=std::ranges::lower_bound(*stores,ip,{},&FunctionBody::StoreOrigin::ip);
            if (pos!=stores->end() && pos->ip==ip)
                pos->copy=state.regs[gpr_number(op.ops[1].reg.value)];
        }
    };
    if (!propagate_copies<State>(image,code,code.ops.rbegin()->first,
            768+2*static_cast<unsigned>(code.ops.size()),at,observe,keep)) return {};
    return points;
}

static std::string scalar_argument(std::uint64_t value,unsigned bits);

// A complete leaf can prove an untouched register directly. Across
// an import or a function with unwind info, mark reliance on Win64 callee-save.
// A known write still needs a preceding full-width prologue spill.
bool CallDefinitions::scalar_preserved(Iter at,unsigned id,bool &saved) {
    const auto &[ip,op]=*at;
    const auto &ins=op.ins;
    if (id<6 || op.linked() || op.no_return || ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
        ins.operand_count_visible!=1 || image.go_code(ip)) return false;
    if (!op.direct) {
        if (ordinary_import_target_name(image,ip,ins,op.ops[0]).empty()) return false;
    } else {
        const auto target=*op.direct;
        if (image.go_code(target) || image.vectorcall_entry(target) ||
            (image.has_entry() && target==image.pe.entry_rva)) return false;
        const auto owner=image.runtime_piece(target);
        if (owner && owner->entry!=target) return false;
        unsigned work=DirectLeafCache::max_work;
        const auto mask=leaf_mask(at,work);
        if (mask&(1u<<(id+16))) return true;
        if (ordinary_import_thunk_name(image,target).empty()) {
            if (!owner || !owner->win64_unwind || owner->begin!=target ||
                !image.readonly_section(target,owner->end-target,true)) return false;
            auto raw=image.at(target,true);
            if (raw.size()<owner->end-target) return false;
            raw=raw.first(owner->end-target);
            for (unsigned n=0;n<48 && !raw.empty();++n) {
                ZydisDecodedInstruction step;
                ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
                if (!intel_decoder().read(raw,step,v) || step.mnemonic==ZYDIS_MNEMONIC_VZEROALL ||
                    restores_vector_state(step.mnemonic)) return false;
                raw=raw.subspan(step.length);
                if (fixed_width::literal_barrier(step,image.pe.subsystem)) break;
                if (xmm_store_copy(step,v) && v[0].size==128 && xmm_id(v[1].reg.value)==static_cast<int>(id)) {
                    const auto frame=image.fixed_stack_allocation(owner->end-1);
                    if (frame && frame->begin==target && !frame->probe_call && owner->end-raw.size()<=frame->body) {
                        saved=true;
                        return true;
                    }
                }
                for (unsigned i=0;i<step.operand_count;++i)
                    if (v[i].type==ZYDIS_OPERAND_TYPE_REGISTER && (v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                        xmm_id(v[i].reg.value)==static_cast<int>(id)) return false;
            }
            if (mask) return false;
        }
    }
    saved=true;
    return true;
}

// A frame coordinate alone does not prove the incoming bytes. Check
// the complete straight-line prefix for reaching writes and aliases,
// including writes through a previously copied stack address.
static int loaded_entry_slot(const Image &image,const FunctionCode &code,U32 entry,
                             decltype(FunctionCode::ops)::const_iterator at,unsigned bits,bool vector) {
    std::array<FlowInstruction,64> path;
    unsigned n=0;
    U32 next=entry;
    for (auto it=code.ops.begin();; ++it) {
        if (it==code.ops.end() || n==path.size()) return -1;
        const auto &[pc,step]=*it;
        if (pc!=next || step.incoming || step.non_branch_entry || step.remote_label ||
            fixed_width::literal_barrier(step.ins,image.pe.subsystem)) return -1;
        path[n++]={pc,UINT32_MAX,step.ins.length};
        if (it==at) break;
        next+=step.ins.length;
    }
    OriginCache cache;
    unsigned remaining=StackBlock::single_read_work(n-1);
    const StackBlock block{std::span(path).first(n)};
    const auto from=stack_origin(image,entry,{&block,1},n-1,{0,bits,0,{},vector},remaining,cache);
    if (!from || from->incoming.empty() || !from->stores.empty() || from->assumes_call_frame) return -1;
    const auto offset=from->incoming_address;
    if (offset<40 || offset%8 || offset>=40+8*std::int64_t(WinStackWidths{}.size())) return -1;
    return static_cast<int>(offset/8);
}

int CallDefinitions::scalar_entry_slot(Iter at,unsigned bits) const {
    const auto &op=at->second;
    const auto *v=op.ops;
    if (!xmm_load_copy(op.ins,v) || v[1].size!=bits || xmm_scalar_result_bits(op.ins)!=bits ||
        (v[1].mem.base!=ZYDIS_REGISTER_RSP && v[1].mem.base!=ZYDIS_REGISTER_RBP) ||
        v[1].mem.index!=ZYDIS_REGISTER_NONE || op.ins.address_width!=64 ||
        (op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || (v[0].actions&ZYDIS_OPERAND_ACTION_CONDWRITE))
        return -1;
    return loaded_entry_slot(image,code,entry,at,bits,true);
}

// Trace only the requested value. A join is keyed by both the block
// and the register still needed there. Different copies on the way to
// the same definition can therefore converge, including on back edges.
template<bool Vector,class Step,class Incoming>
bool CallDefinitions::sources_before(Iter start,Reg initial,Step step,Incoming incoming) {
    std::map<U32,unsigned> visited;
    std::vector<std::pair<Iter,Reg>> pending{{start,initial}};
    unsigned budget=2048;
    while (!pending.empty()) {
        auto [at,reg]=pending.back();
        pending.pop_back();
        for (;;) {
            if (!budget) return {};
            --budget;
            const auto &[ip,op]=*at;
            if (op.non_branch_entry || op.remote_label) return {};
            const int id=Vector ? xmm_id(reg) : gpr_number(reg);
            if (id<0 || id>=16) return {};
            if (op.incoming) {
                auto &seen=visited[ip];
                if (seen&(1u<<id)) break;
                seen|=1u<<id;
                unsigned count=0;
                for (auto e=edges_into(ip);e!=edges.end() && e->to==ip;++e) {
                    const auto from=code.ops.find(e->from);
                    if (from==code.ops.end() || pending.size()>=budget ||
                        from->second.ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) return {};
                    // LOOP can write RCX on the taken edge.
                    if constexpr (!Vector) {
                        const auto &jump=from->second.ins;
                        if (jump.mnemonic!=ZYDIS_MNEMONIC_JMP && !flag_branch(jump)) return false;
                    }
                    pending.emplace_back(from,reg);
                    count+=e->count;
                }
                if (count!=op.incoming) return {};
            }
            if (ip==entry) {
                if (!incoming(id)) return false;
                break;
            }
            if (!fallthrough(at)) {
                if (!op.incoming) return false;
                break;
            }
            const auto result=step(--at,reg,id);
            if (result==Walk::Unknown) return false;
            if (result==Walk::Found) break;
        }
    }
    return true;
}

static bool submitted_expression(const FunctionOp &op) {
    if (physical_input_expression(op)) return true;
    const auto &ins=op.ins;
    return ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 && !op.names &&
           ins.address_width==64 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
           !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
           op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64 &&
           op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && op.ops[1].mem.base==ZYDIS_REGISTER_RIP;
}

U32 CallDefinitions::stack_writer(Iter store,bool &saved) {
    const auto &src=store->second.ops[1];
    if (!bit(src.reg.value) || fixed_width::byte_shift(src.reg.value)) return {};
    U32 writer=0;
    unsigned probes=96;
    const auto step=[&](Iter at,Reg &reg,int) {
        const auto &[ip,op]=*at;
        const auto &ins=op.ins;
        const auto kind=ins.meta.category;
        if (kind==ZYDIS_CATEGORY_CALL) {
            if (!nonvolatile_gpr(reg,false) || !probes ||
                !(focused_preserved(image,ip,op,bit(reg),probes)&bit(reg))) return Walk::Unknown;
            saved=true;
            return Walk::Continue;
        }
        if (kind==ZYDIS_CATEGORY_INTERRUPT || kind==ZYDIS_CATEGORY_SYSCALL || kind==ZYDIS_CATEGORY_SYSTEM ||
            ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN) return Walk::Unknown;
        if (register_copy(op) && full(op.ops[0].reg.value)==reg) {
            if (op.names || op.ops[0].size<src.size) return Walk::Unknown;
            reg=full(op.ops[1].reg.value);
            return Walk::Continue;
        }
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,ip,op,all);
        if (!operands.data()) return Walk::Unknown;
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                full(v.reg.value)!=reg) continue;
            if (&v!=operands.data() || !submitted_expression(op) || op.ops[0].size!=src.size ||
                (writer && writer!=ip)) return Walk::Unknown;
            writer=ip;
            return Walk::Found;
        }
        return Walk::Continue;
    };
    return sources_before<false>(store,full(src.reg.value),step,[](int){return false;}) ? writer : 0;
}

// A scalar needs only the low element. Multiple setters can agree on
// an incoming location or literal even when their addresses differ.
std::string CallDefinitions::scalar_source(Iter call,unsigned slot,unsigned bits,bool &saved) {
    std::optional<std::uint64_t> value;
    // XMM0..3 use their register numbers. The first stack slot is 5.
    int origin=-1;
    unsigned probes=96;
    const auto incoming=[&](int id) {
        if (id>=4 || value || (origin>=0 && origin!=id)) return false;
        origin=id;
        return true;
    };
    const auto step=[&](Iter at,Reg &reg,int id) {
        const auto &[pc,prior]=*at;
        const auto &ins=prior.ins;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!probes || !scalar_preserved(at,id,saved)) return Walk::Unknown;
            --probes;
            return Walk::Continue;
        }
        if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic) ||
            ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN || (ins.meta.category!=ZYDIS_CATEGORY_COND_BR &&
            fixed_width::literal_barrier(ins,image.pe.subsystem))) return Walk::Unknown;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,pc,prior,all);
        if (!operands.data()) return Walk::Unknown;
        StoredLiteral source{reg,bits};
        if (source.trace(image,pc,ins,operands)) {
            if (source.reg!=reg && prior.names) return Walk::Unknown;
            reg=source.reg;
            return Walk::Continue;
        }
        if (prior.names) return Walk::Unknown;
        if (!source.value) {
            const auto stack_slot=scalar_entry_slot(at,bits);
            if (stack_slot<0 || value || (origin>=0 && origin!=stack_slot)) return Walk::Unknown;
            origin=stack_slot;
            return Walk::Found;
        }
        if (origin>=0 || (value && value!=source.value)) return Walk::Unknown;
        value=source.value;
        return Walk::Found;
    };
    if (!sources_before<true>(call,static_cast<Reg>(ZYDIS_REGISTER_XMM0+slot),step,incoming)) return {};
    if (origin>=5) return "entry.slot"+std::to_string(origin)+".f"+std::to_string(bits);
    if (origin>=0) return "entry."+xmm_part({static_cast<unsigned>(origin),bits==32 ? 1u : 3u});
    return value ? scalar_argument(*value,bits) : std::string{};
}

static void focused_scalars(const Image &image,const FunctionCode &code,const FunctionBody &body,
                            unsigned lanes,unsigned doubles,const FunctionCode::KnownCall *stack,FocusedCall &focus) {
    if (!code.bound || code.windowed || code.overlap || code.fragment || code.resume_rva ||
        !code.jumps.empty() || body.split_entry || code.ops.size()>8192 || !code.partial.empty() ||
        !windows_user_subsystem(image.pe.subsystem)) return;
    const auto entry=code.ops.begin()->first;
    const auto range=image.function_range(entry);
    if (!range || range->first!=entry || range->second!=*code.bound ||
        image.go_code(entry) || image.vectorcall_entry(entry)) return;
    // Multiple stack slots can share the same live register. Trace
    // it just once per width, including a register argument if present.
    std::array<unsigned,32> positions{};
    for (unsigned i=0;i<4;++i) if (lanes&(1u<<i))
        positions[i+((doubles&(1u<<i)) ? 16 : 0)]|=1u<<i;
    // A Vector fact leaves this exact source register live until CALL
    // on every path. A Store fact can refer to an overwritten register.
    if (stack) for (unsigned i=0;i<stack->stack.size() && stack->stack[i];++i) {
        const auto &v=(*stack->prepared_values)[i];
        if (v.kind==FunctionCode::KnownCall::PreparedValue::Vector && (stack->stack_floating&(1u<<i)) &&
            v.value<16 && (stack->stack[i]==32 || stack->stack[i]==64))
            positions[v.value+(stack->stack[i]==64 ? 16 : 0)]|=1u<<(4+i);
    }
    CallDefinitions paths(image,code,entry);
    const auto call=code.ops.find(focus.site);
    for (unsigned i=0;i<positions.size();++i) if (positions[i]) {
        bool saved=false;
        auto text=paths.scalar_source(call,i%16,i<16 ? 32 : 64,saved);
        if (!text.empty()) focus.scalars.push_back({positions[i],std::move(text),saved});
    }
}

static bool focused_graph(const FunctionCode &code,const FunctionBody &body) {
    return code.bound && !code.ops.empty() && !code.overlap && !code.fragment && !code.resume_rva &&
           code.jumps.empty() && !body.split_entry && code.ops.size()<=4096 && code.partial.empty();
}

static bool focused_caller(const Image &image,const FunctionCode &code) {
    const auto entry=code.ops.begin()->first;
    const auto range=image.function_range(entry);
    return range && range->first==entry && range->second==*code.bound &&
           !image.go_code(entry) && !image.vectorcall_entry(entry);
}

static const FunctionBody::CallWriters *focused_writers(const Image &image,const FunctionCode &code,
                                                        FunctionBody &body,U32 site) {
    if (code.windowed || !focused_graph(code,body)) return {};
    if (!body.writers_checked) {
        body.writers_checked=true;
        if (!focused_caller(image,code)) return {};
        for (const auto &point:focused_points<ArgumentWriters>(image,code)) {
            if (point.call!=UINT32_MAX && point.before.pcs!=std::array<U32,4>{})
                body.call_writers.push_back({point.call,point.before.pcs});
        }
    }
    const auto at=std::ranges::lower_bound(body.call_writers,site,{},&FunctionBody::CallWriters::ip);
    return at!=body.call_writers.end() && at->ip==site ? &*at : nullptr;
}

// A register can receive an address well before the adjacent setup or
// via several predecessors. Visit a bounded, closed caller once, keeping
// only addresses common to every incoming path at each call.
static const FunctionBody::CallFrames *focused_frames(const Image &image,const FunctionCode &code,
                                                      FunctionBody &body,U32 site) {
    if (!focused_graph(code,body)) return {};
    if (!body.frames_checked) {
        body.frames_checked=true;
        if (!focused_caller(image,code)) return {};
        const auto points=focused_points<FrameCopies>(image,code);
        for (const auto &point:points) {
            if (point.call==UINT32_MAX) continue;
            FunctionBody::CallFrames item{point.call};
            item.base=FrameCopies::decode(point.before.regs[5]);
            unsigned valid=0;
            for (unsigned i=0;i<std::size(win);++i) {
                const auto value=FrameCopies::decode(point.before.regs[win[i]-ZYDIS_REGISTER_RAX]);
                if ((value&~FrameCopies::saved)<32) continue;
                item.offsets[i]=value;
                valid|=1u<<i;
            }
            if (valid || item.base) body.call_frames.push_back(item);
        }
    }
    const auto at=std::ranges::lower_bound(body.call_frames,site,{},&FunctionBody::CallFrames::ip);
    return at!=body.call_frames.end() && at->ip==site ? &*at : nullptr;
}

// A failed worklist (including a late budget failure) must publish
// neither an early path's result nor the state before a loop back edge.
static auto focused_copies(const Image &image,const FunctionCode &code,FunctionBody &body,bool stores) {
    auto *capture=stores && !body.store_origins ? &body.store_origins.emplace() : nullptr;
    auto points=focused_points<Copies>(image,code,capture);
    if (capture && points.empty()) capture->clear();
    return points;
}

const FunctionBody::CallOrigins *focused_origins(const Image &image,const FunctionCode &code,
                                                 FunctionBody &body,U32 site) {
    if (image.project || code.inferred || code.fragment || !code.bound || code.overlap ||
        code.windowed || code.resume_rva || !code.jumps.empty() ||
        body.split_entry || code.ops.empty() || code.ops.size()>4096 ||
        (site<=body.origins_through && body.call_origins.empty())) return {};
    if (!code.local_branches_known() && !padded_call_extent(image,code,code.ops.begin()->first)) return {};
    const auto range=image.function_range(site);
    if (!range || range->first!=code.ops.begin()->first || range->second!=*code.bound ||
        image.go_code(range->first) || (!image.sysv_abi() && image.vectorcall_entry(range->first))) return {};
    if (site>body.origins_through) {
        // Calls with no adjacent register setup may never have needed
        // the snapshot pass. Keep this work out of whole-body queries.
        const auto call=code.known_calls.find(site);
        const auto points=focused_copies(image,code,body,!image.sysv_abi() &&
            call!=code.known_calls.end() && call->second.stack[0]);
        remember_origins(image,body,points,code.ops.rbegin()->first);
    }
    const auto at=std::ranges::lower_bound(body.call_origins,site,{},&FunctionBody::CallOrigins::ip);
    return at!=body.call_origins.end() && at->ip==site ? &*at : nullptr;
}

// A copy or spill is already a read of this physical location. Stop
// each path on a low-byte/lane overwrite, transfer or unsupported effect.
// Only one such read is needed to make a caller-side write useful. It
// neither establishes an arity nor requires every path to read the slot.
template<bool Vector>
static unsigned read_entry_prefix(const Image &image,U32 target,unsigned wanted) {
    constexpr auto id=[](unsigned i){return Vector ? 16+i : EntryReads::win[i];};
    constexpr unsigned count=Vector ? 6 : 4;
    const auto range=image.function_range(target);
    if (!range || range->first!=target || range->second<=target) return 0;
    auto bytes=image.at(target,true);
    constexpr unsigned limit=48,window=2048;
    const auto size=std::min<std::size_t>({bytes.size(),range->second-target,window});
    if (!size || !image.readonly_section(target,size,true)) return 0;
    bytes=bytes.first(size);
    struct Path { unsigned off,mask; bool basic_leaf; };
    std::array<Path,limit+1> todo;
    todo[0]={0,wanted,false};
    // Bits 0..3 (0..5 for vectorcall) are visited input positions.
    // Mark interiors separately to reject conflicting branch boundaries.
    constexpr std::uint8_t interior=0x80,branch_target=0x40,possible_subleaf=0x10;
    std::array<std::uint8_t,window> marks{};
    unsigned used=0,queued=1,budget=limit;
    while (queued && budget && used!=wanted) {
        auto [off,mask,basic_leaf]=todo[--queued];
        EntryReads inputs(false);
        if constexpr (Vector) inputs.vectors=count;
        while (off<size && budget) {
            if (marks[off]==interior) return 0;
            unsigned seen=marks[off];
            // ECX may be read on an indexed path even if a basic
            // CPUID leaf reached this instruction first. The reverse
            // visit cannot supply a new read. Other inputs are unchanged.
            if constexpr (!Vector)
                if (!basic_leaf && !(seen&possible_subleaf)) seen&=~1u;
            mask&=~(used|seen);
            if (!mask) break;
            --budget;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data_selected(bytes.subspan(off),ins,v)) break;
            const auto next=off+ins.length;
            if (!(marks[off]&((1u<<count)-1))) {
                for (unsigned j=off+1;j<next;++j) {
                    if (marks[j]) return 0;
                    marks[j]=interior;
                }
            }
            marks[off]|=static_cast<std::uint8_t>(mask);
            if constexpr (!Vector)
                if (!basic_leaf && (mask&1u)) marks[off]|=possible_subleaf;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!ins.raw.imm[0].is_relative || ins.address_width!=64 || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                    ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) break;
                const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
                if (dest>=0 && std::uint64_t(dest)<size) {
                    if (marks[dest]==interior) return 0;
                    marks[dest]|=branch_target;
                    todo[queued++]={static_cast<unsigned>(dest),mask,basic_leaf};
                }
                if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
            } else {
                EntryReads::Live live{};
                live.basic_leaf=basic_leaf;
                for (unsigned i=0;i<count;++i) live[id(i)]=(mask>>i)&1u;
                if (!inputs.inspect(image,{target+off,UINT32_MAX,ins.length},live,ins,v)) break;
                basic_leaf=live.basic_leaf;
                for (unsigned i=0;i<count;++i) if (mask&(1u<<i)) {
                    if (inputs.observed[id(i)]!=UINT32_MAX) used|=1u<<i;
                    if (!live[id(i)]) mask&=~(1u<<i);
                }
            }
            off=next;
        }
    }
    return used;
}

// With an open exit, an indirect edge might enter after a definition.
// Keep the instruction and its location only for the local fall-through
// path. Never substitute it in a signature or infer a missing argument.
// Require a real input read so that unrelated immediates stay out of a
// one-line answer, even when the target has no closed prototype.
static std::string local_register_writes(const Image &image,const FunctionCode &code,
        decltype(FunctionCode::ops)::const_iterator at,U32 row_start) {
    if (code.partial.empty() || code.overlap || code.fragment || code.resume_rva ||
        code.apx || code.switch_limited) return {};
    if (!code.partial.starts_with("unresolved indirect jump") &&
        !code.partial.starts_with("interrupt transfer") &&
        !code.partial.starts_with("table bounds proven on known paths only") &&
        !code.partial.starts_with("extent ends at fall-through")) return {};
    unsigned wanted=15;
    if (const auto known=code.known_calls.find(at->first);known!=code.known_calls.end()) {
        const auto &site=known->second;
        if (site.observed && !site.incomplete) wanted&=site.inputs;
        wanted&=~(site.vectors|site.prepared);
        if (site.literals) wanted&=~site.literals->mask;
    }
    if (!wanted) return {};
    CallWrites writes;
    writes.path_literals=true;
    const auto literals=nearby_call_literals(image,code,at,slots(image),wanted,&writes);
    if (!literals.mask) return {};
    const auto used=read_entry_prefix<false>(image,*at->second.direct,literals.mask);
    std::string out;
    for (unsigned i=0;i<writes.gpr.size();++i) {
        const auto ip=writes.gpr[i];
        if (!(used&(1u<<i)) || !ip || ip>=row_start) continue;
        const auto &op=code.ops.find(ip)->second;
        if (op.names || !direct_gpr_literal(op.ins,op.ops)) continue;
        // Quote the instruction. An open path must never be consumed as
        // a known value by readers which recognize [prior REG=VALUE].
        out+=out.empty() ? " [path " : ", ";
        const auto reg=ZydisRegisterGetString(op.ops[0].reg.value);
        out+=ZydisMnemonicGetString(op.ins.mnemonic);
        out+=' ';
        out+=reg;
        out+=',';
        out+=op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? call_number(literals.values[i]) : reg;
        out+="@+0x"+hex_rva(ip);
    }
    if (!out.empty()) out+="]";
    return out;
}

// A local spill can share an outgoing argument offset. Repeat a register
// store only when the target reads those entry bytes on all paths.
// A read is evidence for this position, not a count or a parameter type.
using StackReads=std::array<unsigned,CallWrites::store_count>;
static StackReads read_stack_prefix(const Image &image,U32 target) {
    StackReads result{};
    const auto range=image.function_range(target);
    if (!range || range->first!=target || target>=range->second ||
        image.go_code(target) || image.vectorcall_entry(target)) return result;
    auto bytes=image.at(target,true);
    std::array<FlowInstruction,32> path;
    const auto size=std::min<std::size_t>({bytes.size(),range->second-target,15*path.size()});
    if (!size || !image.readonly_section(target,size,true)) return result;
    bytes=bytes.first(size);
    struct Prefix {
        unsigned n=0,off=0,frames=0;
        EntryReads::Live live=EntryReads(false).initial();
    } prefix;
    // Stack normalization and reverse lookup now charge separately.
    unsigned remaining=2*128,join=0;
    OriginCache cache;
    const auto scan=[&](Prefix &p,StackReads &out,unsigned limit,unsigned split) {
        EntryReads reads(false);
        while (p.n<limit && p.off<size && remaining) {
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(bytes.subspan(p.off),ins,v)) break;
            const auto off=p.off,n=p.n++;
            p.off+=ins.length;
            const auto boundary=join ? join : split;
            if (off<boundary && boundary<p.off) {
                out={};
                break;
            }
            auto &op=path[n];
            op={target+off,UINT32_MAX,ins.length};
            // A compiler's first arm may end in JMP over the second
            // arm. Require the second arm to decode up to that join.
            const bool skip=p.off==split && relative_jump(ins);
            if (skip || (!split && flag_branch(ins))) {
                const auto to=std::int64_t(p.off)+ins.raw.imm[0].value.s;
                if (to<=p.off || to>=std::int64_t(size)) break;
                op.target=target+static_cast<U32>(to);
                if (!skip) {
                    op.flow=Flow::Conditional;
                    return static_cast<unsigned>(to);
                }
                op.flow=Flow::Jump;
                join=p.off=static_cast<unsigned>(to);
                continue;
            }
            EntryReads::Registers regs;
            regs.frame_copies=p.frames;
            const auto direct=reads.direct.size,count=reads.load_count();
            if (!reads.inspect(image,op,p.live,ins,v,&regs)) break;
            p.frames=EntryReads::frame_copies(ins,v,p.frames);
            if (reads.load_count()==count) continue;
            const auto bits=reads.load(reads.direct.size!=direct ? direct : count).bits;
            const StackBlock block{std::span(path).first(n+1)};
            const auto source=stack_origin(image,target,{&block,1},n,{0,bits,0},remaining,cache);
            if (!source || source->assumes_call_frame) continue;
            const auto at=source->incoming_address;
            if (at<40 || at%8 || at>=40+8*std::int64_t(out.size())) continue;
            auto &width=out[(at-40)/8];
            if (!width || width>bits) width=bits;
        }
        return 0u;
    };
    // Replay both arms from entry, including earlier stores and frame
    // changes. Reserve half the remaining steps for the taken arm and
    // let it reuse any unspent steps. Both reads must fit the store.
    const auto limit=static_cast<unsigned>(path.size());
    if (const auto to=scan(prefix,result,limit,0)) {
        const auto owner=image.runtime_piece(target);
        if (!owner || owner->entry!=target || owner->begin!=target || owner->handler_flags ||
            owner->entry_end!=owner->end || owner->end!=range->second) return result;
        auto taken=prefix;
        taken.off=to;
        const auto end=(prefix.n+limit)/2;
        StackReads a{},b{};
        scan(prefix,a,end,to);
        if (std::ranges::none_of(a,[](unsigned w){return w!=0;})) return result;
        scan(taken,b,limit-(prefix.n-taken.n),to);
        if (taken.off<join) return result;
        for (unsigned i=0;i<result.size();++i)
            if (!result[i] && a[i] && b[i]) result[i]=std::max(a[i],b[i]);
    }
    return result;
}

// The backward walk has already checked all register and hidden writes.
// Between the load and the transfer only simple stores at disjoint
// offsets from the same unchanged register can be ruled out as aliases.
static bool stored_load_current(const ZydisDecodedOperand &src,auto load,auto store) {
    const auto overlaps=[&](const ZydisDecodedOperand &v) {
        return src.mem.disp.value<v.mem.disp.value+v.size/8 &&
               v.mem.disp.value<src.mem.disp.value+src.size/8;
    };
    const auto &target=store->second.ops[0];
    if (target.mem.base==src.mem.base && overlaps(target)) return false;
    while (++load!=store) {
        const auto &op=load->second;
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if ((op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(op.ins,op.ops)) ||
                !frame_slot(v,op.ins.address_width) ||
                v.mem.base!=src.mem.base || overlaps(v)) return false;
        }
    }
    return true;
}

static bool stored_entry_known(const Image &image,const FunctionCode &code,U32 entry) {
    if (!code.bound || code.windowed || code.overlap || code.apx || code.fragment ||
        code.resume_rva || code.inferred || !code.partial.empty() || !code.jumps.empty() ||
        code.separate_cleanup || image.sysv_abi() || !windows_user_subsystem(image.pe.subsystem)) return false;
    const auto range=image.function_range(entry);
    return range && range->first==entry && range->second==*code.bound &&
           !image.go_code(entry) && !image.vectorcall_entry(entry);
}

// Express a scratch register in terms of the address or bytes still valid
// at the store. Register names denote their values at that point only.
static std::string stored_operand(const Image &image,const FunctionCode &code,
                                  decltype(FunctionCode::ops)::const_iterator store,bool live,
                                  U32 *definition) {
    if (!code.local_branches_known() || code.overlap || code.fragment || code.resume_rva ||
        (code.windowed && !code.window_incoming) || code.apx) return {};
    const auto &saved=store->second.ops[1];
    const auto reg=saved.reg.value;
    const auto vector=xmm_id(reg);
    const auto bits=store->second.ops[0].size;
    unsigned changed=0;
    auto at=store;
    for (unsigned n=0;n<12 && at!=code.ops.begin();++n) {
        const auto &[next,use]=*at;
        if (use.non_branch_entry || use.remote_label) break;
        const auto &[ip,op]=*--at;
        const auto &ins=op.ins;
        if (use.incoming || flag_branch(ins)) {
            // Only the bounded constant solver can combine predecessors.
            if (!live && vector<0 && !code.windowed && !code.separate_cleanup && code.partial.empty() &&
                code.switches.empty() && code.jumps.empty() && code.operand_names.empty()) {
                if (const auto literal=register_literal(image,code,store->first,saved))
                    return call_number(*literal);
            }
            break;
        }
        if (std::uint64_t(ip)+ins.length!=next || op.names || !visible_data(ins) ||
            fixed_width::literal_barrier(ins,image.pe.subsystem) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
        const auto m=ins.mnemonic;
        if (vector>=0 && (m==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(m))) break;
        bool vector_write=false;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            changed|=bit(v.reg.value);
            if (vector>=0 && xmm_id(v.reg.value)==vector) vector_write=true;
        }
        if (vector>=0 ? !vector_write : !(changed&bit(reg))) continue;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (ins.operand_count_visible!=2 || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) break;
        const bool narrow=dst.reg.value!=reg;
        if (vector>=0) {
            // Preserve raw bits without implying a floating type.
            if (narrow || !xmm_load_copy(ins,op.ops) || src.size!=bits || xmm_scalar_result_bits(ins)!=bits) break;
        } else {
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) break;
            // Only a low slice of a plain MOV keeps the same address.
            if (narrow && (live || m!=ZYDIS_MNEMONIC_MOV || full(dst.reg.value)!=full(reg) ||
                           dst.size<=bits || fixed_width::byte_shift(reg))) break;
        }
        // Avoid expanding a live register into a new store note.
        const bool extend=!live && (m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
                                    m==ZYDIS_MNEMONIC_MOVSXD) && src.size<dst.size;
        const auto value=[&](std::string input) {
            if (!extend) return input;
            return std::string(m==ZYDIS_MNEMONIC_MOVZX ? "u" : "i")+std::to_string(src.size)+"("+input+")";
        };
        if (extend && src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (!bit(src.reg.value) || (changed&bit(src.reg.value))) break;
            return value(ZydisRegisterGetString(src.reg.value));
        }
        if (ins.address_width!=64 || src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.index!=ZYDIS_REGISTER_NONE) break;
        if (src.mem.base==ZYDIS_REGISTER_RIP && m==ZYDIS_MNEMONIC_LEA && dst.size==64) {
            if (!image.loader_unchanged(ip,ins.length)) break;
            if (const auto target=xref::static_address(image,ip,ins,src)) return "image+0x"+hex_rva(*target);
            break;
        }
        if (!bit(src.mem.base) || (changed&bit(src.mem.base))) break;
        const bool load=vector>=0 || extend || (m==ZYDIS_MNEMONIC_MOV && dst.size==src.size);
        if (load) {
            if (src.mem.type!=ZYDIS_MEMOP_TYPE_MEM) break;
            // An exact MOV preserves the bytes read from a caller input.
            // A later overwrite may invalidate the local address, but
            // cannot change those bytes in the transfer register.
            const auto entry=code.ops.begin()->first;
            if (!narrow && !extend && frame_slot(src,ins.address_width) && ip-entry<64*15 &&
                stored_entry_known(image,code,entry)) {
                const auto slot=loaded_entry_slot(image,code,entry,at,src.size,vector>=0);
                if (slot>=5) return "entry.slot"+std::to_string(slot)+".u"+std::to_string(src.size);
            }
            if (!stored_load_current(src,at,store)) break;
        } else if (m!=ZYDIS_MNEMONIC_LEA || dst.size!=64 || !src.mem.disp.value) break;
        std::string address=ZydisRegisterGetString(src.mem.base);
        const auto offset=src.mem.disp.value;
        if (offset>0) address+='+';
        if (offset) address+=std::to_string(offset);
        if (definition && !narrow && vector<0) *definition=ip;
        return load ? value("["+address+"]") : address;
    }
    return {};
}

// The temporary may already have been reused when the call is reached.
// Follow the entry fallthrough only as far as the store, rejecting all
// joins. A forward branch can skip the store but cannot feed it here.
static std::string stored_entry_source(const Image &image,const FunctionCode &code,
                                       decltype(FunctionCode::ops)::const_iterator store,Reg reg) {
    const auto entry=code.ops.begin()->first;
    if (store->first-entry>192 || fixed_width::byte_shift(reg) || !stored_entry_known(image,code,entry)) return {};
    Copies state;
    for (unsigned i=0;i<std::size(win);++i) state.regs[win[i]-ZYDIS_REGISTER_RAX]=i+1;
    unsigned left=24;
    auto next=entry;
    for (auto it=code.ops.begin();;++it) {
        const auto &[ip,op]=*it;
        if (ip!=next || op.incoming || op.remote_label || op.non_branch_entry || op.names) return {};
        if (it==store) break;
        const bool skips=op.ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
            op.ins.mnemonic!=ZYDIS_MNEMONIC_XBEGIN && op.direct && *op.direct>store->first;
        if (!left-- || (!skips && fixed_width::literal_barrier(op.ins,image.pe.subsystem))) return {};
        state.step(image,ip,op);
        next=ip+op.ins.length;
    }
    const auto copy=state.regs[gpr_number(reg)];
    const auto slot=copy&Copies::slot;
    const auto bits=store->second.ops[1].size;
    if (!slot || (bits>32 && (copy&Copies::narrow))) return {};
    return std::string("entry.")+ZydisRegisterGetString(physical_register(win[slot-1],bits));
}

static FunctionBody::StoreOrigin *stored_source(const Image &image,const FunctionCode &code,
        decltype(FunctionCode::ops)::const_iterator store,FocusedCall *focus) {
    if (!focus || !focus->caller || code.automatic_types || image.project) return {};
    auto &body=*focus->caller;
    if (body.split_entry || code.ops.size()>4096 || !code.local_branches_known() ||
        !stored_entry_known(image,code,code.ops.begin()->first)) return {};
    if (!body.store_origins) focused_copies(image,code,body,true);
    auto &stores=*body.store_origins;
    const auto at=std::ranges::lower_bound(stores,store->first,{},&FunctionBody::StoreOrigin::ip);
    if (at==stores.end() || at->ip!=store->first ||
        (store->second.ops[1].size>32 && (at->copy&Copies::narrow))) return {};
    return &*at;
}

// Name the source at the store, even if the caller subsequently reuses
// it. A vector copy describes low bits without implying a float type.
static std::string stack_store_source(const Image &image,const FunctionCode &code,
                                     decltype(FunctionCode::ops)::const_iterator store,bool live=false,
                                     FocusedCall *focus=nullptr,U32 *definition=nullptr) {
    const auto &op=store->second;
    const auto *v=op.ops;
    if (op.names) return {};
    // Name the condition at the original writer. EFLAGS at the call
    // can differ, so never turn it into a boolean at the call site.
    if (stack_setcc(op.ins,v[0])) return ZydisMnemonicGetString(op.ins.mnemonic);
    if (op.ins.operand_count_visible!=2 || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY || v[0].actions!=ZYDIS_OPERAND_ACTION_WRITE) return {};
    const auto reg=v[1].reg.value;
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && gpr_number(reg)>=0 && v[0].size==v[1].size) {
        if (auto source=stored_operand(image,code,store,live,definition);!source.empty()) return source;
        if (auto source=stored_entry_source(image,code,store,reg);!source.empty()) return source;
        if (const auto *value=stored_source(image,code,store,focus)) {
            if (const auto slot=value->copy&Copies::slot) {
                if (value->copy&Copies::saved) focus->saved=true;
                return std::string("entry.")+ZydisRegisterGetString(physical_register(win[slot-1],v[1].size));
            }
        }
        if (live) return {};
        return ZydisRegisterGetString(reg);
    }
    if (xmm_store_copy(op.ins,v) && (v[0].size==32 || v[0].size==64)) {
        if (auto source=stored_operand(image,code,store,live,nullptr);!source.empty()) return source;
        return std::string(ZydisRegisterGetString(reg))+".lo"+std::to_string(v[0].size);
    }
    return {};
}

// A one-line request can omit a separate XOR whose flags must survive,
// or a setter before a stack spill. Keep those instructions in the body.
// Label the physical write separately from proven arguments.
std::string focused_call_literals(const Image &image,const FunctionCode &code,FunctionBody &body,U32 call,U32 row_start,
                                 FocusedCall &focus,bool listing,U32 landing) {
    if (image.sysv_abi() || image.is_elf() || image.project || code.inferred ||
        code.automatic_types || code.ops.empty()) return {};
    if (!code.windowed && !code.bound) return {};
    const auto at=code.ops.find(call);
    if (at==code.ops.end() || !at->second.direct || at->second.remote_label ||
        at->second.ins.length!=5 || *at->second.direct==call+5) return {};
    // A recursive CALL to the exact entry is linked locally. Report
    // the physical write without inferring the function from itself.
    if (at->second.destination && (*at->second.direct!=code.ops.begin()->first ||
        at->second.destination!=&code.ops.begin()->second)) return {};
    // Padding on a different exit leaves the function partial. It
    // does not add an entry between the last physical write and this
    // CALL. Keep these facts local to the selected row. A recursive
    // edge cannot independently establish its own argument layout.
    const bool recursive=at->second.destination!=nullptr;
    if (code.windowed && !code.window_incoming && !body.call_exits.value_or(false)) {
        if (recursive || landing || listing) return {};
        return local_register_writes(image,code,at,row_start);
    }
    // A full teardown at every indirect exit, or a separate check
    // of all dispatch spills across helper calls, can establish
    // local writes without turning a partial graph into a signature.
    const bool restored=!recursive && local_call_writes(image,code,body);
    if (!restored && !code.guard_entries_known() &&
        !padded_call_extent(image,code,code.ops.begin()->first)) {
        if (recursive || landing || listing) return {};
        return local_register_writes(image,code,at,row_start);
    }
    const bool local_inputs=row_start<=call && !recursive && !listing && !landing && !code.apx && !code.overlap &&
        !code.resume_rva && !code.switch_limited && code.breakpoints!=FunctionCode::Breakpoints::Rejoined;
    unsigned wanted=15,wide=0,observed=0,lanes=0,doubles=0,copies=0;
    const FunctionCode::KnownCall *stack_scalars=nullptr,*arguments=nullptr;
    bool stack=true;
    if (const auto found=code.known_calls.find(call);found!=code.known_calls.end()) {
        const auto &site=found->second;
        if (!site.observed) return {};
        wide=site.inputs&site.wide&~site.vectors;
        if (!recursive && (site.incomplete || ((!code.partial.empty() || listing) && !site.sequence_setup)))
            observed=site.inputs&~site.vectors&15u;
        if (site.literals) {
            wide&=~site.literals->mask;
            observed&=~site.literals->mask;
        }
        wanted=site.incomplete ? wanted&~(site.inputs|site.prepared|site.vectors) : 0;
        stack=site.incomplete && !site.stack[0];
        // A positional XMM operand still names only a location. Keep
        // its prior setter on the focused row unless the expression
        // already supplies the scalar value.
        if (local_inputs)
            copies=site.inputs&~(site.vectors|site.entry_reads|(site.literals ? site.literals->mask : 0u))&15u;
        if (!site.incomplete && !recursive && !listing && !landing) {
            arguments=&site;
            using Call=FunctionCode::KnownCall;
            if (site.prepared_values && site.stack_floating)
                for (unsigned i=0;i<site.stack.size() && site.stack[i];++i)
                    if ((site.stack_floating&(1u<<i)) && (*site.prepared_values)[i].kind==Call::PreparedValue::Vector) {
                        stack_scalars=&site;
                        break;
                    }
            lanes=site.inputs&site.vectors;
            doubles=site.wide&lanes;
            if (lanes && site.prepared_values) {
                for (unsigned i=0;i<4;++i)
                    if ((*site.prepared_values)[Call::xmm_base+i].kind==Call::PreparedValue::Scalar)
                        lanes&=~(1u<<i);
            }
        }
    }
    if (!wide && !wanted && !observed && !stack && !lanes && !stack_scalars && !copies) return {};
    CallWrites writes;
    writes.requested_copies=copies|(local_inputs ? wanted : 0);
    // Cleanup calls have their own incoming state. Check only physical
    // GPR writes since the last possible entry, with no inherited frame.
    writes.landing=landing;
    writes.addresses=landing ? 0 : wide|wanted;
    writes.verified_local=!code.partial.empty();
    // Stacked stores can have been compacted into text, or a group of
    // writes. Their instruction addresses survive in the decoded code.
    if (stack && !landing && (!recursive || code.partial.empty()))
        writes.slots=(1u<<writes.stack.size())-1;
    // A scalar load can precede the eight visible rows while integer
    // stores prepare aggregate inputs. Look up its physical assignment
    // in the same short instruction window as the stack writes.
    // Direct self calls cannot establish their own signature. Their
    // preceding register assignments are still locally observable, just
    // like the stores above. Never turn these into positional arguments.
    if (!landing) writes.vectors=wanted|lanes;
    const auto literals=nearby_call_literals(image,code,at,slots(image),wanted|observed,&writes);
    // Most calls need no frame pass. If a store through RBP may
    // alias a stack preparation, retry only the stack walk with a
    // coordinate proved on every path into this call. Never share
    // this interpretation with another function or with the assembler.
    unsigned saved_stores=0;
    if (writes.uses_base && code.partial.empty()) {
        if (const auto *frames=focused_frames(image,code,body,call);frames && frames->base) {
            CallWrites retry;
            retry.base=frames->base&~FrameCopies::saved;
            retry.slots=(1u<<retry.stack.size())-1;
            nearby_call_literals(image,code,at,slots(image),0,&retry);
            if (frames->base&FrameCopies::saved)
                for (unsigned i=0;i<retry.stack.size();++i)
                    if (retry.stack[i]!=writes.stack[i]) saved_stores|=1u<<i;
            writes.stack=retry.stack;
        }
    }
    // A verified input can use its address in the call itself. A spare
    // register is only an observed prior write, never a new argument.
    focus.site=call;
    // Reuse the walk that checked intervening writes and side entries.
    // Quote only an address, never the contents at that address.
    const auto local_address=[&](unsigned i)->std::optional<U32> {
        const auto pc=writes.assigned[i];
        if (!local_inputs || !pc || pc>=row_start || writes.frame[i]) return {};
        const auto &op=code.ops.find(pc)->second;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || op.ins.address_width!=64 ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ops[1].mem.base!=ZYDIS_REGISTER_RIP ||
            (op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT) || !image.loader_unchanged(pc,op.ins.length)) return {};
        return xref::static_address(image,pc,op.ins,op.ops[1]);
    };
    for (auto mask=wide&15u;mask;mask&=mask-1) {
        const unsigned i=std::countr_zero(mask);
        if (const auto addr=local_address(i)) {
            focus.image_addresses|=1u<<i;
            focus.image_rva[i]=*addr;
        }
    }
    // A join or a distant setter can be outside the adjacent walk.
    // Quote its own program point, never the memory state at the call.
    if (arguments && (writes.unreached&copies)) {
        if (const auto *saved=focused_writers(image,code,body,call))
            for (auto mask=writes.unreached&copies;mask;mask&=mask-1) {
                const auto i=std::countr_zero(mask);
                if (writes.assigned[i] || !saved->pcs[i]) continue;
                writes.assigned[i]=saved->pcs[i];
                writes.computed|=1u<<i;
                writes.historical|=1u<<i;
            }
    }
    unsigned prior_copies=0;
    // An older setter belongs only on the one-row call query. A
    // whole body already contains the operation, in execution order.
    for (auto mask=arguments ? writes.computed&copies : 0;mask;mask&=mask-1) {
        const auto i=std::countr_zero(mask);
        const auto pc=writes.assigned[i];
        if (!pc || (pc>=row_start && pc<=call) || writes.frame[i] || (focus.image_addresses&(1u<<i))) continue;
        const auto &op=code.ops.find(pc)->second;
        if (op.object_inputs[1] || !snapshot_covers(op.ops[0].size,physical_width(*arguments,i)) ||
            !image.loader_unchanged(pc,op.ins.length)) continue;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ops[0].size==64 &&
            op.ops[1].mem.base==op.ops[0].reg.value &&
            (op.fixed_index ? !op.index_displacement :
             op.ops[1].mem.index==ZYDIS_REGISTER_NONE && !op.ops[1].mem.disp.value)) continue;
        focus.assigned[i]=pc;
        focus.computed|=1u<<i;
        focus.historical|=writes.historical&(1u<<i);
    }
    for (auto mask=writes.copied;mask;mask&=mask-1) {
        const auto i=std::countr_zero(mask);
        if (writes.assigned[i]>=row_start) continue;
        // The callee can confirm a physical read without proving
        // a signature. Keep such MOVs out of the argument list.
        if (wanted&(1u<<i)) {
            if (!writes.frame[i] && !(literals.mask&(1u<<i))) prior_copies|=1u<<i;
            continue;
        }
        const auto &v=code.ops.find(writes.assigned[i])->second.ops[1];
        focus.copied|=1u<<i;
        focus.sources[i]=v.reg.value;
    }
    for (unsigned i=0;i<writes.frame.size();++i) {
        if (!writes.frame[i]) continue;
        if (!(wide&(1u<<i)) && writes.assigned[i]<row_start) continue;
        focus.frame[i]=writes.frame[i];
        focus.assigned[i]=writes.assigned[i];
        focus.addresses|=1u<<i;
    }
    if ((wide&~focus.addresses) && !recursive && !landing && code.partial.empty()) {
        if (const auto *frames=focused_frames(image,code,body,call)) {
            for (unsigned i=0;i<frames->offsets.size();++i) {
                const auto value=frames->offsets[i];
                if (!value || !(wide&(1u<<i)) || (focus.addresses&(1u<<i))) continue;
                focus.frame[i]=value&~FrameCopies::saved;
                focus.assigned[i]=writes.assigned[i];
                focus.addresses|=1u<<i;
                if (value&FrameCopies::saved) focus.saved_frames|=1u<<i;
            }
        }
    }
    // A caller can clear a vector early for a conversion after a private
    // leaf. Omit the write if the complete leaf never touches that vector.
    unsigned unused=0;
    if (std::ranges::any_of(writes.xmm,[](U32 pc){return pc!=0;}))
        direct_leaf_untouched(image,call,at->second.ins,&unused);
    // The physical proof already stopped at aliases, transfers and
    // extra entries. A hidden assignment remains valid whether earlier
    // rows were grouped, omitted or outside the current display page.
    const auto prior=[&](U32 pc) -> const FunctionOp * {
        if (!pc || pc>=row_start) return nullptr;
        const auto &op=code.ops.find(pc)->second;
        return op.names ? nullptr : &op;
    };
    std::string out;
    const auto write=[&](U32 pc,std::string text) {
        out+=out.empty() ? " [prior " : ",";
        out+=text+"@+0x"+hex_rva(pc);
    };
    const auto add=[&](U32 pc,std::string key,std::string value) {
        write(pc,key+"="+value);
    };
    if (prior_copies) prior_copies=read_entry_prefix<false>(image,*at->second.direct,prior_copies);
    unsigned pending_vectors=0;
    for (unsigned i=0;i<writes.gpr.size();++i) {
        if (prior_copies&(1u<<i)) {
            const auto &op=code.ops.find(writes.assigned[i])->second;
            add(writes.assigned[i],ZydisRegisterGetString(op.ops[0].reg.value),
                ZydisRegisterGetString(op.ops[1].reg.value));
        }
        if (wanted&(1u<<i))
            if (const auto addr=local_address(i))
                add(writes.assigned[i],ZydisRegisterGetString(slots(image)[i]),"image+0x"+hex_rva(*addr));
        if (writes.frame[i] && (wanted&(1u<<i)) && writes.assigned[i] && writes.assigned[i]<row_start)
            add(writes.assigned[i],ZydisRegisterGetString(slots(image)[i]),"rsp+"+std::to_string(writes.frame[i]));
        const auto bit=1u<<i;
        if (literals.mask&bit) {
            if (observed&bit) {
                // The row already has this location. Spell the actual
                // write once and keep any assignment in the row intact.
                if (writes.gpr[i]<row_start) {
                    const auto &op=code.ops.find(writes.gpr[i])->second;
                    if (!op.names) {
                        focus.present|=bit;
                        focus.constants[i]=literals.values[i];
                        if (op.ins.operand_count_visible && op.ops[0].size==32) focus.dwords|=bit;
                    }
                }
            } else if (const auto *op=prior(writes.gpr[i])) {
                // REP can establish its implicit count register.
                const auto reg=op->ins.operand_count_visible ? op->ops[0].reg.value : slots(image)[i];
                add(writes.gpr[i],ZydisRegisterGetString(reg),call_number(literals.values[i]));
            }
        }
        const auto pc=writes.xmm[i];
        if (!pc || (unused&(1u<<i))) continue;
        if (!prior(pc)) continue;
        const auto source=nearby_xmm_literal(image,code,code.ops.find(pc));
        if ((lanes&bit) && source.bits!=128 && source.bits!=((doubles&bit) ? 64u : 32u)) continue;
        if (!source.value) {
            pending_vectors|=1u<<i;
            continue;
        }
        if (source.bits==128) add(pc,"xmm"+std::to_string(i),"0");
        else if (auto text=Image::float_text(*source.value,source.bits);!text.empty())
            add(pc,xmm_part({i,source.bits==32 ? 1u : 3u}),std::move(text));
    }
    if ((pending_vectors&lanes) || stack_scalars)
        focused_scalars(image,code,body,pending_vectors&lanes,doubles,stack_scalars,focus);
    const bool extra_vectors=!lanes && !arguments && !recursive && local_inputs &&
        (std::ranges::any_of(writes.xmm,[](U32 pc){return pc!=0;}) || image.vectorcall_entry(*at->second.direct));
    if (pending_vectors || extra_vectors) {
        const auto used=lanes ? lanes&pending_vectors :
            read_entry_prefix<true>(image,*at->second.direct,pending_vectors|(extra_vectors ? 0x30u : 0u));
        for (unsigned i=0;i<writes.xmm.size();++i) if (used&(1u<<i)) {
            const auto pc=writes.xmm[i];
            auto text=focused_vector_write(image,pc,code.ops.find(pc)->second);
            if (!text.empty()) write(pc,std::move(text));
        }
        // Preserve XMM4/5 as physical, location-qualified writes. There
        // is deliberately no source ordinal or four-register signature.
        unsigned extra=used&0x30u,work=48;
        std::array<U32,2> high{};
        auto before=at;
        while (extra && work-- && before!=code.ops.begin() && !before->second.incoming &&
               !before->second.non_branch_entry) {
            const auto ip=before->first;
            const auto &[pc,op]=*--before;
            if (pc+op.ins.length!=ip || op.as_flow(pc,image.pe.subsystem).flow!=Flow::Next ||
                restores_vector_state(op.ins.mnemonic) || op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL) break;
            ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
            const auto operands=data_operands(image,pc,op,scratch);
            if (!operands.data()) break;
            for (const auto &a:operands) if (a.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                const auto id=xmm_id(a.reg.value);
                if (id<4 || id>5 || !(extra&(1u<<id))) continue;
                extra&=~(1u<<id);
                if (pc<row_start && &a==operands.data() && a.actions&ZYDIS_OPERAND_ACTION_WRITE) high[id-4]=pc;
            }
        }
        for (const auto pc:high) if (pc) {
            auto text=focused_vector_write(image,pc,code.ops.find(pc)->second);
            if (!text.empty()) write(pc,std::move(text));
        }
    }
    std::optional<StackReads> stack_reads;
    for (unsigned i=0;i<writes.stack.size();++i) {
        if (!writes.stack[i]) continue;
        const auto store=code.ops.find(writes.stack[i]);
        if (store==code.ops.end() || store->second.names) continue;
        const auto *v=store->second.ops;
        if (writes.stack[i]>=row_start) {
            // This store is already in the selected row. Let its
            // assignment show the source without a second prior list.
            if (!listing && store->second.ins.operand_count_visible==2 &&
                v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && bit(v[1].reg.value))
                focus.grouped_store=true;
            continue;
        }
        const auto bits=v[0].size;
        const auto value=store->second.ins.operand_count_visible==2 && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ?
            std::optional{PreparedArguments::number(v[1].imm.value.u,bits).value} : stored_register(image,code,store,writes.verified_local);
        if (!value || (!i && bits<32)) {
            if (listing || landing) continue;
            if (!stack_reads) stack_reads=read_stack_prefix(image,*at->second.direct);
            if (!(*stack_reads)[i] || (*stack_reads)[i]>bits) continue;
        }
        auto source=value ? call_number(*value) : stack_store_source(image,code,store,false,&focus);
        if (source.empty()) continue;
        if (saved_stores&(1u<<i)) focus.saved=true;
        add(writes.stack[i],"mem"+std::to_string(bits)+"[rsp+"+std::to_string(32+8*i)+"]",std::move(source));
    }
    if (!out.empty()) out+="]";
    return out;
}

std::string focused_call_copies(const Image &image,const FunctionCode &code,U32 call,
                               std::span<const BodyRow *const> earlier) {
    if (earlier.empty() || !image.is_elf() || !image.sysv_abi() || image.project) return {};
    const auto layout=code.known_calls.find(call);
    if (layout==code.known_calls.end()) return {};
    const auto &w=layout->second;
    if (!w.observed || !w.incomplete) return {};
    const auto regs=slots(image);
    auto it=code.ops.find(call);
    if (it==code.ops.end()) return {};
    std::array<std::string,6> values;
    unsigned count=0,written=0;
    for (unsigned fuel=0;fuel<8 && it!=code.ops.begin();++fuel) {
        const auto &right=it->second;
        const auto next=it->first;
        if (right.incoming || right.non_branch_entry || right.remote_label) break;
        const auto &[ip,op]=*--it;
        const auto &ins=op.ins;
        if (std::uint64_t(ip)+ins.length!=next || op.names ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.address_width!=64 ||
            code.transfers.contains(ip)) break;
        // Accept only decoded one-byte NOPs here. They consume the same
        // backward fuel and cannot carry a branch label across a copy.
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP && ins.length==1 &&
            ins.operand_count==0 && ins.operand_count_visible==0) continue;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count!=2 ||
            ins.operand_count_visible!=2) break;
        const auto &a=op.ops[0],&b=op.ops[1];
        if (a.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            a.actions!=ZYDIS_OPERAND_ACTION_WRITE || b.actions!=ZYDIS_OPERAND_ACTION_READ ||
            (a.size!=32 && a.size!=64) || a.size!=b.size || !bit(a.reg.value) || !bit(b.reg.value)) break;
        const auto dest=full(a.reg.value);
        if (dest==ZYDIS_REGISTER_RSP || dest==ZYDIS_REGISTER_RBP) break;
        const auto dst_bit=bit(dest);
        if (written&dst_bit) continue;
        written|=dst_bit;
        const auto slot=std::ranges::find(regs,dest);
        if (slot==regs.end()) continue;
        const auto n=static_cast<unsigned>(slot-regs.begin()),m=1u<<n;
        if (n>=w.count || !(w.inputs&m) || (w.bytes&m) || (w.words&m) ||
            (w.wide&m ? 64 : 32)!=a.size || w.forwarded[n] ||
            (w.literals && (w.literals->mask&m))) continue;
        // A proof must be attached to its own old semantic row, rather
        // than the raw address hidden by another group or transform.
        if (std::none_of(earlier.begin(),earlier.end(),[&](const auto *row){
            return row->rva==ip && row->op==&op && row->kind==BodyRowKind::Statement &&
                row->count==1 && row->compact_count==1 && !row->has_action() &&
                !row->compact_label && row->region==RegionForm::None;
        })) continue;
        values[n]=std::string(ZydisRegisterGetString(a.reg.value))+"="+
            ZydisRegisterGetString(b.reg.value)+"@+0x"+hex_rva(ip);
        ++count;
    }
    if (count<2) return {};
    std::string out=" [prior ";
    for (const auto &value:values) if (!value.empty()) {
        if (!out.ends_with(' ')) out+=',';
        out+=value;
    }
    return out+"]";
}

CallArgumentValues nearby_call_values(const Image &image,const FunctionCode &code,const BodyRow &call,
                                      std::span<const BodyRow *const> preceding,RenderStatement statement,
                                      unsigned window_unused,bool local_setters) {
    CallArgumentValues result;
    if (call.kind!=BodyRowKind::ForwardCall || call.compact_label || call.region!=RegionForm::None ||
        call.op->incoming || call.op->non_branch_entry || call.op->no_return ||
        (code.windowed && !window_unused) || (!code.partial.empty() && !local_setters))
        return result;
    const auto known=code.known_calls.find(call.rva);
    if (known==code.known_calls.end() || !known->second.observed || known->second.incomplete || !known->second.count)
        return result;
    const auto &site=known->second;
    if (site.sysv && call.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP) return result;
    const auto args=slots(image).first(site.count);
    unsigned read_after=0,written_after=0;
    // A declared Win64 API has no flag inputs. Keep an XOR explicit if
    // any later instruction observes its flags, even past the call.
    bool discard_flags=site.fixed_import && !call.op->live_flags_after;
    auto after=call.rva;
    unsigned matched=0;
    for (unsigned i=0;i<preceding.size() && i-matched<6;++i) {
        const auto &row=*preceding[i];
        const auto adjacent=[&](const BodyRow &r,U32 end) {
            return r.op && r.region==RegionForm::None && r.indented==call.indented &&
                !r.compact_label && r.compact_count==1 && r.count==1 && !r.compact_exit() &&
                !r.op->incoming && !r.op->non_branch_entry && !r.op->remote_label &&
                !r.op->guard_end && !r.op->loop_head && r.rva!=code.ops.begin()->first &&
                r.rva+r.op->ins.length==end && !code.transfers.contains(r.rva);
        };
        if (!adjacent(row,after)) break;
        const auto &op=*row.op;
        if (local_setters) {
            // There is no proof that the destination is dead on an
            // unresolved exit. Preserve the physical assignment inside
            // its slot. Only independent complete definitions can move.
            if (row.kind!=BodyRowKind::Statement || row.late_preview || op.names ||
                op.object_inputs[0] || op.object_inputs[1] || op.ins.operand_count_visible!=2 ||
                address_hint(op.ins) || (op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
                op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size<32) break;
            const auto &src=op.ops[1];
            if (!(op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                    (src.type==ZYDIS_OPERAND_TYPE_REGISTER || src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)) &&
                op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA) break;
            const auto reg=full(op.ops[0].reg.value);
            const auto pos=std::find(args.begin(),args.end(),reg);
            if (pos==args.end()) break;
            const auto idx=static_cast<unsigned>(pos-args.begin());
            const auto write=bit(reg),read=inputs(src);
            if (!(site.inputs&~site.vectors&(1u<<idx)) || physical_width(site,idx)!=op.ops[0].size ||
                (write&(read_after|written_after)) || (read&written_after)) break;
            auto assignment=statement(image,row.rva,op,true,false);
            if (assignment.empty()) break;
            result.values[idx]=std::move(assignment);
            result.remove_rows|=1u<<i;
            written_after|=write;
            read_after|=read;
            after=row.rva;
            continue;
        }
        if (row.kind==BodyRowKind::Stack && i+1<preceding.size() && site.literals &&
            popped_gpr(op.ins,op.ops) && call.op->direct && !site.sequence_setup && !code.windowed &&
            !image.sysv_abi()) {
            // The following PUSH or CALL overwrites the temporary slot.
            // Preserve any register still needed by another statement
            // or the caller's return, including a possible second result.
            const auto &push=*preceding[i+1];
            if (push.kind!=BodyRowKind::Assembly || !adjacent(push,row.rva) ||
                !pushed_literal(push.op->ins,push.op->ops)) break;
            const auto reg=op.ops[0].reg.value;
            const auto pos=std::find(args.begin(),args.end(),reg);
            if (pos==args.end()) break;
            const auto idx=static_cast<unsigned>(pos-args.begin());
            const auto mask=1u<<idx;
            if (!(site.literals->mask&site.inputs&~(site.literals->stack_addresses|site.vectors)&mask) ||
                site.literals->values[idx]!=pushed_number(*push.op)) break;
            if (!(bit(reg)&(read_after|written_after)) &&
                dead_from(image,code,call.rva+call.op->ins.length,reg)) {
                result.values[idx]=call_literal(site,idx);
                result.remove_rows|=3u<<i;
            }
            written_after|=bit(reg);
            after=push.rva;
            ++i;
            ++matched;
            continue;
        }
        if (row.kind!=BodyRowKind::Statement) break;
        const auto m=op.ins.mnemonic;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
            address_hint(op.ins) || (op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) break;
        ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,row.rva,op,scratch);
        if (!operands.data()) break;
        const bool clear=zero(op);
        unsigned reads=0,writes=0;
        bool load=false;
        for (const auto &v:operands) {
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                reads|=inputs(v);
                load|=m!=ZYDIS_MNEMONIC_LEA && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ);
            } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (!clear && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) reads|=bit(v.reg.value);
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) writes|=bit(v.reg.value);
            }
        }
        if (load || (writes&bit(ZYDIS_REGISTER_RSP))) break;
        const auto &dst=op.ops[0];
        const auto *flags=op.ins.cpu_flags;
        const bool pure=op.ins.operand_count_visible==2 && !op.names && !op.object_inputs[0] && !op.object_inputs[1] &&
            dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>=32 && writes==bit(dst.reg.value) &&
            ((clear && discard_flags) ||
             !(flags && (op.live_flags_after&(flags->modified|flags->set_0|flags->set_1|flags->undefined)))) &&
            (clear || m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX ||
             m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_LEA);
        if (pure && !(writes&(read_after|written_after)) && !(reads&written_after)) {
            const auto r=full(dst.reg.value);
            const auto pos=std::find(args.begin(),args.end(),r);
            if (pos!=args.end()) {
                const auto index=static_cast<unsigned>(pos-args.begin());
                const auto width=physical_width(site,index);
                const auto literal=call_literal(site,index);
                // The physical SysV list can mix independent integer,
                // SSE and memory positions. Keep explicit extensions
                // outside it, so the submitted GPR width stays visible.
                const bool extension=site.sysv && (width!=dst.size || m==ZYDIS_MNEMONIC_MOVZX ||
                    m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD);
                if (!extension && !(site.vectors&(1u<<index)) &&
                    (!literal.empty() || width==dst.size || (width==64 && dst.size==32))) {
                    if (code.windowed ? (window_unused&(1u<<index))!=0 :
                        dead_from(image,code,call.rva+call.op->ins.length,r,site.fixed_import)) {
                        auto expression=literal;
                        if (expression.empty()) {
                            expression=statement(image,row.rva,op,false,false);
                            const auto equal=expression.find(" = ");
                            if (equal!=expression.npos && expression.ends_with(';')) {
                                expression.erase(0,equal+3);
                                expression.pop_back();
                                if (dst.size==32 && (width==64 || m==ZYDIS_MNEMONIC_LEA))
                                    expression="u32("+expression+")";
                            } else expression.clear();
                        }
                        if (!expression.empty()) {
                            // Removing a standalone LEA also removes its late
                            // string evidence. Move the already selected text
                            // to this argument, without probing other inputs.
                            if (row.late_preview && m==ZYDIS_MNEMONIC_LEA)
                                if (const auto addr=xref::static_address(image,row.rva,op.ins,op.ops[1]))
                                    expression.append(" /* ").append(image.literal(*addr)).append(" */");
                            if (width==64 && dst.size==64 && literal.empty() && register_copy(op))
                                result.copies|=1u<<index;
                            result.values[index]=std::move(expression);
                            result.remove_rows|=1u<<i;
                        }
                    }
                }
            }
        }
        if (flags && flags->tested) discard_flags=false;
        read_after|=reads;
        written_after|=writes;
        after=row.rva;
    }
    return result;
}

const FunctionOp *call_input_copy(const FunctionCode &code,const FunctionOp &producer,const BodyRow &call,
                                  bool selected) {
    if (call.entry_inputs || call.preview_input || !call.op->direct || call.op->linked() ||
        call.region!=RegionForm::None || call.compact_exit() ||
        !call.count || call.count>7 || call.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL) return nullptr;
    auto it=code.ops.find(call.rva);
    if (it==code.ops.end() || !register_copy(it->second)) return nullptr;
    const auto &copy=it->second;
    const auto tmp=copy.ops[1].reg.value;
    if (producer.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || producer.ops[0].reg.value!=tmp) return nullptr;
    const auto modified=bit(tmp),read=inputs(producer.ops[1]);
    const bool load=producer.ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
                    producer.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
    for (unsigned i=1;i<call.count;++i) {
        if (++it==code.ops.end() || it->second.ins.operand_count_visible!=2) return nullptr;
        const auto &op=it->second;
        const auto &src=op.ops[1],&dst=op.ops[0];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || (inputs(dst)&(modified|read)) ||
            (inputs(src)&modified) || (load && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
            src.type==ZYDIS_OPERAND_TYPE_MEMORY)) return nullptr;
    }
    if (++it==code.ops.end() || &it->second!=call.op || (!selected && code.known_calls.contains(it->first)))
        return nullptr;
    return &copy;
}

static std::string scalar_argument(std::uint64_t value,unsigned bits) {
    const auto text=Image::float_text(value,bits);
    return text.empty() ? std::string{} : "f"+std::to_string(bits)+"("+text+")";
}

// The short store walk has already checked the path from the load or
// LEA to the outgoing store. The expression also holds at the call if
// the remaining path cannot change its base or any bytes read. A store
// through RSP may alias arbitrary pointers, even when the base survives.
static bool current_stack_input(const Image &image,const FunctionCode &code,
        decltype(FunctionCode::ops)::const_iterator store,U32 call,const FunctionOp &def) {
    const auto &src=def.ops[1];
    const bool address=def.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
    if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.index!=ZYDIS_REGISTER_NONE ||
        !bit(src.mem.base) || (!address && src.mem.base!=ZYDIS_REGISTER_RSP)) return false;
    const auto base=full(src.mem.base);
    for (unsigned left=32;left;--left) {
        const auto next=std::uint64_t(store->first)+store->second.ins.length;
        if (++store==code.ops.end() || store->first!=next) return false;
        const auto &[ip,op]=*store;
        if (op.incoming || op.remote_label || op.non_branch_entry) return false;
        if (ip==call) return true;
        if (ip>call || fixed_width::literal_barrier(op.ins,image.pe.subsystem)) return false;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto args=data_operands(image,ip,op,all);
        if (!args.data()) return false;
        for (const auto &v:args) {
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full(v.reg.value)==base) return false;
            if (address || v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            if ((op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(op.ins,op.ops)) ||
                !frame_slot(v,op.ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP ||
                (v.mem.disp.value<src.mem.disp.value+src.size/8 &&
                 src.mem.disp.value<v.mem.disp.value+v.size/8)) return false;
        }
    }
    return false;
}

// In a complete argument list the position already fixes the stack
// offset. Keep the explicit store when its width does not match.
static std::string positional_source(const Image &image,const FunctionCode &code,
        const FunctionCode::KnownCall &site,unsigned slot,decltype(FunctionCode::ops)::const_iterator store,
        FocusedCall *focus,RenderStatement statement,const std::string &source,U32 local) {
    const auto &op=store->second;
    const auto bits=op.ops[0].size;
    if (site.incomplete || slot>=site.stack.size() || bits!=site.stack[slot] ||
        (site.stack_floating&(1u<<slot)) || op.names || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
    if (source.starts_with("entry.") || source.starts_with("image+0x")) return source;
    if (local) {
        const auto at=code.ops.find(local);
        if (at==code.ops.end() || !image.loader_unchanged(local,at->second.ins.length)) return {};
        auto rhs=at->second.ins.mnemonic==ZYDIS_MNEMONIC_LEA ? source :
                 "u"+std::to_string(bits)+"("+source+")";
        if (!current_stack_input(image,code,store,focus->site,at->second))
            rhs+="@+0x"+hex_rva(local);
        return rhs;
    }
    if (!statement || (!source.empty() && source!=ZydisRegisterGetString(op.ops[1].reg.value))) return {};
    auto *value=stored_source(image,code,store,focus);
    if (!value) return {};
    if (!value->writer) {
        bool saved=false;
        CallDefinitions paths(image,code,code.ops.begin()->first);
        const auto pc=paths.stack_writer(store,saved);
        value->writer=pc ? pc : UINT32_MAX;
        value->writer_saved=pc && saved;
    }
    if (value->writer==UINT32_MAX) return {};
    const auto at=code.ops.find(value->writer);
    if (at==code.ops.end()) return {};
    const auto &def=at->second;
    if (def.ops[0].size!=bits || !submitted_expression(def)) return {};
    const auto &src=def.ops[1];
    if (def.ins.mnemonic==ZYDIS_MNEMONIC_LEA && src.mem.base==ZYDIS_REGISTER_RIP) {
        if (!image.loader_unchanged(at->first,def.ins.length)) return {};
        const auto addr=xref::static_address(image,at->first,def.ins,src);
        if (!addr) return {};
        focus->saved|=value->writer_saved;
        return "image+0x"+hex_rva(*addr);
    }
    const auto entry=code.ops.begin()->first;
    if (def.ins.mnemonic==ZYDIS_MNEMONIC_MOV && at->first-entry<64*15 &&
        frame_slot(src,def.ins.address_width)) {
        const auto n=loaded_entry_slot(image,code,entry,at,bits,false);
        if (n>=5) {
            focus->saved|=value->writer_saved;
            return "entry.slot"+std::to_string(n)+".u"+std::to_string(bits);
        }
    }
    // This is a historical load or address. Its PC refers to the
    // original definition, never to the later stack write or the CALL.
    auto rhs=statement(image,at->first,def,true,false);
    const auto eq=rhs.find('=');
    if (eq==rhs.npos || std::string_view(rhs).substr(0,eq)!=ZydisRegisterGetString(def.ops[0].reg.value)) return {};
    rhs.erase(0,eq+1);
    if (def.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || bits!=64)
        rhs="u"+std::to_string(bits)+"("+rhs+")";
    focus->saved|=value->writer_saved;
    return rhs+"@+0x"+hex_rva(at->first);
}

static std::string stack_argument(const Image &image,const FunctionCode::KnownCall &site,unsigned slot,
                                  const FunctionCode *focus=nullptr,FocusedCall *detail=nullptr,
                                  RenderStatement statement=nullptr) {
    using Value=FunctionCode::KnownCall::PreparedValue;
    auto bits=site.stack[slot];
    const auto location=[&] {
        return "mem"+std::to_string(bits)+"[rsp+"+std::to_string(32+8*slot)+"]";
    };
    if (site.prepared_values) {
        const auto [kind,written,writer,raw]=(*site.prepared_values)[slot];
        if (focus && written) bits=written;
        if (focus && writer) {
            const auto at=focus->ops.find(writer);
            if (at!=focus->ops.end()) {
                U32 local=0;
                const auto source=stack_store_source(image,*focus,at,kind==Value::Register,detail,&local);
                if (detail) {
                    auto input=positional_source(image,*focus,site,slot,at,detail,statement,source,local);
                    if (!input.empty()) return input;
                }
                if (!source.empty()) return location()+"="+source+"@+0x"+hex_rva(writer);
            }
        }
        // A partial list identifies each physical location explicitly.
        // Never replace it with an unlabelled positional expression.
        if (site.incomplete && kind!=Value::Number && kind!=Value::Address) return location();
        switch (kind) {
        case Value::Number: {
            const auto mask=bits<64 ? (std::uint64_t{1}<<bits)-1 : UINT64_MAX;
            const auto value=raw&mask;
            // A fixed ABI supplies the width and position. Only a matching
            // physical write can omit the destination and its width. Wider
            // stores and ambiguous joins retain the original evidence.
            if (site.fixed_import && written==site.stack[slot] && !site.incomplete)
                return call_number(value);
            if (!focus && (site.stack_floating&(1u<<slot)) && (bits==32 || bits==64)) {
                if (auto text=scalar_argument(value,bits);!text.empty()) return text;
            }
            const auto literal=value<1000 ? std::to_string(value) :
                mask-value<999 ? "-"+std::to_string(mask-value+1) : "0x"+hex_rva(value);
            if (site.incomplete || (focus && written)) return location()+"="+literal;
            return "u"+std::to_string(bits)+"("+literal+")";
        }
        case Value::Register: return ZydisRegisterGetString(physical_register(static_cast<Reg>(raw),bits));
        case Value::Vector: return xmm_part({static_cast<unsigned>(raw),bits==32 ? 1u : 3u});
        case Value::Scalar: return scalar_argument(raw,bits);
        case Value::Address: return (site.incomplete ? location()+"=" : "")+"rsp+"+std::to_string(raw);
        default: break;
        }
    }
    return location();
}

// A group can require physical ordering for a single load or store.
// Keep that ordering without repeating every independent assignment
// before the call. A nonzero entry is the one-based argument position.
using SetupPositions=std::array<std::uint8_t,7>;
static SetupPositions setup_positions(const FunctionCode::KnownCall &site,
                                      decltype(FunctionCode::ops)::const_iterator call,unsigned count,
                                      std::span<const std::string> projected,unsigned resolved,bool focus) {
    SetupPositions result{};
    if (count>result.size()) return result;
    const auto args=site.sysv ? std::span<const Reg>(sysv) : std::span<const Reg>(win);
    unsigned reads=0,writes=0;
    // Memory operations must retain their execution order. An access
    // kept before the call keeps all earlier accesses there too.
    unsigned first_memory=static_cast<unsigned>(result.size()),loads=0;
    while (count) {
        --count;
        const auto &op=(--call)->second;
        const auto &ins=op.ins;
        if (ins.operand_count_visible!=2 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            !visible_data(ins) || op.names || op.remote_label || op.non_branch_entry) break;
        const bool clear=zero(op);
        const auto m=ins.mnemonic;
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA && !clear) break;
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto source=clear ? 0u : inputs(src);
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // SysV's first two stack words are not Win64 argument
            // five and six. Keep all writes in physical order.
            if (site.sysv) return {};
            unsigned pos=0;
            if (m==ZYDIS_MNEMONIC_MOV && frame_slot(dst,ins.address_width) &&
                dst.mem.base==ZYDIS_REGISTER_RSP && dst.mem.disp.value>=32 && dst.mem.disp.value<=48 &&
                !(dst.mem.disp.value%8) && !(source&writes)) {
                const auto i=static_cast<unsigned>((dst.mem.disp.value-32)/8);
                // The selected call exposes the physical stack slot. On a
                // whole page keep its store and the typed operand separate.
                if (focus && 4+i<first_memory && dst.size==site.stack[i] && !(site.stack_floating&(1u<<i)) &&
                    (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE || (src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                     source && src.size==dst.size))) pos=4+i;
            }
            if (pos) result[count]=static_cast<std::uint8_t>(pos+1);
            first_memory=pos;
            reads|=source|inputs(dst);
            continue;
        }
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER) break;
        const auto reg=full(dst.reg.value);
        const auto dest=bit(reg);
        if (!dest || reg==ZYDIS_REGISTER_RSP) break;
        const auto slot=static_cast<unsigned>(std::ranges::find(args,reg)-args.begin());
        const bool load=src.type==ZYDIS_OPERAND_TYPE_MEMORY && m!=ZYDIS_MNEMONIC_LEA;
        // Keep pre-resolved frame expressions and literals at the use.
        // An observable assignment to the register must remain separate.
        const bool place=slot<args.size() && slot<site.count &&
            !(resolved&(1u<<slot)) &&
            (site.inputs&~site.vectors&(1u<<slot)) && dst.size>=32 &&
            dst.size==physical_width(site,slot) && (!clear || !op.live_flags_after) &&
            !(dest&(reads|writes)) && !(source&writes) && (!load || slot<first_memory) &&
            (slot>=projected.size() || projected[slot].empty());
        if (place) result[count]=static_cast<std::uint8_t>(slot+1);
        if (load) {
            // Do not split a pair of reads in reverse argument order
            // between a prefix statement and an argument expression.
            if (slot>=first_memory && loads)
                for (auto mask=loads;mask;mask&=mask-1) result[std::countr_zero(mask)]=0;
            if (place) loads|=1u<<count;
            first_memory=place ? slot : 0;
        }
        reads|=source;
        writes|=dest;
    }
    return result;
}

std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement,RenderUpdate update,bool expression,
                             std::span<const std::string> inputs,bool show_inferred_inputs,FocusedCall *focus,
                             std::string *before_call) {
    const bool show_frame_addresses=focus!=nullptr;
    const auto leading=row.kind==BodyRowKind::CallSetup ? (row.entry_inputs>>update_shift)&3u : 0u;
    const auto prefix=row.kind==BodyRowKind::CallSetup ? row.entry_inputs>>prefix_shift : 0u;
    if (prefix && expression) return {};
    const bool chain=row.kind==BodyRowKind::CallSetup && row.compact_count==2;
    const auto extra=leading ? leading-1 : unsigned(chain);
    auto begin=std::next(code.ops.find(row.rva),extra);
    const auto setup_count=row.kind==BodyRowKind::CallSetup ? row.count-extra : 0u;
    const auto call=std::next(begin,setup_count);
    const auto ip=call->first;
    auto known=code.known_calls.find(ip);
    auto incoming=[&](unsigned i,unsigned bits=64) -> unsigned {
        if (!focus || !focus->origins || focus->origins->ip!=ip || i>=focus->origins->inputs.size()) return {};
        const auto copy=focus->origins->inputs[i];
        const auto n=copy&Copies::slot;
        // One path through a 32-bit move is enough to lose the upper
        // half. A join still proves the low bytes of the same entry.
        if (!n || (bits>32 && (copy&Copies::narrow))) return {};
        if (copy&Copies::saved) focus->saved=true;
        return n;
    };
    if (known!=code.known_calls.end() &&
        (known->second.observed ? !compact || !show_inferred_inputs : !known->second.count))
        known=code.known_calls.end();
    const auto *observed=known!=code.known_calls.end() && known->second.observed ? &known->second : nullptr;
    if (!observed && !setup_count && row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP)
        return statement(image,ip,*row.op,compact,row.repeated_call);
    const bool selected=observed && focus && focus->site==ip;
    const unsigned frame=selected ? focus->addresses : 0;
    const unsigned constants=selected ? focus->present : 0;
    const auto frame_text=[&](unsigned index) {
        if (focus->saved_frames&(1u<<index)) focus->saved=true;
        return "rsp+"+std::to_string(focus->frame[index]);
    };
    const bool physical=observed && (observed->incomplete || observed->sequence_setup);
    if (physical && expression && !observed->incomplete && !before_call) return {};
    const bool focused_setup=focus && compact && !image.sysv_abi() && !image.project && !code.automatic_types;
    const bool simple_setup=!prefix && !leading;
    unsigned visible_inputs=observed ? observed->inputs : 0;
    unsigned shown_stack=0;
    unsigned evidenced_inputs=0;
    if (observed && observed->incomplete) {
        // A partial register list adds detail only when it conveys a
        // value, a distinct width, or a proved caller-side definition.
        evidenced_inputs=(observed->literals ? observed->literals->mask : 0u)|observed->prepared;
        evidenced_inputs|=frame|constants|(selected ? (focus->copied|focus->image_addresses) : 0);
        if (observed->stack[0] || observed->sysv) evidenced_inputs|=observed->inputs;
        // A jump into this setup can skip the earlier call entirely.
        // Keep a missing byte/word input on the shared setup, even when
        // the same callee already appeared in linear display order.
        if (!row.repeated_call || (setup_count && begin->second.incoming && !image.sysv_abi()))
            evidenced_inputs|=observed->bytes|observed->words;
        if (!expression) evidenced_inputs|=observed->entry_reads;
    }
    // Keep an ABI-only snapshot in execution order. Preserve literal
    // previews beside the physical address setter, outside the operand
    // list: their contents can themselves include arbitrary punctuation.
    const bool sysv_import=observed && observed->sysv && !observed->sysv->import.empty() &&
                           !observed->sysv->declaration_only && !row.preview_input && !row.late_preview;
    const auto positions=physical && !observed->incomplete && (!image.sysv_abi() || sysv_import) &&
        !chain && !leading && setup_count ?
        setup_positions(*observed,call,setup_count,inputs,
                        frame|constants|(observed->literals ? observed->literals->mask : 0u),
                        focus!=nullptr) : SetupPositions{};
    std::array<std::string,7> values;
    std::string joined,sequence;
    unsigned sequenced=0;
    for (unsigned i=0;i<setup_count;++i,++begin) {
        const auto &[at,op]=*begin;
        const auto &dst=op.ops[0];
        const bool stack=dst.type==ZYDIS_OPERAND_TYPE_MEMORY;
        // The focused argument already spells this exact stack write.
        // Move it across independent register moves and disjoint literal
        // argument stores only. A load can observe the original order.
        if (stack && physical && focus && !observed->incomplete && !chain && !leading &&
            (!prefix || focused_setup) &&
            observed->prepared_values && !op.names && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
            op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && frame_slot(dst,op.ins.address_width) &&
            dst.mem.base==ZYDIS_REGISTER_RSP && dst.mem.disp.value>=32 && dst.mem.disp.value%8==0) {
            const auto slot=static_cast<unsigned>((dst.mem.disp.value-32)/8);
            if (slot<observed->stack.size() && observed->stack[slot] && (!selected || focus->scalar(4+slot).empty()) &&
                (*observed->prepared_values)[slot]==PreparedArguments::number(op.ops[1].imm.value.u,
                    dst.size,static_cast<std::uint8_t>(dst.size))) {
                auto next=begin;
                bool independent=true;
                for (unsigned j=i+1;j<setup_count && independent;++j) {
                    const auto &move=(++next)->second;
                    const auto &other=move.ops[0];
                    if (other.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                        independent=move.ins.mnemonic==ZYDIS_MNEMONIC_MOV && visible_data(move.ins) &&
                            !move.names && move.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                            frame_slot(other,move.ins.address_width) && other.mem.base==ZYDIS_REGISTER_RSP &&
                            other.mem.disp.value>=32 && other.mem.disp.value%8==0 &&
                            other.mem.disp.value!=dst.mem.disp.value && other.size<=64;
                        continue;
                    }
                    independent=visible_data(move.ins) && move.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        full(move.ops[0].reg.value)!=ZYDIS_REGISTER_RSP &&
                        (move.ins.mnemonic==ZYDIS_MNEMONIC_LEA || (move.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                         move.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) || zero(move));
                }
                if (independent) continue;
            }
        }
        // Only drop a pure definition whose value the same call will
        // print. Keep memory accesses, live flags and registers used by
        // any intervening operand, including an address or another write.
        if (physical && !observed->incomplete && !chain && (simple_setup || (focused_setup && (!leading || i))) &&
            dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>=32 && !op.names &&
            (frame || observed->literals)) {
            const auto reg=full(dst.reg.value);
            const auto args=slots(image);
            const auto slot=static_cast<unsigned>(std::ranges::find(args,reg)-args.begin());
            const auto mask=1u<<slot;
            const bool address=focus && (frame&mask) && slot<focus->assigned.size() && at==focus->assigned[slot] &&
                dst.size==64 && (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA || register_copy(op));
            const bool literal=observed->literals && (observed->literals->mask&mask) &&
                !((observed->literals->stack_addresses|frame|observed->vectors)&mask) &&
                ((op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                 (zero(op) && !op.live_flags_after)) &&
                snapshot_covers(dst.size,physical_width(*observed,slot));
            if ((address || literal) && (visible_inputs&mask) && (slot>=inputs.size() || inputs[slot].empty())) {
                bool used=false,store=false;
                auto next=begin;
                for (unsigned n=i+1;n<setup_count && !used;++n) {
                    const auto &later=(++next)->second;
                    if (!visible_data(later.ins)) used=true;
                    else for (unsigned j=0;j<later.ins.operand_count_visible;++j) {
                        const auto &operand=later.ops[j];
                        used|=(dfa::native::inputs(operand)&bit(reg))!=0;
                        store|=operand.type==ZYDIS_OPERAND_TYPE_MEMORY && (operand.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
                    }
                }
                if (!used && simple_setup && dead_from(image,code,ip+row.op->ins.length,reg)) continue;
                // An observable setter can still supply the argument in
                // place. Keep its destination (including dword zero
                // extension) and require the very same submitted bits.
                if (!used && focused_setup && !(constants&mask)) {
                    if (literal && direct_gpr_literal(op.ins,op.ops)==observed->literals->values[slot]) {
                        values[slot]=statement(image,at,op,true,false);
                        continue;
                    }
                    // Retain the order of a frame address and subsequent
                    // stores. A different base is separate source evidence.
                    const auto &src=op.ops[1];
                    if (address && !store && op.ins.mnemonic==ZYDIS_MNEMONIC_LEA &&
                        op.ins.address_width==64 && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        src.mem.base==ZYDIS_REGISTER_RSP && src.mem.index==ZYDIS_REGISTER_NONE &&
                        src.mem.disp.value==focus->frame[slot]) {
                        values[slot]=std::string(ZydisRegisterGetString(dst.reg.value))+"="+frame_text(slot);
                        continue;
                    }
                }
            }
        }
        const unsigned position=i<positions.size() ? positions[i] : 0;
        // For a fixed SysV import the argument position and width are
        // already known. Only a dead, independent final write may lose
        // its destination. A declaration without caller evidence stays
        // a physical snapshot, as does a later use on even one path.
        const bool position_only=sysv_import && compact && position && !stack &&
            row.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
            (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV ||
             (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && dst.size==64) || zero(op)) &&
            dead_from(image,code,ip+row.op->ins.length,dst.reg.value);
        const bool omit=position_only || (!stack && known!=code.known_calls.end() && (!physical || position) &&
            (known->second.omit&bit(dst.reg.value)));
        const bool brief=compact && !omit && (!stack || prefix);
        auto origin=(row.entry_inputs>>(3*(i+extra)))&Copies::slot;
        // Apply the final register state only to an unmodified copy
        // at the call. Keep explicit expressions and sequenced updates.
        if (!origin && focus && focus->origins && !chain && (!prefix || position) && !leading &&
            !op.names && (dst.size==64 || !image.sysv_abi()) && !op.object_inputs[1] && register_copy(op)) {
            const auto regs=slots(image);
            const auto slot=static_cast<unsigned>(std::ranges::find(regs,full(dst.reg.value))-regs.begin());
            if (slot<regs.size() && (physical || slot>=inputs.size() || inputs[slot].empty()))
                origin=incoming(slot,dst.size);
        }
        std::string input;
        if (!i && chain) {
            input=ZydisRegisterGetString(op.ops[0].reg.value);
            input+="=";
            input+=statement(image,row.rva,std::prev(begin)->second,true,false);
        } else if (origin) {
            // Keep the proven input, then perform the same argument
            // reordering and destination liveness check as other copies.
            input=std::string(ZydisRegisterGetString(op.ops[0].reg.value))+(brief ? "=" : " = ");
            if (op.ops[0].size==64 && op.object_inputs[1]==origin) {
                input+="arg"+std::to_string(origin);
            } else {
                auto source=slots(image)[origin-1];
                if (op.ops[0].size==32) source=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,ZydisRegisterGetId(source));
                input+=std::string("entry.")+ZydisRegisterGetString(source);
            }
        } else if (!i && leading && (extra || omit)) {
            const BodyRow term{.rva=row.rva,.kind=BodyRowKind::Update,
                               .count=static_cast<std::uint8_t>(leading),.op=&op,.text={}};
            input=update(image,code,term,brief);
            // Removing the write cannot remove its low-half truncation.
            if (omit) input="u"+std::to_string(op.ops[0].size)+"("+input+")";
            else input=std::string(ZydisRegisterGetString(op.ops[0].reg.value))+(brief ? "=" : " = ")+input;
        } else {
            input=statement(image,at,op,brief,false);
            if (!brief) input.pop_back();
        }
        if (stack && compact) {
            // The ordered snapshot already uses the compact assignment.
            // Keep its store in place and prove the RHS at that store.
            const auto eq=brief ? input.find('=') : input.find(" = ");
            if (eq!=input.npos) {
                if (!brief) input.replace(eq,3,"=");
                if ((!expression || focus) && !image.project && !code.automatic_types && !image.sysv_abi() &&
                    op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    (input.starts_with("mem") || input.starts_with("[rsp+")) &&
                    std::string_view(input).substr(eq+1)==ZydisRegisterGetString(op.ops[1].reg.value)) {
                    std::string source;
                    if (const auto value=stored_register(image,code,begin)) source=call_number(*value);
                    // A store grouped with the call bypasses stack_argument.
                    // Do not repeat its source if a separate position will
                    // already give the value in the same row.
                    else if (focus && (!physical || position || !observed->stack[0]) &&
                             frame_slot(dst,op.ins.address_width) && dst.mem.base==ZYDIS_REGISTER_RSP &&
                             dst.mem.disp.value>=32 && !(dst.mem.disp.value%8) && bit(op.ops[1].reg.value)) {
                        // A grouped row can start before this store. Keep
                        // its own PC so the register can be queried there.
                        U32 local=0;
                        source=stack_store_source(image,code,begin,at==row.rva,focus,&local);
                        const auto slot=(dst.mem.disp.value-32)/8;
                        if (selected && slot<static_cast<int>(values.size()-4) &&
                            (physical ? position==5+slot : !slot)) {
                            auto item=positional_source(image,code,*observed,static_cast<unsigned>(slot),
                                                        begin,focus,statement,source,local);
                            if (!item.empty()) {
                                values[4+slot]=std::move(item);
                                continue;
                            }
                        }
                        if (!source.empty()) source+="@+0x"+hex_rva(at);
                    }
                    if (!source.empty()) {
                        input.replace(eq+1,std::string::npos,source);
                        if (input.front()=='[') input.insert(0,"mem"+std::to_string(dst.size));
                    }
                }
            }
            if (observed && observed->incomplete && observed->stack[0] &&
                frame_slot(dst,op.ins.address_width) && dst.mem.base==ZYDIS_REGISTER_RSP &&
                dst.mem.disp.value>=32 && dst.mem.disp.value%8==0) {
                const auto slot=(dst.mem.disp.value-32)/8;
                if (slot<static_cast<int>(observed->stack.size()) && dst.size==observed->stack[slot] &&
                    input==stack_argument(image,*observed,static_cast<unsigned>(slot)))
                    shown_stack|=1u<<slot;
            }
        }
        // Do not split projected results or tip an otherwise unnamed
        // compact view back to assembly just to add a debug preview.
        if (!expression && row.preview_input==i+1 &&
            (!compact || !code.automatic_types || !code.operand_names.empty())) {
            const auto &[load,source]=chain && !i ? *std::prev(begin) : *begin;
            if (const auto addr=xref::static_address(image,load,source.ins,source.ops[1]))
                input+=" /* "+image.literal(*addr)+" */";
        }
        // Keep a physical copy in its original place. Only the final
        // full write of this register can use the selected call's fact.
        if (focus && focus->site==ip && focus->addresses && !chain && !prefix && !leading &&
            !stack && !omit && !origin && dst.size==64 && register_copy(op)) {
            for (unsigned slot=0;slot<focus->assigned.size();++slot)
                if (at==focus->assigned[slot] && dst.reg.value==slots(image)[slot])
                    input=std::string(ZydisRegisterGetString(dst.reg.value))+"="+frame_text(slot);
        }
        auto index=i;
        if (stack && observed && !physical && observed->stack[0]) {
            index=4;
            // A literal fifth slot may be folded into the setup row
            // instead of reaching stack_argument below. Require the
            // same complete store and the same independently proved bits.
            if (!focus && (observed->stack_floating&1) && !op.names &&
                op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                frame_slot(dst,op.ins.address_width) && dst.mem.base==ZYDIS_REGISTER_RSP &&
                dst.mem.disp.value==32 && dst.size==observed->stack[0] && observed->prepared_values) {
                const auto &value=(*observed->prepared_values)[0];
                if (value.kind==PreparedArguments::Value::Number && value.write_bits==dst.size)
                    if (auto text=scalar_argument(value.value,dst.size);!text.empty()) input=std::move(text);
            }
        }
        if (known!=code.known_calls.end() && !stack) {
            const auto reg=full(dst.reg.value);
            const auto args=slots(image);
            const auto slot=static_cast<unsigned>(std::find(args.begin(),args.end(),reg)-args.begin());
            if (physical) sequenced|=1u<<slot;
            if (!physical) index=slot;
            const auto width=observed ? physical_width(*observed,slot) : 0u;
            if (observed && observed->incomplete && slot<observed->count) {
                if (snapshot_covers(dst.size,width)) visible_inputs&=~(1u<<slot);
                else evidenced_inputs|=1u<<slot;
            }
            if (omit && (i || !leading)) {
                // Statement supplies an exact-width RHS even in compact
                // mode. Drop only the leading destination of this copy.
                if (const auto eq=input.find(" = ");eq!=input.npos) input.erase(0,eq+3);
            }
            if (omit) {
                const auto bits=op.ops[0].size;
                const bool narrow_address=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && bits==32;
                const bool update=!i && leading;
                // Folding a pure final copy must not hide evidence
                // that would be visible with the copy on its own row.
                if (focus && !physical && !chain && !update && !prefix &&
                    bits==64 && width==64 && !op.names) {
                    if ((frame&(1u<<slot)) && (register_copy(op) || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA))
                        input=frame_text(slot);
                    else if (register_copy(op) && !origin && !op.object_inputs[1]) {
                        if (const auto n=incoming(slot))
                            input=std::string("entry.")+ZydisRegisterGetString(args[n-1]);
                    }
                }
                if ((narrow_address && !update) || (width && width!=bits && (!update || width<bits))) {
                    const auto cast=width ? std::min<unsigned>(width,bits) : bits;
                    input="u"+std::to_string(cast)+"("+input+")";
                } else if (focus && observed && (observed->negative_literals&(1u<<slot)) && input.starts_with("-")) {
                    input="u"+std::to_string(bits)+"("+input+")";
                }
            }
            if (!i && selected && focus->argument_source && !physical && !origin && dst.size==width &&
                !(frame&(1u<<slot)) && !(observed->literals && (observed->literals->mask&(1u<<slot)))) {
                const auto &prior=*focus->argument_source;
                input=statement(image,prior.rva,*prior.op,true,false);
                // An ABI register on the left would otherwise look
                // like a label for a different position in the call.
                if (!omit || std::ranges::find(args,full(op.ops[1].reg.value))!=args.end())
                    input=std::string(ZydisRegisterGetString(dst.reg.value))+"="+input;
                focus->saved|=prior.saved_input;
            }
            if (observed && !physical) if (auto literal=call_literal(*observed,slot,show_frame_addresses);!literal.empty()) {
                input=omit ? std::move(literal) : std::string(ZydisRegisterGetString(op.ops[0].reg.value))+"="+literal;
            }
        }
        if (!physical) values[index]=std::move(input);
        else if (observed->incomplete) {
            if (i) sequence+=",";
            sequence+=input;
        } else if (position) {
            const unsigned slot=position-1;
            if (stack) {
                using Value=FunctionCode::KnownCall::PreparedValue;
                const auto *value=observed->prepared_values ? &(*observed->prepared_values)[slot-4] : nullptr;
                if (value && value->kind==Value::Number && value->write_bits==dst.size)
                    input=stack_argument(image,*observed,slot-4,&code);
                else if (value && value->kind==Value::Address && dst.size==64)
                    input="mem64[rsp+"+std::to_string(8*slot)+"]=rsp+"+std::to_string(value->value);
                else if (input.starts_with("[")) input.insert(0,"mem"+std::to_string(dst.size));
            }
            values[slot]=std::move(input);
        } else if (!input.empty()) sequence+=input+"; ";
    }
    if (observed && observed->incomplete) visible_inputs&=evidenced_inputs;
    const unsigned count=known==code.known_calls.end() ? setup_count : known->second.count;
    for (unsigned i=0;i<count;++i) {
        if (observed && !(visible_inputs&(1u<<i))) continue;
        if (!compact && i<prefix) {
            // In pseudo-C use the comma operator to preserve the order of
            // every memory observation, even two reads at the same address.
            sequence+=values[i]+", ";
            continue;
        }
        if (observed && observed->sysv && observed->sysv->vectors[0])
            observed->sysv->append_inputs(joined,i+1);
        if (!joined.empty()) joined+=compact ? "," : ", ";
        if (observed && (observed->vectors&(1u<<i))) {
            const auto bits=physical_width(*observed,i);
            if (!observed->incomplete && observed->prepared_values && i<4) {
                const auto &v=(*observed->prepared_values)[FunctionCode::KnownCall::xmm_base+i];
                if (v.kind==FunctionCode::KnownCall::PreparedValue::Scalar) {
                    joined+=scalar_argument(v.value,bits);
                    continue;
                }
            }
            const auto scalar=selected && i<4 ? focus->scalar(i) : std::string_view{};
            if (!scalar.empty()) joined+=scalar;
            else joined+=xmm_part({i,bits==32 ? 1u : 3u});
            continue;
        }
        if (i<inputs.size() && !inputs[i].empty()) {
            if (frame&(1u<<i)) joined+=frame_text(i);
            else if (show_frame_addresses && observed && observed->literals &&
                (observed->literals->stack_addresses&(1u<<i)) && !inputs[i].starts_with("rsp+"))
                joined+=call_literal(*observed,i,true);
            else if (focus && (focus->projected_copies&(1u<<i))) {
                if (const auto n=incoming(i)) {
                    joined+="entry.";
                    joined+=ZydisRegisterGetString(slots(image)[n-1]);
                } else joined+=inputs[i];
            }
            else joined+=inputs[i];
            continue;
        }
        if (known!=code.known_calls.end() && values[i].empty()) {
            const auto &site=known->second;
            const auto bits=physical_width(site,i);
            if (selected && site.sysv && !site.sysv->constants.empty() && !(sequenced&(1u<<i))) {
                const auto &facts=site.sysv->constants;
                const auto at=std::ranges::find(facts,i,&SysVCall::Constant::slot);
                if (at!=facts.end()) {
                    const auto mask=bits==64 ? UINT64_MAX : (std::uint64_t(1)<<bits)-1;
                    joined+=ZydisRegisterGetString(physical_register(slots(image)[i],bits));
                    joined+="="+call_number(at->value&mask);
                    focus->constant_sources.insert(focus->constant_sources.end(),at->sources.begin(),
                                                   at->sources.begin()+at->size);
                    continue;
                }
            }
            if (frame&(1u<<i)) {
                if (site.incomplete) joined+=std::string(ZydisRegisterGetString(slots(image)[i]))+"=";
                joined+=frame_text(i);
                continue;
            }
            if (constants&(1u<<i)) {
                const unsigned width=focus->dwords&(1u<<i) ? 32 : 64;
                joined+=ZydisRegisterGetString(physical_register(slots(image)[i],width));
                joined+="="+call_number(focus->constants[i]);
                continue;
            }
            const auto literal=call_literal(site,i,show_frame_addresses);
            if (!literal.empty() && !site.incomplete) {
                if (!setup_count && !image.sysv_abi() && code.partial=="unresolved indirect jump") {
                    joined+=ZydisRegisterGetString(physical_register(slots(image)[i],bits));
                    joined+="=";
                }
                joined+=literal;
                continue;
            }
            const auto *caller=code.automatic_types ? code.automatic_types.get() : image.project.get();
            if (caller && site.forwarded[i] && !site.incomplete) {
                const auto arg=caller->parameter(site.caller,site.forwarded[i]-1);
                if (arg.bits==bits) {
                    if (arg.reference) joined+="&";
                    joined+=arg.name;
                    continue;
                }
            }
            const auto *reg=ZydisRegisterGetString(physical_register(slots(image)[i],bits));
            if (focus && (bits==64 || !image.sysv_abi()) && literal.empty() && !site.incomplete && !(sequenced&(1u<<i))) {
                if (const auto n=incoming(i,bits)) {
                    joined+="entry.";
                    joined+=ZydisRegisterGetString(physical_register(slots(image)[n-1],bits));
                    continue;
                }
            }
            if (selected && (focus->image_addresses&(1u<<i)) && bits==64 &&
                !(sequenced&(1u<<i)) && literal.empty()) {
                if (site.incomplete) joined+=std::string(reg)+"=";
                joined+="image+0x"+hex_rva(focus->image_rva[i]);
                continue;
            }
            if (selected && (focus->computed&(1u<<i)) && !(sequenced&(1u<<i)) &&
                !site.incomplete && literal.empty()) {
                const auto pc=focus->assigned[i];
                const auto writer=code.ops.find(pc);
                if (writer!=code.ops.end() && snapshot_covers(writer->second.ops[0].size,bits)) {
                    // Quote the original assignment. If an address
                    // register or memory changed, pin the read to its
                    // instruction instead of sampling at the CALL.
                    joined+=statement(image,pc,writer->second,true,false);
                    if (focus->historical&(1u<<i)) joined+="@+0x"+hex_rva(pc);
                    continue;
                }
            }
            if (selected && (focus->copied&(1u<<i)) && !(sequenced&(1u<<i)) && literal.empty()) {
                const auto source=focus->sources[i];
                const auto root=full(source);
                // An open layout can only name the observed register.
                // Keep the consumed width even if MOV defined more bits.
                if (site.incomplete) {
                    joined+=reg;
                    joined+="=";
                }
                if (bits==64 && root!=source) {
                    joined+="u32(";
                    joined+=ZydisRegisterGetString(source);
                    joined+=")";
                } else joined+=ZydisRegisterGetString(physical_register(root,bits));
                continue;
            }
            joined+=reg;
            if (!literal.empty()) joined+="="+literal;
            else if (!expression && (site.entry_reads&(1u<<i))) joined+=std::string("=entry.")+reg;
        } else joined+=values[i];
    }
    if (observed && observed->sysv) observed->sysv->append_inputs(joined);
    if (observed && observed->stack[0]) {
        for (unsigned i=0;i<observed->stack.size() && observed->stack[i];++i) {
            if (shown_stack&(1u<<i)) continue;
            if (!joined.empty()) joined+=",";
            if (i<values.size()-4 && !values[4+i].empty()) joined+=values[4+i];
            else if (const auto scalar=selected ? focus->scalar(4+i) : std::string_view{}; !scalar.empty()) joined+=scalar;
            else joined+=stack_argument(image,*observed,i,focus ? &code : nullptr,selected ? focus : nullptr,statement);
        }
    }
    std::string text;
    if (observed && observed->incomplete) {
        if (expression && row.op->direct) {
            text="call("+image.compact_callee(*row.op->direct,row.repeated_call);
            if (!sequence.empty()) text+=","+sequence;
            text+=")";
            if (!joined.empty()) text+=" /* in "+joined+" */";
        } else {
            text=statement(image,ip,*row.op,compact,row.repeated_call);
            if (!sequence.empty()) text+=" ["+sequence+"]";
            if (!joined.empty()) text+=" [in "+joined+"]";
        }
        if (observed->result_buffer_candidates==1) text+=" /* sret? rcx */";
        if (observed->result_buffer_candidates==2) text+=" /* sret? rdx */";
        if (observed->sysv && observed->sysv->variadic_al)
            text+=" /* SysV saves, al="+std::to_string(*observed->sysv->variadic_al)+" */";
    } else if (known!=code.known_calls.end()) {
        const auto &site=known->second;
        std::string location;
        if (site.sysv && !site.sysv->import.empty() && row.op->direct) {
            text="sub_"+hex_rva(*row.op->direct);
            location=(compact ? " /* " : " /* -> ")+site.sysv->import+(site.sysv->declaration_only ? " ABI */" : " */");
        } else if (site.observed && row.op->direct) {
            const auto target=*row.op->direct;
            text=image.compact_callee(target,row.repeated_call);
            if (text.starts_with("+0x")) {
                const auto arrow=text.find(" -> ");
                if (arrow==text.npos) text.replace(0,3,"sub_");
                else {
                    location=" /* "+text.substr(0,arrow)+" */";
                    text.erase(0,arrow+4);
                    // Repeated destructor calls keep the exact target
                    // even when the enclosing C++ name is omitted.
                    if (row.repeated_call)
                        if (const auto destructor=text.rfind("::~");destructor!=text.npos) text.erase(0,destructor+2);
                }
            }
        } else text=site.name;
        if (site.show_target && compact && row.op->direct) {
            const auto target=*row.op->direct;
            const auto where="+0x"+hex_rva(target)+" -> ";
            if (row.repeated_call) {
                const auto pos=text.rfind("::");
                if (pos!=text.npos) text.erase(0,pos+2);
                text=where+text;
            } else {
                auto label=image.compact_callee(target);
                text=label.starts_with(where) ? std::move(label) : where+text;
            }
        }
        if (site.sysv && row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP) text.insert(0,"tail ");
        text+="("+joined+(compact ? ")" : ");");
        text+=location;
        if (site.sysv && site.sysv->declaration_only && !row.op->direct) text+=" /* ABI */";
        if (site.sysv && site.sysv->variadic_al)
            text+=" /* SysV saves, al="+std::to_string(*site.sysv->variadic_al)+" */";
        for (unsigned i=0;i<2;++i) if (site.reused_slot_vectors&(1u<<i))
            text+=" /* arg"+std::to_string(i+5)+" slot <- xmm"+std::to_string(i+4)+
                  ".lo"+std::to_string(site.stack[i])+" */";
        if (physical) {
            if (before_call) *before_call=std::move(sequence);
            else text.insert(0,sequence);
        }
        if (site.show_target && !compact && row.op->direct) text+=" /* +0x"+hex_rva(*row.op->direct)+" */";
    } else if (expression && compact && row.op->direct) {
        text="call("+image.compact_callee(*row.op->direct,row.repeated_call);
        if (!joined.empty()) text+=","+joined;
        text+=")";
    } else {
        text=statement(image,ip,*row.op,compact,row.repeated_call);
        if (compact) text+=" ["+joined+"]";
        else {
            // A named import thunk has a trailing symbol comment.
            const auto suffix=text.ends_with(");") ? text.size()-2 : text.find("); /* ");
            if (!sequence.empty()) text.insert(suffix+1,")");
            if (!joined.empty()) text.insert(suffix,", "+joined);
            if (!sequence.empty()) text.insert(0,"("+sequence);
        }
    }
    append_transfer(code.transfers,ip,text);
    return text;
}
} // namespace dfa::native
