#include "native_callsite.hpp"
#include "native_decode.hpp"
#include "native_stride.hpp"
#include "native_use.hpp"
#include "native_xref_decode.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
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
unsigned bit(Reg r) {
    r=full(r);
    return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 ? 1u<<(r-ZYDIS_REGISTER_RAX) : 0;
}
bool low_register(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.size==8 || v.size==16) &&
           !(v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH);
}
unsigned inputs(const ZydisDecodedOperand &v) {
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return bit(v.reg.value);
    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return bit(v.mem.base)|bit(v.mem.index);
    return 0;
}
bool zero(const FunctionOp &op) {
    const auto m=op.ins.mnemonic;
    return (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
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
        call.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ||
        (call.op->direct && next && (next->conditional() || result_copy(*next)))) return count;
    const auto &prev=rows[rows.size()-count-1];
    if (prev.kind!=BodyRowKind::Statement || prev.op->ins.operand_count_visible!=2) return count;
    const auto &op=*prev.op;
    if (op.ops[0].type!=ZYDIS_OPERAND_TYPE_MEMORY &&
        (op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ins.mnemonic==ZYDIS_MNEMONIC_LEA)) return count;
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

struct Copies {
    static constexpr unsigned slot=7,narrow=8,saved=16;
    std::array<std::uint8_t,16> regs{};

    bool merge(const Copies &other) {
        bool changed=false;
        for (unsigned i=0;i<regs.size();++i) {
            const auto a=regs[i],b=other.regs[i];
            regs[i]=(a&slot)==(b&slot) ? a|b : 0;
            changed|=a!=regs[i];
        }
        return changed;
    }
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
    for (auto &[ip,op]:code.ops) {
        const auto kind=op.ins.meta.category;
        const bool call=kind==ZYDIS_CATEGORY_CALL;
        if (call && op.linked()) return;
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
    Copies start;
    for (unsigned i=0;i<args.size();++i) start.regs[args[i]-ZYDIS_REGISTER_RAX]=i+1;
    // A call which is itself a jump target needs just one merged state.
    struct Point { Copies before; unsigned preserved=0; bool reached=false; };
    using Iter=decltype(code.ops)::iterator;
    std::vector<std::pair<Iter,Copies>> work{{code.ops.begin(),start}};
    std::vector<Point> points(count);
    unsigned probes=16,budget=768;
    if (objects) budget+=2*static_cast<unsigned>(code.ops.size());
    auto abandon=[&] { if (objects) finalize_objects(code,false); };
    while (!work.empty()) {
        auto [it,state]=work.back();
        work.pop_back();
        for (;;) {
            if (!budget) return abandon();
            --budget;
            auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (!code.back_edge && ip>last) break;
            const auto kind=ins.meta.category;
            bool first=false;
            if (op.incoming || kind==ZYDIS_CATEGORY_CALL) {
                auto &point=points[op.flow_index];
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
                auto &call=points[op.flow_index];
                if (first) {
                    const auto live=state.candidates(image.sysv_abi());
                    call.preserved=preserved_call_registers(image,ip,op,live,probes);
                }
                state.cross_call(call.preserved);
            } else {
                if (op.no_return || terminal_instruction(ins,image.pe.subsystem)) break;
                if (objects) track_object(op,state);
                state.step(image,ip,op);
                if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!op.direct) return abandon();
                    if (op.destination) {
                        if (!op.destination->incoming) return abandon();
                        work.emplace_back(code.ops.find(*op.direct),state);
                    }
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) break;
        }
    }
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
};

// A same-name clone may have specialized its ABI. Match the declared
// inputs against actual reads before their first writes in the callee.
struct ArgumentReads {
    unsigned seen=0,defined=0,byte_slots=0,word_slots=0;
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
    if (!info || !info->typed(target)) {
        automatic=Project::automatic(image,target);
        if (!automatic) return {};
        info=automatic.get();
    }
    Signature result;
    ArgumentReads reads;
    const auto args=slots(image);
    for (unsigned i=0;i<=args.size();++i) {
        const unsigned w=info->parameter(target,i).bits;
        if (!w) break;
        if (i>=args.size()) return {};
        if (w!=32 && w!=64) {
            if (!automatic || result_layout || image.project || (w!=8 && w!=16)) return {};
            (w==8 ? reads.byte_slots : reads.word_slots)|=bit(args[i]);
            result.narrow|=bit(args[i]);
        }
        result.widths[i]=w;
        ++result.count;
    }
    if (!target_name(image,target,info,automatic.get(),result)) return {};
    unsigned required=0,possible=0;
    for (auto r:slots(image)) possible|=bit(r);
    for (auto r:slots(image).first(result.count)) required|=bit(r);
    if (!required || !consumes(image,target,required,possible,automatic && !result_layout,reads)) return {};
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
                   bool debug_targets) {
    const bool observe=debug_targets || (code.automatic_types && !image.project && !code.inferred &&
                                        (image.sysv_abi() || !image.vectorcall_entry(entry)));
    if (!code.bound || (!observe && code.known_calls.empty()) || !code.partial.empty() ||
        !code.switches.empty() || !code.jumps.empty() || code.ops.begin()->first!=entry) return;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL &&
            (op.destination || (op.direct && *op.direct>=entry && *op.direct<*code.bound))) return;
    }
    // Independent lookups must not displace a previously verified site.
    KnownCalls fresh{image,code,known.scalar_result,{},12,4};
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
    std::array<U32,8> used{};
    // Spend the same per-function byte allowance on fewer, clearer
    // labels when calls carry descriptions longer than a short name.
    unsigned count=0,probes=16,remaining=18*8;
    void select(const Image &image,std::span<const BodyRow> assigned,BodyRow &row) {
        for (unsigned i=0;i<assigned.size() && count<used.size() && probes;++i) {
            const auto &op=*assigned[i].op;
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || op.ops[0].size!=64 ||
                op.ins.address_width!=64 || op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                op.ops[1].mem.base!=ZYDIS_REGISTER_RIP) continue;
            --probes;
            const auto addr=xref::static_address(image,assigned[i].rva,op.ins,op.ops[1]);
            if (!addr || std::find(used.begin(),used.begin()+count,*addr)!=used.begin()+count) continue;
            const auto literal=image.literal(*addr);
            // Long pathnames and symbol names obscure the actual arguments.
            // Reserve the larger allowance for readable phrases.
            if (literal.empty() || literal.size()>50 || literal.size()>remaining ||
                (literal.size()>18 && (literal.find(' ')==literal.npos ||
                 literal.find('/')!=literal.npos || literal.find("\\\\")!=literal.npos)) ||
                std::none_of(literal.begin(),literal.end(),[](unsigned char c) {
                    return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') || c>=128;
                })) continue;
            used[count++]=*addr;
            remaining-=static_cast<unsigned>(literal.size());
            row.preview_input=i+1;
            break;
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

void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry) {
    if (code.fragment || code.overlap || !code.local_branches_known()) return;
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
                        previews.select(image,assigned.subspan(prefix),row);
                        if (row.preview_input) row.preview_input+=prefix;
                    }
                    out-=assigned.size();
                    row.rva=rows[out].rva;
                    row.kind=BodyRowKind::CallSetup;
                    row.entry_inputs=(leading<<update_shift)|(prefix<<prefix_shift);
                    row.count=static_cast<std::uint8_t>(assigned.size()+(leading ? leading-1 : 0));
                }
            }
        }
        if (out!=i) rows[out]=std::move(row);
        ++out;
    }
    rows.resize(out);
    if (last_copy || objects) entry_copies(image,code,body,entry,last_copy,objects,pending);
    if (!untyped || debug_targets) forward_calls(image,code,body,entry,known,debug_targets);
}

bool ordered_call_setup(const BodyRow &row) {
    return row.kind==BodyRowKind::CallSetup && (row.entry_inputs>>prefix_shift)!=0;
}

const FunctionOp *call_input_copy(const FunctionCode &code,const FunctionOp &producer,const BodyRow &call) {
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
    if (++it==code.ops.end() || &it->second!=call.op || code.known_calls.contains(it->first)) return nullptr;
    return &copy;
}

std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement,RenderUpdate update,bool expression) {
    const auto leading=row.kind==BodyRowKind::CallSetup ? (row.entry_inputs>>update_shift)&3u : 0u;
    const auto prefix=row.kind==BodyRowKind::CallSetup ? row.entry_inputs>>prefix_shift : 0u;
    if (prefix && expression) return {};
    const bool chain=row.kind==BodyRowKind::CallSetup && row.compact_count==2;
    const auto extra=leading ? leading-1 : unsigned(chain);
    auto begin=std::next(code.ops.find(row.rva),extra);
    const auto setup_count=row.kind==BodyRowKind::CallSetup ? row.count-extra : 0u;
    const auto ip=std::next(begin,setup_count)->first;
    auto known=code.known_calls.find(ip);
    if (known!=code.known_calls.end() && !known->second.count) known=code.known_calls.end();
    // Up to six GPRs and one additional explicit assignment.
    std::array<std::string,7> values;
    for (unsigned i=0;i<setup_count;++i,++begin) {
        const auto &[at,op]=*begin;
        const bool omit=known!=code.known_calls.end() && (known->second.omit&bit(op.ops[0].reg.value));
        const bool stack=op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY;
        const bool brief=compact && !omit && (!stack || prefix);
        std::string input;
        if (!i && chain) {
            input=ZydisRegisterGetString(op.ops[0].reg.value);
            input+="=";
            input+=statement(image,row.rva,std::prev(begin)->second,true,false);
        } else if (const auto origin=(row.entry_inputs>>(3*(i+extra)))&Copies::slot) {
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
        if (stack && compact)
            if (const auto eq=input.find(" = ");eq!=input.npos) input.replace(eq,3,"=");
        // Do not split projected results or tip an otherwise unnamed
        // compact view back to assembly just to add a debug preview.
        if (!expression && row.preview_input==i+1 &&
            (!compact || !code.automatic_types || !code.operand_names.empty()))
            if (const auto addr=xref::static_address(image,at,op.ins,op.ops[1]))
                input+=" /* "+image.literal(*addr)+" */";
        auto index=i;
        if (known!=code.known_calls.end()) {
            const auto reg=full(op.ops[0].reg.value);
            const auto args=slots(image);
            index=static_cast<unsigned>(std::find(args.begin(),args.end(),reg)-args.begin());
            if (omit && (i || !leading)) {
                // Statement supplies an exact-width RHS even in compact
                // mode. Drop only the leading destination of this copy.
                if (const auto eq=input.find(" = ");eq!=input.npos) input.erase(0,eq+3);
                if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ops[0].size==32)
                    input="u32("+input+")";
            }
        }
        values[index]=std::move(input);
    }
    std::string joined,sequence;
    const unsigned count=known==code.known_calls.end() ? setup_count : known->second.count;
    for (unsigned i=0;i<count;++i) {
        if (!compact && i<prefix) {
            // In pseudo-C use the comma operator to preserve the order of
            // every memory observation, even two reads at the same address.
            sequence+=values[i]+", ";
            continue;
        }
        if (i!=(compact ? 0u : prefix)) joined+=compact ? "," : ", ";
        if (known!=code.known_calls.end() && values[i].empty()) {
            const auto &site=known->second;
            const bool wide=site.wide&(1u<<i);
            const auto *caller=code.automatic_types ? code.automatic_types.get() : image.project.get();
            if (caller && site.forwarded[i]) {
                const auto arg=caller->parameter(site.caller,site.forwarded[i]-1);
                if (arg.bits==(wide ? 64u : 32u)) {
                    if (arg.reference) joined+="&";
                    joined+=arg.name;
                    continue;
                }
            }
            auto r=slots(image)[i];
            if (!wide) r=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,ZydisRegisterGetId(r));
            joined+=ZydisRegisterGetString(r);
        } else joined+=values[i];
    }
    std::string text;
    if (known!=code.known_calls.end()) {
        const auto &site=known->second;
        text=site.name;
        if (site.show_target && compact) {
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
        text+="("+joined+(compact ? ")" : ");");
        if (site.show_target && !compact) text+=" /* +0x"+hex_rva(*row.op->direct)+" */";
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
