#include "native_call.hpp"
#include "native_callsite.hpp"
#include "native_decode.hpp"
#include "native_scalar_coverage.hpp"
#include "native_value_bits.hpp"
#include "native_abi.hpp"

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
constexpr unsigned id(Reg r) {return r-ZYDIS_REGISTER_RAX;}
Reg full(Reg r) {return enclosing64(r);}
bool gpr(Reg r) {return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15;}
constexpr Reg windows[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
constexpr Reg unix_args[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                           ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
bool reg(const ZydisDecodedOperand &v,Reg r) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
}
bool adjust(const FunctionOp &op,ZydisMnemonic m) {
    return op.ins.mnemonic==m && op.ins.operand_count_visible==2 && reg(op.ops[0],ZYDIS_REGISTER_RSP) &&
           op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.value.u>0 &&
           op.ops[1].imm.value.u<=4096 && !(op.ops[1].imm.value.u%8);
}

// A helper spilling its inputs can still be register-only from the
// caller's perspective. Check the whole integer subset, including
// implicit reads. No escapes, external memory, or hidden flag inputs.
bool home_operation(const ZydisDecodedInstruction &ins) {
    if (ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_INC:
    case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SHL:
    case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: return true;
    case ZYDIS_MNEMONIC_IMUL: return ins.operand_count_visible>=2;
    default:return false;
    }
}

} // namespace

bool IncomingHomes::save(const FunctionOp &op) {
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count_visible!=2 ||
        (op.ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return false;
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (!frame_slot(dst,op.ins.address_width) || dst.mem.base!=ZYDIS_REGISTER_RSP ||
        src.type!=ZYDIS_OPERAND_TYPE_REGISTER || (src.reg.value>=ZYDIS_REGISTER_AH && src.reg.value<=ZYDIS_REGISTER_BH) ||
        src.size!=dst.size || src.size>64) return false;
    const auto off=dst.mem.disp.value;
    if (off<8 || off>32 || off%8) return false;
    const auto i=static_cast<unsigned>(off/8-1);
    if (full(src.reg.value)!=windows[i] || bits[i]) return false;
    bits[i]=src.size;
    return true;
}

bool IncomingHomes::contains(const ZydisDecodedOperand &memory) const {
    if (!frame_slot(memory,64) || memory.mem.base!=ZYDIS_REGISTER_RSP) return false;
    const auto off=memory.mem.disp.value;
    return off>=8 && off<40 && (off%8)*8+memory.size<=bits[off/8-1];
}

// Validate the complete integer subset on a frozen child. Every data
// read, including a hidden multiply input, refers to an actual reaching
// definition or to one contiguous prefix of ABI argument registers.
std::optional<RegisterLeaf> ScalarCalls::straight(const Image &image,U32 target,FunctionCode &leaf,unsigned &work) {
    RegisterLeaf effects;
    const auto &cfg=function_cfg(image,leaf);
    if (cfg.has_extra_entry(target) || leaf.has_targets || leaf.back_edge) return {};
    ScalarCoverage ready(cfg,work);
    unsigned pos=0;
    const auto args=abi_at(image,target).gprs;
    const auto input=[&](Reg r,unsigned width) {
        // AH..BH cannot be recovered from a low-byte argument.
        if (r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH) width=16;
        r=full(r);
        if (r==ZYDIS_REGISTER_NONE) return true;
        if (!gpr(r)) return false;
        const auto source=ready.reg(pos,id(r),fixed_width::low(width));
        if (source.unresolved) return false;
        if (!source.from_entry) return !source.writers.empty();
        if (!source.writers.empty()) return false;
        const auto it=std::find(args.begin(),args.end(),id(r));
        if (it==args.end()) return false;
        const auto index=it-args.begin();
        effects.inputs|=1u<<index;
        effects.widths[index]=std::max(effects.widths[index],width);
        return true;
    };
    IncomingHomes homes;
    bool home_prefix=!image.sysv_abi(),spilled=false;
    for (const auto &[ip,op]:leaf.ops) {
        const auto &ins=op.ins;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (ins.operand_count_visible || !effects.result || ins.operand_width!=64 ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || (effects.inputs&(effects.inputs+1))!=0 ||
                !image.contiguous_code(target,ip-target+ins.length)) return {};
            if (spilled) return effects;
            std::vector<NativeLine> fields;
            if (leaf_return(leaf,target,image.sysv_abi(),fields)) return effects;
            return {};
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) return {};
        const auto instruction=micro_op(image,leaf,ip,op);
        if (!instruction || micro::opaque(ins)) return {};
        const auto operands=instruction.operands;
        const bool save=home_prefix && homes.save(op);
        home_prefix=save;
        spilled|=save;
        if (spilled && !home_operation(ins)) return {};
        const bool frame=(ins.mnemonic==ZYDIS_MNEMONIC_PUSH || ins.mnemonic==ZYDIS_MNEMONIC_POP) &&
                         reg(operands[0],ZYDIS_REGISTER_RBP);
        const bool setup=ins.mnemonic==ZYDIS_MNEMONIC_MOV && reg(operands[0],ZYDIS_REGISTER_RBP) &&
                         reg(operands[1],ZYDIS_REGISTER_RSP);
        if (spilled && setup) return {};
        if (!frame && !setup) {
            const bool zero=(ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER && reg(operands[1],operands[0].reg.value) &&
                operands[0].size>=32;
            // A hidden read (e.g. the accumulator of a multiply)
            // counts just as much as a printed source. For LEA only
            // the low destination bits participate in the sum.
            for (unsigned i=0;i<operands.size();++i) {
                const auto &v=operands[i];
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (spilled && ins.mnemonic!=ZYDIS_MNEMONIC_LEA) {
                        if (save && !i) continue;
                        if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || !homes.contains(v)) return {};
                        continue;
                    }
                    const auto bits=ins.mnemonic==ZYDIS_MNEMONIC_LEA ?
                        std::min<unsigned>(ins.address_width,operands[0].size) : ins.address_width;
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                        !input(v.mem.base,bits) || !input(v.mem.index,bits)) return {};
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && !zero &&
                           (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) &&
                           (i<ins.operand_count_visible || gpr(full(v.reg.value))) &&
                           !input(v.reg.value,v.size)) return {};
            }
            for (unsigned i=0;i<operands.size();++i) {
                const auto &v=operands[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const Reg dest=full(v.reg.value);
                if (!gpr(dest)) {
                    if (spilled && i<ins.operand_count_visible) return {};
                    continue;
                }
                if (nonvolatile_gpr(dest,image.sysv_abi()) || dest==ZYDIS_REGISTER_RSP) return {};
                // A first partial or conditional definition can pass
                // old bits back to the caller. Do not call them dead.
                if ((v.size<32 || (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) &&
                    !ready.written(pos,id(dest),UINT64_MAX)) return {};
                effects.written|=1u<<id(dest);
                if (dest==ZYDIS_REGISTER_RAX && v.size>=32 &&
                    (v.size==64 || !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))) effects.result=v.size;
            }
            ready.define(pos,instruction);
        }
        ++pos;
    }
    return {};
}

const ScalarCalls::Summary *ScalarCalls::read(const Image &image,U32 target,unsigned &remaining) {
    if (!remaining || abi_at(image,target).id==AbiId::Unknown) return nullptr;
    const auto bytes=image.at(target,true);
    const auto range=image.function_range(target);
    if (bytes.empty() || (range && (range->first!=target || range->second<=target ||
        range->second-target>bytes.size()))) return nullptr;
    const auto length=range ? range->second-target :
        std::min<std::size_t>(bytes.size(),image.inferred_length(target,256));
    if (!length || length>UINT32_MAX-target) return nullptr;
    const auto end=target+static_cast<U32>(length);
    if (recent && recent->image==&image && recent->start==target && recent->end==end &&
        recent->bounded==range.has_value()) {
        if (remaining<=recent->cost) { remaining=0; return nullptr; }
        remaining-=recent->cost;
        return &recent->result;
    }

    std::array<std::byte,4096> arena;
    std::pmr::monotonic_buffer_resource storage(arena.data(),arena.size());
    FunctionCode leaf(&storage);
    const auto initial=remaining;
    // Pay for discovery and each mode's instruction inspection. SSA
    // uses and edges additionally spend the same caller allowance.
    const auto limit=std::min(4096u,remaining/3);
    const bool complete=limit && discover_local_body(image,target,end,leaf,limit,LocalBody::Leaf);
    remaining-=std::min(remaining,1+3*static_cast<unsigned>(leaf.ops.size()));
    if (!complete || !remaining || leaf.back_edge || leaf.ops.begin()->first!=target ||
        leaf.ops.rbegin()->first>=end || leaf.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET)
        return nullptr;
    if (!range) {
        leaf.bound.reset();
        leaf.inferred=true;
    }
    Summary result;
    result.direct=straight(image,target,leaf,remaining);
    // A successful straight-line proof could only have written stack
    // memory via a leading home spill. Avoid examining a frame otherwise.
    const auto &first=leaf.ops.begin()->second;
    if (range && remaining && (!result.direct || (first.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
        first.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY)))
        result.framed=frame(image,target,leaf,result.home_only,remaining);
    if (!remaining) return nullptr; // Never remember an interrupted proof, even as an empty summary.
    recent.emplace(Saved{&image,target,end,range.has_value(),initial-remaining,std::move(result)});
    return &recent->result;
}

namespace {
bool stack_operand(const FunctionOp &op) {
    for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
        const auto &v=op.ops[i];
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full(v.reg.value)==ZYDIS_REGISTER_RSP) return true;
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            (full(v.mem.base)==ZYDIS_REGISTER_RSP || full(v.mem.index)==ZYDIS_REGISTER_RSP)) return true;
    }
    return false;
}
} // namespace

// One straight-line caller with a balanced frame. Model the result as a
// local at the call site, so an expression cannot duplicate or skip a call.
std::optional<std::string> call_result(const Image &image,const FunctionCode &code,U32 start,
                                       std::vector<NativeLine> &fields,unsigned caller_bits,ScalarCalls &calls) {
    if (!code.partial.empty() || code.overlap || code.ops.size()<3 || code.ops.size()>48 ||
        code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
        code.ops.rbegin()->second.ins.operand_count_visible || !fields.empty()) return {};
    auto call=std::find_if(code.ops.begin(),code.ops.end(),[](const auto &row) {
        return row.second.ins.mnemonic==ZYDIS_MNEMONIC_CALL;
    });
    if (call==code.ops.end() || !call->second.direct || call->second.no_return ||
        call->second.ins.length!=5 || code.ops.contains(*call->second.direct)) return {};
    const bool sysv=image.sysv_abi();
    const auto args=sysv ? std::span<const Reg>(unix_args) : std::span<const Reg>(windows);
    CallFrame frame;
    std::vector<Reg> saved;
    U32 allocated=0,ip=start;
    for (unsigned i=0;i<args.size();++i) frame.surviving[id(args[i])]=i+1;
    bool closing=false,updates_result=false;
    const auto target=*call->second.direct;
    for (const auto &[at,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (ip!=at || op.incoming || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|
            ZYDIS_ATTRIB_HAS_NOTRACK|ZYDIS_ATTRIB_HAS_OPERANDSIZE|ZYDIS_ATTRIB_HAS_ADDRESSSIZE)) ||
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return {};
        ip+=ins.length;
        if (at==call->first) {
            if ((!sysv && allocated<32) || ((allocated+8*saved.size())&15)!=8) return {};
            frame.first=ip;
            continue;
        }
        if (at<call->first) {
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
            if (m==ZYDIS_MNEMONIC_PUSH && !allocated && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                gpr(op.ops[0].reg.value) && op.ops[0].reg.value!=ZYDIS_REGISTER_RSP) {
                saved.push_back(op.ops[0].reg.value);
                continue;
            }
            if (!allocated && adjust(op,ZYDIS_MNEMONIC_SUB)) {
                allocated=static_cast<U32>(op.ops[1].imm.value.u);
                continue;
            }
            if (m!=ZYDIS_MNEMONIC_MOV || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
            const Reg dst=op.ops[0].reg.value,src=op.ops[1].reg.value;
            if (!gpr(dst) || !gpr(src) || !nonvolatile_gpr(dst,sysv) ||
                std::find(saved.begin(),saved.end(),dst)==saved.end()) return {};
            if (dst==ZYDIS_REGISTER_RBP && src==ZYDIS_REGISTER_RSP) frame.surviving[id(dst)]=0;
            else if (frame.surviving[id(src)]) frame.surviving[id(dst)]=frame.surviving[id(src)];
            else return {};
            continue;
        }
        if (!closing && (m==ZYDIS_MNEMONIC_RET || m==ZYDIS_MNEMONIC_POP || adjust(op,ZYDIS_MNEMONIC_ADD))) {
            frame.end=at;
            closing=true;
        }
        if (!closing) {
            const auto cat=ins.meta.category;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_CALL ||
                m==ZYDIS_MNEMONIC_PUSH || stack_operand(op)) return {};
            // This view represents a transformation of the call result.
            // Narrowing an untouched RAX to the caller's declared width
            // must not make unrelated work in other registers disappear.
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && full(v.reg.value)==ZYDIS_REGISTER_RAX &&
                    (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) updates_result=true;
            }
            continue;
        }
        if (m==ZYDIS_MNEMONIC_RET && at==code.ops.rbegin()->first) break;
        if (adjust(op,ZYDIS_MNEMONIC_ADD)) {
            auto bytes=static_cast<U32>(op.ops[1].imm.value.u);
            if (bytes<allocated) return {};
            bytes-=allocated;
            allocated=0;
            while (bytes) {
                if (saved.empty() || nonvolatile_gpr(saved.back(),sysv)) return {};
                saved.pop_back();
                bytes-=8;
            }
        } else if (m==ZYDIS_MNEMONIC_POP && !saved.empty() && !allocated &&
                   reg(op.ops[0],saved.back()) && saved.back()!=ZYDIS_REGISTER_RAX) saved.pop_back();
        else return {};
    }
    if (!closing || !updates_result || frame.first>=frame.end || !saved.empty() || allocated) return {};
    auto remaining=ScalarCalls::allowance;
    const auto *summary=calls.read(image,target,remaining);
    if (!summary) return {};
    const auto &effects=summary->direct;
    if (!effects || !accepts_call_projection(image,code,start,call->first,target,effects->widths)) return {};
    frame.result_bits=effects->result;
    frame.caller_bits=caller_bits;
    for (unsigned i=0;i<frame.surviving.size();++i)
        if (effects->written&(1u<<i)) frame.surviving[i]=0;
    std::vector<NativeLine> rows;
    auto result=evaluate_call_tail(code,frame,sysv,rows);
    if (!result) return {};
    if (rows.empty()) rows.push_back({frame.first,"return "+*result});
    if (std::none_of(rows.begin(),rows.end(),[](const auto &row){return row.text.find("v0")!=row.text.npos;}))
        return {};
    std::string name=image.display_name(target);
    if (name.empty()) name="sub_"+hex_rva(target);
    std::string binding="v0 = "+name+"(";
    for (unsigned i=0;effects->inputs>>i;++i) {
        if (i) binding+=", ";
        binding+="arg"+std::to_string(i+1);
    }
    binding+=")";
    rows.insert(rows.begin(),NativeLine{call->first,std::move(binding)});
    fields=std::move(rows);
    return result;
}
} // namespace dfa::native
