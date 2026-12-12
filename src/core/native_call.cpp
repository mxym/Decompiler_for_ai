#include "native_call.hpp"
#include "native_decode.hpp"

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
constexpr unsigned id(Reg r) {return r-ZYDIS_REGISTER_RAX;}
Reg full(Reg r) {return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);}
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

struct Effects {
    unsigned inputs=0,result=0;
    U32 written=0;
};

// A direct call is eligible only if the existing evaluator can account for
// the entire callee, including every load. Record reads before definitions
// instead of guessing the arity from the caller's register assignments.
std::optional<Effects> inspect(const Image &image,U32 target) {
    if (image.go_code(target) || (!image.sysv_abi() && image.vectorcall_entry(target))) return {};
    auto bytes=image.at(target,true);
    if (bytes.empty()) return {};
    if (auto bounds=image.function_range(target)) {
        if (bounds->first!=target || bounds->second<=target || bounds->second-target>bytes.size()) return {};
        bytes=bytes.first(bounds->second-target);
    } else bytes=bytes.first(std::min<std::size_t>(bytes.size(),image.inferred_length(target,256)));
    Effects effects;
    std::array<std::byte,4096> arena;
    std::pmr::monotonic_buffer_resource storage(arena.data(),arena.size());
    FunctionCode leaf(&storage);
    const auto args=image.sysv_abi() ? std::span<const Reg>(unix_args) : std::span<const Reg>(windows);
    const auto input=[&](Reg r) {
        r=full(r);
        if (r==ZYDIS_REGISTER_NONE) return true;
        if (!gpr(r)) return false;
        if (effects.written&(1u<<id(r))) return true;
        const auto it=std::find(args.begin(),args.end(),r);
        if (it==args.end()) return false;
        effects.inputs|=1u<<(it-args.begin());
        return true;
    };
    U32 ip=target;
    while (!bytes.empty() && leaf.ops.size()<32) {
        auto &op=leaf.ops[ip];
        ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&op.ins,operands)))
            return {};
        const auto &ins=op.ins;
        std::copy_n(operands,ins.operand_count_visible,op.ops);
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (ins.operand_count_visible || !effects.result ||
                (effects.inputs&(effects.inputs+1))!=0) return {};
            std::vector<NativeLine> fields;
            if (leaf_return(leaf,target,image.sysv_abi(),fields)) return effects;
            return {};
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) return {};
        const bool frame=(ins.mnemonic==ZYDIS_MNEMONIC_PUSH || ins.mnemonic==ZYDIS_MNEMONIC_POP) &&
                         reg(operands[0],ZYDIS_REGISTER_RBP);
        const bool setup=ins.mnemonic==ZYDIS_MNEMONIC_MOV && reg(operands[0],ZYDIS_REGISTER_RBP) &&
                         reg(operands[1],ZYDIS_REGISTER_RSP);
        if (!frame && !setup) {
            const bool zero=(ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER && reg(operands[1],operands[0].reg.value) &&
                operands[0].size>=32;
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=operands[i];
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || !input(v.mem.base) || !input(v.mem.index)) return {};
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && !zero &&
                           (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) && !input(v.reg.value)) return {};
            }
            for (unsigned i=0;i<ins.operand_count;++i) {
                const auto &v=operands[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const Reg dest=full(v.reg.value);
                if (!gpr(dest)) continue;
                if (nonvolatile_gpr(dest,image.sysv_abi()) || dest==ZYDIS_REGISTER_RSP) return {};
                if (v.size<32 && !(effects.written&(1u<<id(dest)))) return {};
                effects.written|=1u<<id(dest);
                if (dest==ZYDIS_REGISTER_RAX && v.size>=32) effects.result=v.size;
            }
        }
        ip+=ins.length;
        bytes=bytes.subspan(ins.length);
    }
    return {};
}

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
                                       std::vector<NativeLine> &fields,unsigned caller_bits) {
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
    const auto effects=inspect(image,target);
    if (!effects) return {};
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
