#include "native_function.hpp"
#include "native_decode.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
bool rsp(Reg r) {
    return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RSP;
}
bool stack(const ZydisDecodedOperand &v) {
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return rsp(v.reg.value);
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && (rsp(v.mem.base) || rsp(v.mem.index));
}
bool body_uses_stack(const Image &image,U32 ip,const FunctionOp &op) {
    const auto &ins=op.ins;
    if (std::any_of(op.ops,op.ops+ins.operand_count_visible,stack)) return true;
    if (ins.operand_count_visible==ins.operand_count || ins.mnemonic==ZYDIS_MNEMONIC_CALL) return false;
    const auto bytes=image.at(ip,true);
    ZydisDecodedInstruction full;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
    if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
        bytes.size(),&full,args)) || full.length!=ins.length) return true;
    return std::any_of(args+full.operand_count_visible,args+full.operand_count,stack);
}
unsigned adjust(const FunctionOp &op,ZydisMnemonic m) {
    if (op.ins.mnemonic!=m || op.ins.operand_count_visible!=2 || op.live_flags_after ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_RSP ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    const auto n=op.ops[1].imm.value.u;
    return n<=4096 && !(n%8) ? static_cast<unsigned>(n) : 0;
}
Reg saved_register(const FunctionOp &op,ZydisMnemonic m) {
    return op.ins.mnemonic==m && op.ins.operand_count_visible==1 &&
           op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? op.ops[0].reg.value : ZYDIS_REGISTER_NONE;
}
} // namespace

// Hide only a balanced ABI save/restore in the compact view. Keep the
// original instructions for decompile, raw views, and branch addresses.
// Reject a function as a whole if any path can bypass a save or restore,
// inspect the adjusted stack, or enter/leave through an unknown edge.
void compact_frame(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.ops.size()<4 || !code.jumps.empty() || !code.switches.empty()) return;
    auto it=code.ops.begin();
    const auto end=code.ops.end();
    if (it->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) {
        if (it->second.incoming || it->first+it->second.ins.length!=std::next(it)->first) return;
        ++it;
    }
    std::array<Reg,8> saves{};
    unsigned count=0;
    const bool sysv=image.sysv_abi();
    std::vector<U32> hidden;
    auto hide=[&](bool shared) {
        const auto &[ip,op]=*it;
        if ((!shared && op.incoming) || op.folded || op.loop_head || op.loop_latch ||
            (op.ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND)) ||
            (image.project && (!image.project->comment(ip).empty() || !image.project->label(ip).empty()))) return false;
        hidden.push_back(ip);
        ++it;
        return it!=end && std::uint64_t(ip)+op.ins.length==it->first;
    };
    while (it!=end) {
        auto r=saved_register(it->second,ZYDIS_MNEMONIC_PUSH);
        if (!nonvolatile_gpr(r,sysv)) break;
        if (count==saves.size() || std::find(saves.begin(),saves.begin()+count,r)!=saves.begin()+count ||
            !hide(false)) return;
        saves[count++]=r;
    }
    const auto allocation=adjust(it->second,ZYDIS_MNEMONIC_SUB);
    if (allocation && !hide(false)) return;
    if (!count && !allocation) return;
    bool call=false,returned=false;
    for (;it!=end;++it) {
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_POP || (allocation && adjust(op,ZYDIS_MNEMONIC_ADD)==allocation)) {
            if (allocation && (adjust(op,ZYDIS_MNEMONIC_ADD)!=allocation || !hide(true))) return;
            for (unsigned i=count;i;--i)
                if (saved_register(it->second,ZYDIS_MNEMONIC_POP)!=saves[i-1] ||
                    !hide(!allocation && i==count)) return;
            const auto &ret=it->second;
            if (ret.incoming || ret.ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
                ret.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ret.ins.operand_count_visible) return;
            returned=true;
            continue;
        }
        if (op.no_return || ins.meta.category==ZYDIS_CATEGORY_RET || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
            ins.meta.category==ZYDIS_CATEGORY_SYSRET || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            undefined_opcode(m) || m==ZYDIS_MNEMONIC_HLT || body_uses_stack(image,ip,op)) return;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (m!=ZYDIS_MNEMONIC_CALL || op.destination || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                (allocation+count*8)%16!=8 || (!sysv && allocation<32)) return;
            call=true;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!op.destination) return;
            if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) continue;
        }
        if (std::next(it)==end || std::uint64_t(ip)+ins.length!=std::next(it)->first) return;
    }
    if (!returned || (!call && !allocation)) return;
    std::vector<std::size_t> visible;
    auto keep=[&](std::size_t i) {
        const auto &row=body.rows[i];
        if (row.kind==BodyRowKind::Text || !std::binary_search(hidden.begin(),hidden.end(),row.rva))
            visible.push_back(i);
    };
    if (body.compact_rows.empty()) {
        for (std::size_t i=0;i<body.rows.size();++i) keep(i);
    } else for (auto i:body.compact_rows) keep(i);
    if (visible.size()>=2) body.compact_rows=std::move(visible);
}
} // namespace dfa::native
