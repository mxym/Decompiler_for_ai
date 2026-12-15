#include "native_function.hpp"
#include "native_integer.hpp"

namespace dfa::native {
namespace {
using Iter=decltype(FunctionCode::ops)::const_iterator;
using U64=std::uint64_t;
using Value=std::optional<U64>;
using Reg=ZydisRegister;

// Demand-driven variant of the width-limited integer folding used by
// Ghidra's OpBehavior. Work back from an actual address, within one
// bounded slice. Every operand and branch shares the same work budget.
// No expression tree, memory reads, provisional loop values or new pass.
struct Constants {
    const Image &image;
    Iter begin;
    unsigned remaining=16,probes=32;
    Constants(const Image &img,Iter start) : image(img),begin(start) {}
    ZydisDecodedOperand scratch[ZYDIS_MAX_OPERAND_COUNT];

    // Equality holds on one outgoing edge, not throughout the block.
    // Never extend a comparison of EDX to RDX: no register was written.
    Value edge(Iter it,Reg r,bool taken) {
        const auto &[ip,branch]=*it;
        const auto &ins=branch.ins;
        if (!remaining || !branch.direct || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
        --remaining;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && taken && ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR)
            return before(it,r);
        // Only ordinary Jcc. LOOP also modifies the count register.
        if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR ||
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return {};
        if (ins.mnemonic==(taken ? ZYDIS_MNEMONIC_JZ : ZYDIS_MNEMONIC_JNZ) &&
            !branch.incoming && !branch.non_branch_entry && it!=begin) {
            const auto &[pc,cmp]=*std::prev(it);
            if (pc+cmp.ins.length==ip && cmp.ins.operand_count_visible==2 &&
                cmp.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && cmp.ops[0].reg.value==r &&
                cmp.ops[0].size>=32 && !(cmp.ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                const auto &right=cmp.ops[1];
                if (cmp.ins.mnemonic==ZYDIS_MNEMONIC_CMP && right.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    return right.imm.value.u&fixed_width::low(cmp.ops[0].size);
                if (cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST && right.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    right.reg.value==r) return 0;
            }
        }
        return before(it,r);
    }

    // Match *all* explicit predecessors against the linker's edge count.
    // Missing, backward and table edges cannot be silently left out. No
    // predecessor vector or walk of the whole function just to prove a use.
    Value join(Iter it,Reg r) {
        const auto &use=it->second;
        auto need=use.incoming;
        if (need>remaining || !probes) return {};
        auto prev=std::prev(it);
        if (prev->first+prev->second.ins.length!=it->first) return {};
        Value common;
        const auto &last=prev->second.ins;
        if (last.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && last.mnemonic!=ZYDIS_MNEMONIC_RET) {
            common=before(it,r,true);
            if (!common) return {};
        }
        for (auto p=it;need && p!=begin && probes && remaining;) {
            --probes;
            if ((--p)->second.destination!=&use) continue;
            const auto v=edge(p,r,true);
            if (!v || (common && *common!=*v)) return {};
            common=v;
            --need;
        }
        return need ? Value{} : common;
    }

    Value before(Iter it,Reg r,bool fallthrough=false) {
        const auto id=gpr_number(r);
        if (id<0 || id==gpr_number(ZYDIS_REGISTER_RSP)) return {};
        while (remaining && it!=begin) {
            const auto &use=it->second;
            if (use.non_branch_entry || use.remote_label) return {};
            if (use.incoming && !fallthrough) return join(it,r);
            fallthrough=false;
            const auto next=it->first;
            const auto &[ip,op]=*--it;
            const auto &ins=op.ins;
            if (ip+ins.length!=next) return {};
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) return edge(it,r,false);
            --remaining;
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
                ins.meta.category==ZYDIS_CATEGORY_SYSTEM || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
                ins.meta.category==ZYDIS_CATEGORY_UINTR || ins.meta.category==ZYDIS_CATEGORY_VTX ||
                ins.meta.category==ZYDIS_CATEGORY_SGX || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
                terminal_instruction(ins,image.pe.subsystem))
                return {};
            const auto args=data_operands(image,ip,op,scratch);
            if (!args.data()) return {};
            for (const auto &v:args) {
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                    gpr_number(v.reg.value)!=id) continue;
                // A partial, conditional or implicit definition cannot
                // prove the whole address. A 32-bit write clears bits 32..63.
                if (&v!=args.data() || !ins.operand_count_visible || v.size<32 ||
                    (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
                return definition(it);
            }
        }
        return {};
    }

    Value definition(Iter it) {
        const auto &op=it->second;
        const auto &ins=op.ins;
        const auto *v=op.ops;
        const auto m=ins.mnemonic;
        const auto count=ins.operand_count_visible;
        if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || (v[0].size!=32 && v[0].size!=64) ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK))
            return {};
        const U64 mask=v[0].size==32 ? UINT32_MAX : UINT64_MAX;
        if (count==2 && m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            return v[1].imm.value.u&mask;
        if (count==2 && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==v[0].reg.value) return 0;
        if (count==2 && m==ZYDIS_MNEMONIC_LEA && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            ins.address_width==64) {
            const auto &mem=v[1].mem;
            if (mem.base==ZYDIS_REGISTER_RIP) return {};
            const auto base=mem.base==ZYDIS_REGISTER_NONE ? Value{0} : before(it,mem.base);
            if (!base) return {};
            const auto index=mem.index==ZYDIS_REGISTER_NONE ? Value{0} :
                             mem.index==mem.base ? base : before(it,mem.index);
            if (index) return (*base+*index*mem.scale+U64(mem.disp.value))&mask;
            return {};
        }
        if (count==2 && (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
            m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)) {
            if (v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || !v[1].size || v[1].size>64) return {};
            auto src=before(it,v[1].reg.value);
            if (!src) return {};
            if (v[1].reg.value>=ZYDIS_REGISTER_AH && v[1].reg.value<=ZYDIS_REGISTER_BH) *src>>=8;
            const auto low=fixed_width::low(v[1].size);
            *src&=low;
            if ((m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD) &&
                (*src&(U64{1}<<(v[1].size-1)))) *src|=~low;
            return *src&mask;
        }
        if (count==1 && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC ||
                         m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT)) {
            auto a=before(it,v[0].reg.value);
            if (!a) return {};
            if (m==ZYDIS_MNEMONIC_INC) return (*a+1)&mask;
            if (m==ZYDIS_MNEMONIC_DEC) return (*a-1)&mask;
            return (m==ZYDIS_MNEMONIC_NEG ? 0-*a : ~*a)&mask;
        }
        if (count!=2 && !(count==3 && m==ZYDIS_MNEMONIC_IMUL)) return {};
        switch (m) {
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_IMUL:
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: break;
        default: return {};
        }
        const auto &x=v[count-2],&y=v[count-1];
        if (x.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (y.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE && y.type!=ZYDIS_OPERAND_TYPE_REGISTER)) return {};
        const auto l=before(it,x.reg.value);
        if (!l) return {};
        const auto right=y.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? Value{y.imm.value.u} :
                         y.reg.value==x.reg.value ? l : before(it,y.reg.value);
        if (!right) return {};
        return fixed_width::fold(m,v[0].size,*l,*right);
    }
};
} // namespace

void resolve_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it) {
    auto &op=it->second;
    op.index_checked=true;
    const auto &ins=op.ins;
    if (ins.address_width!=64 || code.overlap || code.fragment || code.windowed || code.resume_rva ||
        !code.partial.empty() || ins.operand_count_visible!=2 || bit_string_index(ins,op.ops)) return;
    const auto &v=op.ops[op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM &&
        v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN) || v.mem.index==ZYDIS_REGISTER_NONE ||
        v.mem.base==v.mem.index || gpr_number(v.mem.base)<0 || gpr_number(v.mem.index)<0 ||
        (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return;
    Constants constants{image,code.ops.begin()};
    const auto value=constants.before(it,v.mem.index);
    if (!value) return;
    // x64 address arithmetic wraps before displacement qualification.
    const auto delta=std::bit_cast<std::int64_t>(*value*v.mem.scale+U64(v.mem.disp.value));
    if (delta<INT32_MIN || delta>INT32_MAX) return;
    op.index_displacement=static_cast<std::int32_t>(delta);
    op.fixed_index=true;
}
} // namespace dfa::native
