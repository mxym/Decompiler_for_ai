#include "native_function.hpp"
#include "native_callsite.hpp"
#include "native_decode.hpp"
#include "native_xmm.hpp"
#include <algorithm>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using U32=std::uint32_t;

// Number of low bits established by a write on this path. Conditional
// moves, read-modify-write and implicit results cannot establish new bits.
// In particular an isolated SETcc into AL never constitutes an AX result.
unsigned written(const FunctionOp &op,unsigned prior) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
        ins.meta.category==ZYDIS_CATEGORY_SYSCALL || ins.meta.category==ZYDIS_CATEGORY_SYSTEM) return 0;
    if (!ins.operand_count_visible || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return prior;
    const auto &dst=op.ops[0];
    if (dst.reg.value!=ZYDIS_REGISTER_RAX && dst.reg.value!=ZYDIS_REGISTER_EAX &&
        dst.reg.value!=ZYDIS_REGISTER_AX && dst.reg.value!=ZYDIS_REGISTER_AL) return prior;
    const bool zero=(m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==dst.reg.value;
    if (!zero) {
        if (dst.actions!=ZYDIS_OPERAND_ACTION_WRITE) return prior;
        const bool product=m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3;
        if (!product && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD &&
            m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_POP &&
            m!=ZYDIS_MNEMONIC_MOVD && m!=ZYDIS_MNEMONIC_MOVQ && ins.meta.category!=ZYDIS_CATEGORY_SETCC)
            return prior;
        if (ins.operand_count_visible==2 || product) {
            const auto &v=op.ops[1];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v.reg.value)==ZYDIS_REGISTER_RAX &&
                prior<(v.reg.value==ZYDIS_REGISTER_AH ? 16 : v.size)) return prior;
        }
    }
    return std::max<unsigned>(prior,dst.size>=32 ? 64 : dst.size);
}

using Iter=decltype(FunctionCode::ops)::const_iterator;

// Reserve debug lookups for calls that could actually supply this
// function's result. The normal data-flow pass below still checks every
// path, including any other entrances to the epilogue.
bool near_return(const FunctionCode &code,Iter it,unsigned width,unsigned fp) {
    for (unsigned left=16;left;--left) {
        const auto &[ip,op]=*it;
        if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!op.destination || !op.direct) return false;
            it=code.ops.find(*op.direct);
            if (it==code.ops.end()) return false;
        } else if (++it==code.ops.end() || it->first!=ip+op.ins.length) return false;
        const auto &next=it->second;
        if (next.ins.mnemonic==ZYDIS_MNEMONIC_RET) return true;
        if (next.no_return || next.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
        if (fp ? (floating_written(next,0,fp) || !floating_written(next,fp,fp)) :
                 (written(next,0)>=width || written(next,width)<width)) return false;
    }
    return false;
}

// Intersect at all control-flow joins. Each block's input can decrease
// only three times, even in a loop. Keep straight-line code allocation-free
// until an exit or a branch, and never assume unmodelled predecessors.
std::map<U32,unsigned> exits(const Image &image,const FunctionCode &code,Iter entry,unsigned width,bool floating=false) {
    const auto fp=floating ? width : 0u;
    std::vector<std::pair<Iter,unsigned>> pending;
    std::map<U32,unsigned> joins,returns,results;
    if (!code.jumps.empty()) return {};
    std::size_t dispatch_budget=code.ops.size()*8+256;
    pending.emplace_back(entry,0);
    while (!pending.empty()) {
        auto [it,bits]=pending.back();
        pending.pop_back();
        for (;;) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (op.incoming) {
                auto [saved,first]=joins.emplace(ip,bits);
                if (!first && saved->second<=bits) break;
                saved->second=bits;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
                auto [saved,first]=returns.emplace(ip,bits);
                if (!first) saved->second=std::min(saved->second,bits);
                break;
            }
            if (op.no_return || terminal_instruction(ins,image.pe.subsystem)) break;
            bits=fp ? floating_written(op,bits,fp) : written(op,bits);
            if (ins.mnemonic==ZYDIS_MNEMONIC_CALL && op.direct) {
                auto call=code.known_calls.find(ip);
                if (!fp && call!=code.known_calls.end()) bits=call->second.result_bits;
                const auto target=*op.direct;
                if (image.project && image.project->typed(target)) {
                    bits=fp ? 0u : image.project->return_width(target);
                } else if (!bits && !op.destination && code.bound && !code.inferred &&
                           (target<code.ops.begin()->first || target>=*code.bound) &&
                           ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                           ins.raw.imm[0].is_relative && near_return(code,it,width,fp)) {
                    auto cached=results.find(target);
                    if (cached==results.end() && results.size()<8)
                        cached=results.emplace(target,call_result_width(image,target,floating)).first;
                    if (cached!=results.end() && (!fp || cached->second==fp)) bits=cached->second;
                }
            }
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!op.direct) {
                    auto table=code.switches.find(ip);
                    if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || table==code.switches.end() ||
                        table->second.possible()) return {};
                    bool complete=true;
                    table->second.each_transfer([&](U32 target,unsigned) {
                        if (!complete || !dispatch_budget) { complete=false; return; }
                        --dispatch_budget;
                        auto next=code.ops.find(target);
                        if (next==code.ops.end() || !next->second.incoming) { complete=false; return; }
                        // A selector or table address can occupy the result
                        // register. Require a new definition inside the case.
                        pending.emplace_back(next,0);
                    });
                    if (!complete) return {};
                    break;
                }
                if (op.destination) {
                    if (!op.destination->incoming) return {};
                    pending.emplace_back(code.ops.find(*op.direct),bits);
                }
                if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) break;
        }
    }
    return returns;
}

// Only a single terminal instruction can be absorbed. In particular, a
// branch landing directly on RET can bypass the preceding result assignment.
bool is_result(const BodyRow &row,const BodyRow &ret,unsigned width,bool adjacent=true) {
    if (row.kind!=Kind::Statement || row.indented!=ret.indented ||
        (adjacent && std::uint64_t(row.rva)+row.op->ins.length!=ret.rva)) return false;
    const auto &op=*row.op;
    if (op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    const auto target=op.ops[0].reg.value;
    if (target!=ZYDIS_REGISTER_RAX && target!=ZYDIS_REGISTER_EAX &&
        target!=ZYDIS_REGISTER_AX && target!=ZYDIS_REGISTER_AL) return false;
    // A 32-bit assignment clears the high half of RAX; smaller ones don't.
    if (op.ops[0].size<width && op.ops[0].size<32) return false;
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_LEA:
        return true;
    case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_SUB:
        return op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==target;
    default:
        return false;
    }
}

bool selectable(const FunctionCode &code,const BodyRow &row,const BodyRow &ret,unsigned width) {
    if (row.kind!=Kind::Select || row.indented!=ret.indented) return false;
    const auto &op=*row.op;
    if (op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=width ||
        ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,op.ops[0].reg.value)!=ZYDIS_REGISTER_RAX ||
        op.ops[0].reg.value==ZYDIS_REGISTER_AH) return false;
    const auto anchor=std::next(code.ops.find(row.rva),row.count-1);
    const auto ip=std::uint64_t(anchor->first)+(op.compare_back ? 0u : anchor->second.ins.length);
    return ip+op.ins.length==ret.rva;
}

bool anchored(const Image &image,const FunctionCode &code,U32 ip) {
    return code.transfers.contains(ip) ||
        (image.project && (!image.project->comment(ip).empty() || !image.project->label(ip).empty()));
}

bool final_update(const Image &image,const FunctionCode &code,const BodyRow &row,const BodyRow &ret,unsigned width) {
    if (row.kind!=Kind::Update || row.indented!=ret.indented || row.count<2 || row.count>3 ||
        (width!=32 && width!=64)) return false;
    const auto reg=width==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX;
    auto at=code.ops.find(row.rva);
    auto pc=std::uint64_t(row.rva);
    for (unsigned n=0;n<row.count;++n,++at) {
        if (at==code.ops.end() || at->first!=pc || anchored(image,code,at->first)) return false;
        const auto &op=at->second;
        if ((n && op.incoming) || !op.ins.operand_count_visible ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=reg) return false;
        pc+=op.ins.length;
        if (n+1==row.count && &op!=row.op) return false;
    }
    return pc==ret.rva;
}

// A pointer load has two instruction addresses. The second read must
// write exactly the requested register. Keep both reads and their widths
// in the returned expression, and leave annotated instructions separate.
bool pointer_result(const Image &image,const FunctionCode &code,const BodyRow &row,
                    const BodyRow &ret,unsigned width) {
    if (row.kind!=Kind::PointerLoad || row.indented!=ret.indented ||
        (width!=32 && width!=64) || anchored(image,code,row.rva)) return false;
    auto at=code.ops.find(row.rva);
    if (at==code.ops.end()) return false;
    const auto &first=at->second;
    const auto next=std::uint64_t(row.rva)+first.ins.length;
    if (++at==code.ops.end() || at->first!=next || &at->second!=row.op ||
        row.op->incoming || anchored(image,code,at->first)) return false;
    const auto &op=*row.op;
    const auto dst=width==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX;
    return next+op.ins.length==ret.rva && first.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
        first.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && first.ops[0].reg.value==ZYDIS_REGISTER_RAX &&
        first.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && first.ops[1].size==64 &&
        op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[0].reg.value==dst && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        op.ops[1].mem.base==ZYDIS_REGISTER_RAX && op.ops[1].size==width;
}

// Grouping an assignment with arithmetic or CMOV must not erase its
// contribution to an exit. Require a full initial write in the group.
// Neither a conditional assignment alone nor a read-modify-write suffices.
bool computed_result(const Image &image,const FunctionCode &code,const BodyRow &row,
                     const BodyRow &ret,unsigned width) {
    if (!code.bound || code.inferred) return false;
    if (row.kind==Kind::PointerLoad) return pointer_result(image,code,row,ret,width);
    if (row.kind==Kind::Select) {
        if ((row.count!=2 && row.count!=3) || row.op->ins.meta.category!=ZYDIS_CATEGORY_CMOV ||
            !selectable(code,row,ret,width) || anchored(image,code,row.rva)) return false;
    } else if (!final_update(image,code,row,ret,width)) return false;
    auto first=code.ops.find(row.rva);
    if (row.kind==Kind::Select && row.count==3) {
        ++first;
        if (anchored(image,code,first->first)) return false;
    }
    const auto &seed=first->second;
    return seed.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && seed.ops[0].size==width &&
           seed.ops[0].reg.value==(width==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX) &&
           written(seed,0)>=width;
}

// A SETcc produces a full-register 0 or 1 only when the other bits
// have been cleared on every incoming path. Keep the zeroing instruction
// if it also supplies either operand or the address of the comparison.
bool zeroed_comparison(const Image &image,const FunctionCode &code,const std::vector<BodyRow> &rows,
                       std::size_t i) {
    if (i<2 || rows[i-1].kind!=Kind::Select || rows[i-1].op->compare_back ||
        rows[i-2].kind!=Kind::Statement ||
        rows[i-2].indented!=rows[i-1].indented || !selectable(code,rows[i-1],rows[i],8)) return false;
    const auto &zero=rows[i-2];
    const auto &op=*zero.op;
    if (std::uint64_t(zero.rva)+op.ins.length!=rows[i-1].rva || op.ins.operand_count_visible!=2 ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (op.ops[0].reg.value!=ZYDIS_REGISTER_EAX && op.ops[0].reg.value!=ZYDIS_REGISTER_RAX) ||
        anchored(image,code,zero.rva) || anchored(image,code,rows[i-1].rva)) return false;
    const auto &src=op.ops[1];
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
        if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || src.imm.value.u) return false;
    } else if ((op.ins.mnemonic!=ZYDIS_MNEMONIC_XOR && op.ins.mnemonic!=ZYDIS_MNEMONIC_SUB) ||
               src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value!=op.ops[0].reg.value ||
               op.live_flags_after) return false;
    const auto &cmp=code.ops.at(rows[i-1].rva);
    if (cmp.incoming || anchored(image,code,rows[i-1].rva+cmp.ins.length)) return false;
    auto accumulator=[](ZydisRegister r) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RAX;
    };
    for (unsigned n=0;n<cmp.ins.operand_count_visible;++n) {
        const auto &v=cmp.ops[n];
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && accumulator(v.reg.value)) return false;
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (accumulator(v.mem.base) || accumulator(v.mem.index))) return false;
    }
    return true;
}

// Locate the final assignment even when the compiler restores the stack
// after computing the result. This does not hide any restores. Walk the
// physical POPs inside a grouped row so a jump to the second POP cannot
// silently skip the assignment.
std::size_t result_boundary(const Image &image,const FunctionCode &code,
                            const std::vector<BodyRow> &rows,std::size_t ret) {
    auto i=ret;
    bool adjusted=false;
    unsigned count=0;
    while (i && !adjusted) {
        const auto &r=rows[i-1];
        if (!r.op || r.indented!=rows[ret].indented) break;
        const auto &op=*r.op;
        if (r.kind==Kind::Stack && op.ins.mnemonic==ZYDIS_MNEMONIC_POP) {
            auto it=code.ops.find(r.rva);
            std::uint64_t ip=r.rva;
            for (unsigned n=0;n<r.count;++n,++it) {
                if (++count>8 || it==code.ops.end() || it->first!=ip || anchored(image,code,it->first)) return 0;
                const auto &pop=it->second;
                if (pop.incoming || pop.ins.mnemonic!=ZYDIS_MNEMONIC_POP || pop.ins.operand_width!=64 ||
                    pop.ins.operand_count_visible!=1 || pop.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    !nonvolatile_gpr(pop.ops[0].reg.value,image.sysv_abi())) return 0;
                ip+=pop.ins.length;
            }
            if (ip!=rows[i].rva) return 0;
        } else if (r.kind==Kind::Statement && op.ins.mnemonic==ZYDIS_MNEMONIC_ADD &&
                   op.ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   op.ops[0].reg.value==ZYDIS_REGISTER_RSP && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto bytes=op.ops[1].imm.value.u;
            if (!bytes || bytes>4096 || bytes%8 || op.incoming || anchored(image,code,r.rva) ||
                std::uint64_t(r.rva)+op.ins.length!=rows[i].rva) return 0;
            adjusted=true;
        } else break;
        --i;
    }
    return i;
}

// A landing pad shared by several return paths has no single preceding
// row. Walk each incoming JMP back to its value, including the physical
// fall-through. A guarded default needs an independent comparison on
// the taken edge. A cycle or missing definition defeats the inference.
struct ExitValues {
    const Image &image;
    const FunctionCode &code;
    std::array<Iter,16> joins;
    unsigned count=0,work=256;
    unsigned widths=8|32|64;
    bool predicate=false,material=false,guarded=false;
    static constexpr auto prefix=ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                                 ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE;

    bool demand(Iter at) {
        if (!at->second.incoming) return true;
        if (count==joins.size() || std::find(joins.begin(),joins.begin()+count,at)!=joins.begin()+count)
            return false;
        joins[count++]=at;
        return true;
    }

    // SETcc writes just AL. Never erase a separately computed high part
    // of RAX. A zero-extended condition already uses the wider proof.
    bool single_byte(Iter at) {
        if (at==code.ops.begin() || at->second.incoming) return false;
        const auto cmp=std::prev(at);
        const auto m=cmp->second.ins.mnemonic;
        if ((m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) || anchored(image,code,cmp->first)) return false;
        for (unsigned left=16;left;--left) {
            if (at->second.incoming) return false;
            if (at==code.ops.begin()) return true;
            const auto pc=at->first;
            const auto &[ip,op]=*--at;
            if (ip+op.ins.length!=pc) return false;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return !op.destination && !op.no_return;
            if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || op.no_return ||
                terminal_instruction(op.ins,image.pe.subsystem)) return false;
            ZydisDecodedOperand storage[ZYDIS_MAX_OPERAND_COUNT];
            const auto args=data_operands(image,ip,op,storage);
            if (!args.data()) return false;
            for (const auto &v:args) if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v.reg.value)==ZYDIS_REGISTER_RAX)
                return false;
        }
        return false;
    }

    bool take(Iter it) {
        const auto &op=it->second;
        if (!op.ins.operand_count_visible || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto reg=op.ops[0].reg.value;
        if (reg!=ZYDIS_REGISTER_AL && reg!=ZYDIS_REGISTER_EAX && reg!=ZYDIS_REGISTER_RAX) return false;
        const auto m=op.ins.mnemonic;
        if (op.ins.meta.category==ZYDIS_CATEGORY_SETCC && reg==ZYDIS_REGISTER_AL && single_byte(it)) {
            widths&=8;
            predicate=true;
        } else if (op.ins.operand_count_visible==2 && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                   op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==reg) {
            if (reg==ZYDIS_REGISTER_AL) widths&=8;
        } else if (m==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                   op.ops[1].imm.value.u<=1) {
            if (reg==ZYDIS_REGISTER_AL) widths&=8;
            else if (op.ops[1].imm.value.u) {
                widths&=8u|op.ops[0].size;
                material=true;
            }
        } else {
            if (reg==ZYDIS_REGISTER_AL || (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA &&
                m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD) ||
                written(op,0)<op.ops[0].size) return false;
            widths&=op.ops[0].size;
            material=true;
        }
        return widths!=0;
    }

    bool trace(Iter at) {
        for (unsigned depth=0;depth<12;++depth) {
            if (!work || at==code.ops.end() || at==code.ops.begin() ||
                anchored(image,code,at->first) || !demand(at)) return false;
            --work;
            const auto next=at--;
            const auto &[ip,op]=*at;
            const auto &ins=op.ins;
            if (op.no_return || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                terminal_instruction(ins,image.pe.subsystem)) return next->second.incoming!=0;
            if (ip+ins.length!=next->first || (ins.attributes&prefix) || anchored(image,code,ip)) return false;
            if (ins.mnemonic==ZYDIS_MNEMONIC_POP && ins.operand_width==64 &&
                ins.operand_count_visible==1 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                nonvolatile_gpr(op.ops[0].reg.value,image.sysv_abi())) continue;
            if (ins.mnemonic==ZYDIS_MNEMONIC_ADD && ins.operand_count_visible==2 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RSP &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.ops[1].imm.value.s>0 &&
                !(op.ops[1].imm.value.u%8)) continue;
            return take(at);
        }
        return false;
    }

    // A default value can flow to the exit over a forward Jcc. The
    // alternate arm is checked separately by trace. Only skip one
    // contiguous comparison, with no other entrance and no dependence
    // on the supposed result (including a base or index register).
    bool trace_guard(Iter edge) {
        const auto &[ip,branch]=*edge;
        if (edge==code.ops.begin() || branch.incoming || !branch.ins.cpu_flags ||
            !branch.ins.cpu_flags->tested || *branch.direct<=std::uint64_t(ip)+branch.ins.length ||
            anchored(image,code,ip)) return false;
        const auto cmp=std::prev(edge);
        const auto &op=cmp->second;
        if (cmp->first+op.ins.length!=ip || op.incoming || (op.ins.attributes&prefix) ||
            (op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && op.ins.mnemonic!=ZYDIS_MNEMONIC_TEST)) return false;
        const auto result=[](ZydisRegister r) {
            return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RAX;
        };
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if ((v.type==ZYDIS_OPERAND_TYPE_REGISTER && result(v.reg.value)) ||
                (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (result(v.mem.base) || result(v.mem.index)))) return false;
        }
        guarded=true;
        return trace(cmp);
    }

    unsigned collect(const FunctionBody &body,unsigned &found) {
        found=0;
        for (const auto &r:body.rows) if (r.op && r.op->ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (r.kind!=Kind::Statement || r.op->ins.operand_width!=64 ||
                r.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || r.op->ins.operand_count_visible ||
                !trace(code.ops.find(r.rva))) return 0;
            ++found;
        }
        if (!count && !predicate) return 0;
        // Index only ordinary jumps, and only if an exit actually
        // has a join. Bound the traversal across all exits together.
        if (count) {
            std::vector<Iter> edges;
            for (auto it=code.ops.begin();it!=code.ops.end();++it) {
                const auto &op=it->second;
                if ((op.ins.mnemonic==ZYDIS_MNEMONIC_JMP || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) &&
                    op.direct && op.destination &&
                    !(op.ins.attributes&prefix) && op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR)
                    edges.push_back(it);
            }
            for (unsigned j=0;j<count;++j) {
                unsigned seen=0;
                for (auto edge:edges) {
                    if (*edge->second.direct!=joins[j]->first) continue;
                    if (!(edge->second.ins.mnemonic==ZYDIS_MNEMONIC_JMP ? trace(edge) : trace_guard(edge))) return 0;
                    ++seen;
                }
                if (seen!=joins[j]->second.incoming) return 0;
            }
        }
        if (predicate) return widths==8 ? 8 : 0;
        if (!material) return 0;
        return (widths&32) ? 32u : (widths&64);
    }
};

// With no declaration we can still show the value in a specific register
// at an exit. Require every normal exit to have its own explicit final
// write of exactly the same width. No tail, alternate RET entry, conditional
// write or hidden argument is used to infer a source-language signature.
unsigned local_candidate(const Image &image,const FunctionCode &code,const FunctionBody &body,unsigned &found) {
    unsigned bits=0;
    bool value=false;
    for (std::size_t i=0;i<body.rows.size();++i) {
        const auto &ret=body.rows[i];
        if (!ret.op || ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET) continue;
        if (!i || ret.kind!=Kind::Statement || ret.op->incoming || ret.op->ins.operand_width!=64 ||
            ret.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ret.op->ins.operand_count_visible ||
            anchored(image,code,ret.rva)) return 0;
        const auto end=result_boundary(image,code,body.rows,i);
        if (!end) return 0;
        const auto &row=body.rows[end-1];
        if (!row.op || !row.op->ins.operand_count_visible) return 0;
        const auto &op=*row.op;
        // An assignment that doubles as a case label is observable on
        // that edge. Only consume an independent, local return suffix.
        if (!code.switches.empty() && (op.incoming || op.non_branch_entry ||
            code.intersects_dispatch(row.rva,std::uint64_t(ret.rva)+ret.op->ins.length))) return 0;
        const bool boolean=zeroed_comparison(image,code,body.rows,end);
        const unsigned size=boolean ? 32 : op.ops[0].size;
        if ((bits && bits!=size) || (size!=32 && size!=64)) return 0;
        const bool computed=computed_result(image,code,row,body.rows[end],size);
        if (!boolean && !computed && (!is_result(row,body.rows[end],size) || written(op,0)<size)) return 0;
        value|=computed || (op.ins.mnemonic!=ZYDIS_MNEMONIC_XOR && op.ins.mnemonic!=ZYDIS_MNEMONIC_SUB);
        bits=size;
        ++found;
    }
    return value ? bits : 0;
}

// A complete XMM0 copy or zero followed by a full-width store is
// evidence for temporary storage. It does not by itself disqualify an
// independently established scalar result. Never delete the vector
// assignments, or infer a type from that result. A scalar use, missing
// store, branch, or another entry before the store defeats the proof.
struct VectorSpills {
    bool pending=false,stored=false,other_read=false;
    std::uint64_t next=0;
    bool observe(const Image &image,U32 ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto kind=ins.meta.category;
        if (pending) {
            if (next!=ip || op.incoming || op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
                kind==ZYDIS_CATEGORY_CALL || kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR ||
                ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) return false;
            // Legacy BLENDV instructions can read the mask implicitly.
            if (ins.operand_count>ins.operand_count_visible) {
                ZydisDecodedOperand storage[ZYDIS_MAX_OPERAND_COUNT];
                const auto all=data_operands(image,ip,op,storage);
                if (!all.data()) return false;
                for (const auto &arg:all.subspan(ins.operand_count_visible))
                    if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(arg.reg.value)==0) return false;
            }
            next+=ins.length;
        }
        const auto *v=op.ops;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &arg=v[i];
            if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            const auto r=arg.reg.value;
            if (r!=ZYDIS_REGISTER_XMM0 && r!=ZYDIS_REGISTER_YMM0 && r!=ZYDIS_REGISTER_ZMM0 &&
                r!=ZYDIS_REGISTER_ST0) continue;
            if (!(arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                if (r==ZYDIS_REGISTER_XMM0 && i==1 && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    v[0].size==128 && xmm_full_copy(ins)) {
                    stored|=pending;
                    pending=false;
                } else other_read=true;
                continue;
            }
            if (pending || other_read || r!=ZYDIS_REGISTER_XMM0 || i || ins.operand_count_visible!=2 ||
                ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
            const bool zero=(m==ZYDIS_MNEMONIC_XORPS || m==ZYDIS_MNEMONIC_XORPD || m==ZYDIS_MNEMONIC_PXOR) &&
                            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==r;
            if (!zero && !(v[1].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1].size==128 && xmm_full_copy(ins)))
                return false;
            pending=true;
            next=std::uint64_t(ip)+ins.length;
            break;
        }
        return true;
    }
};

bool closed_tables(const Image &image,const FunctionCode &code);
unsigned candidate(const Image &image,const FunctionCode &code,const FunctionBody &body) {
    if (!code.jumps.empty() || !code.local_dispatch_closed() || !closed_tables(image,code)) return 0;
    unsigned found=0;
    auto bits=local_candidate(image,code,body,found);
    bool joined=false,guarded=false;
    if (!bits && code.bound && !code.inferred && !body.split_entry && code.switches.empty()) {
        ExitValues values{image,code,{}};
        bits=values.collect(body,found);
        joined=values.count!=0;
        guarded=values.guarded;
    }
    if (!bits || !found || independent_result(code,joined,guarded)) return 0;
    const auto first=code.ops.begin()->first;
    const auto &[last,tail]=*code.ops.rbegin();
    if (!image.contiguous_code(first,std::size_t(last-first)+tail.ins.length) ||
        (!image.sysv_abi() && image.vectorcall_entry(body.split_entry ? body.split_entry : first))) return 0;
    VectorSpills vector;
    for (const auto &[ip,op]:code.ops) {
        const auto kind=op.ins.meta.category;
        // A vector, floating-point or implicit paired result can coexist
        // with a final scalar write. Keep the original assignments.
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO ||
            m==ZYDIS_MNEMONIC_MUL || m==ZYDIS_MNEMONIC_DIV || m==ZYDIS_MNEMONIC_IDIV ||
            (m==ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible==1)) return 0;
        if (!vector.observe(image,ip,op)) return 0;
        if (kind==ZYDIS_CATEGORY_RET) {
            if (!found) return 0;
            --found;
        } else if ((kind==ZYDIS_CATEGORY_CALL && op.destination) ||
                   ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) && !op.destination &&
                    !code.switches.contains(ip)))
            return 0;
    }
    if (vector.pending || (vector.stored && (vector.other_read || !code.bound || code.inferred))) return 0;
    return found ? 0 : bits;
}
} // namespace

void identify_results(const Image &image,const FunctionCode &code,FunctionBody &body,std::uint32_t entry) {
    const auto *types=code.automatic_types ? code.automatic_types.get() : image.project.get();
    // A display window may contain the entry and one local RET, yet omit
    // later exits or predecessors. It cannot prove the function result.
    if (code.windowed || code.fragment || code.overlap || !code.partial.empty() || code.ops.empty()) return;
    auto start=code.ops.begin();
    if (start->first!=entry) {
        if (!body.split_entry) return;
        start=code.ops.find(entry);
        if (start==code.ops.end()) return;
    }
    const bool declared=types && types->typed(entry) &&
                        !(code.automatic_types && code.return_hint.floating_bits());
    if (const auto fp=code.return_hint.floating_bits();fp && !declared) {
        for (const auto &[ip,op]:code.ops)
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.destination) return;
        const auto available=exits(image,code,start,fp,true);
        for (auto &row:body.rows) {
            if (row.kind!=Kind::Statement || row.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
                row.op->ins.operand_width!=64 || row.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                row.op->ins.operand_count_visible) continue;
            const auto found=available.find(row.rva);
            if (found==available.end() || found->second!=fp) continue;
            row.kind=Kind::FloatReturn;
            body.prefer_assembly=false;
        }
        return;
    }
    const bool typed=declared || code.return_hint.known();
    const auto width=declared ? types->return_width(entry) : typed ? code.return_hint.gpr_bits() :
                     candidate(image,code,body);
    if (width!=8 && width!=16 && width!=32 && width!=64) return;
    if (typed) {
        for (const auto &[ip,op]:code.ops)
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.destination) return;
    } else body.candidate_bits=static_cast<std::uint8_t>(width);
    const auto available=typed ? exits(image,code,start,width) : std::map<U32,unsigned>{};
    bool erased=false;
    auto &rows=body.rows;
    for (std::size_t i=0;i<rows.size();++i) {
        auto &ret=rows[i];
        if (ret.kind!=Kind::Statement || ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
            ret.op->ins.operand_width!=64 || ret.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            ret.op->ins.operand_count_visible) continue;
        const auto known=available.find(ret.rva);
        if (typed && (known==available.end() || known->second<width)) continue;
        const bool local=i && !ret.op->incoming && !anchored(image,code,ret.rva);
        const bool boolean=local && zeroed_comparison(image,code,rows,i);
        const bool combine=local &&
            (boolean || is_result(rows[i-1],ret,width) || selectable(code,rows[i-1],ret,width) ||
             pointer_result(image,code,rows[i-1],ret,width) ||
             (typed ? final_update(image,code,rows[i-1],ret,width) :
                      computed_result(image,code,rows[i-1],ret,width)));
        auto &at=combine ? rows[i-1] : ret;
        if (at.kind!=Kind::Select && at.kind!=Kind::Update && at.kind!=Kind::PointerLoad) at.kind=Kind::ReturnValue;
        at.result_bits=static_cast<std::uint8_t>(width);
        if (boolean) {
            at.rva=rows[i-2].rva;
            at.count=2;
            rows[i-2].count=0;
        }
        if (combine) {
            ret.count=0;
            erased=true;
        }
    }
    if (erased) std::erase_if(rows,[](const BodyRow &row){return !row.count;});
}

namespace {
bool restore_op(const FunctionOp &op) {
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_POP) return true;
    // Only already-hidden frame loads qualify. Never cross a parameter
    // copy or the store that opened a register's lifetime.
    return (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVAPS || m==ZYDIS_MNEMONIC_MOVAPD ||
            m==ZYDIS_MNEMONIC_MOVDQA) && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY;
}
// The frame pass has already proved and hidden these restores. Check
// adjacency again in machine order, so even a jump into the middle of
// a restore sequence cannot borrow the fall-through result.
bool restores(const FunctionCode &code,std::span<const U32> hidden,std::uint64_t first,U32 ret,bool shared=false) {
    if (first>=ret) return false;
    auto next=first;
    auto it=code.ops.find(static_cast<U32>(first));
    for (;next<ret;++it) {
        if (it==code.ops.end() || it->first!=next || (it->second.incoming && !(shared && next==first)) ||
            !std::binary_search(hidden.begin(),hidden.end(),it->first)) return false;
        const auto &op=it->second;
        if (!restore_op(op)) return false;
        next+=op.ins.length;
    }
    return next==ret;
}

// A compact result can already include both its assignment and a proven
// epilogue. Reuse that row for a conditional return only for a pure value.
// An LEA uses the original instruction address, with no memory read.
// Keep actual loads and uses of the stack pointer in place.
bool simple_return(const BodyRow &row) {
    if (!row.result_bits || row.count!=1 || row.compact_count!=1 ||
        (row.kind!=Kind::ReturnValue && row.kind!=Kind::Statement)) return false;
    const auto &op=*row.op;
    if (op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    const auto &src=op.ops[1];
    const auto stack=[](ZydisRegister reg) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg)==ZYDIS_REGISTER_RSP;
    };
    const auto m=op.ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_LEA)
        return src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.type==ZYDIS_MEMOP_TYPE_AGEN &&
               !stack(src.mem.base) && !stack(src.mem.index);
    if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVSX ||
        m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSXD)
        return src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
               (src.type==ZYDIS_OPERAND_TYPE_REGISTER && !stack(src.reg.value));
    return (op.ins.mnemonic==ZYDIS_MNEMONIC_XOR || op.ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
           src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==op.ops[0].reg.value;
}

// A fallback can set a status register even when the other paths give no
// evidence for a return type. Keep both the write (including its width)
// and RET. Limit duplication to short literals and plain register copies.
bool fallback_write(const FunctionOp &op,ZydisRegister forwarded=ZYDIS_REGISTER_NONE) {
    if (op.names || op.object_inputs[1] || op.live_flags_after || op.ins.operand_count_visible!=2 ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
    const auto dst=op.ops[0].reg.value;
    if (forwarded==ZYDIS_REGISTER_NONE) {
        if (dst!=ZYDIS_REGISTER_EAX && dst!=ZYDIS_REGISTER_RAX) return false;
    } else if ((op.ops[0].size!=32 && op.ops[0].size!=64) ||
               ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,dst)!=
               ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,forwarded) ||
               dst==ZYDIS_REGISTER_RSP || dst==ZYDIS_REGISTER_ESP) return false;
    const auto &src=op.ops[1];
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
        if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            return src.imm.value.u<1000 || (src.imm.is_signed && src.imm.value.s<0 && src.imm.value.s>-1000);
        return src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==op.ops[0].size &&
               src.reg.value!=op.ops[0].reg.value &&
               ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,src.reg.value)!=ZYDIS_REGISTER_RSP;
    }
    return (op.ins.mnemonic==ZYDIS_MNEMONIC_XOR || op.ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
           src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==op.ops[0].reg.value;
}

// A private literal in a volatile register may be copied to (E)AX
// immediately before RET. Fold only a value represented identically at
// all three widths. The original register writes remain in decompile.
bool literal_copy(const Image &image,const BodyRow &write,const BodyRow &result) {
    if (!write.op || write.kind!=Kind::Statement || write.saved_input || write.count!=1 ||
        write.compact_count!=1 || write.op->non_branch_entry || write.compact_exit() || write.indented!=result.indented ||
        std::uint64_t(write.rva)+write.op->ins.length!=result.rva || result.count!=1 ||
        result.compact_count!=1 || result.saved_input || result.bare_exit ||
        (result.kind!=Kind::ReturnValue && result.kind!=Kind::Statement)) return false;
    const auto &move=*result.op;
    if (move.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || move.ins.operand_count_visible!=2 ||
        move.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || move.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (move.ops[0].reg.value!=ZYDIS_REGISTER_RAX && move.ops[0].reg.value!=ZYDIS_REGISTER_EAX) ||
        move.incoming || move.non_branch_entry || move.names || move.object_inputs[1]) return false;
    const auto src=move.ops[1].reg.value;
    const auto reg=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,src);
    // RDX can carry the second half of a SysV integer return.
    if (reg==ZYDIS_REGISTER_RAX || nonvolatile_gpr(reg,image.sysv_abi()) ||
        (image.sysv_abi() && reg==ZYDIS_REGISTER_RDX) || !fallback_write(*write.op,src)) return false;
    if (write.op->ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return true;
    const auto &value=write.op->ops[1];
    return value.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && value.imm.value.u<1000;
}

void compact_literals(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (!code.bound || code.inferred || code.windowed || image.project || !code.local_dispatch_closed() ||
        !code.transfers.empty() || code.fragment || code.overlap || !code.partial.empty()) return;
    auto &index=body.compact_rows;
    const auto n=index.empty() ? body.rows.size() : index.size();
    auto id=[&](std::size_t i){return index.empty() ? i : index[i];};
    std::size_t kept=0;
    for (std::size_t i=0;i<n;++i) {
        const auto current=id(i);
        const auto &r=body.rows[current];
        if (kept && r.result_bits>=32 && r.op && literal_copy(image,body.rows[id(kept-1)],r) &&
            (code.switches.empty() || (!body.rows[id(kept-1)].op->incoming &&
             !code.intersects_dispatch(body.rows[id(kept-1)].rva,std::uint64_t(r.rva)+r.op->ins.length)))) {
            if (index.empty()) {
                index.resize(n);
                for (std::size_t j=0;j<n;++j) index[j]=j;
            }
            body.rows[index[kept-1]].result_bits=r.result_bits;
            continue;
        }
        if (!index.empty()) index[kept]=current;
        ++kept;
    }
    if (!index.empty()) index.resize(kept);
}

// The first pass accounts for all branches *past* the assignment. A
// second pass can now follow its fall-through across that exact join.
// No other entry, even one instruction farther into the restores, is OK.
bool fallback_exit(const Image &image,const FunctionCode &code,std::span<const U32> hidden,
                   std::span<const U32> shared,const BodyRow &write,const BodyRow &ret) {
    if (image.project || !code.bound || code.inferred ||
        code.windowed || write.kind!=Kind::Statement || write.result_bits || write.compact_count!=1 ||
        write.count!=1 || !fallback_write(*write.op) || ret.kind!=Kind::Statement || ret.result_bits ||
        ret.indented!=write.indented || ret.compact_count!=1 || anchored(image,code,ret.rva)) return false;
    const auto first=std::uint64_t(write.rva)+write.op->ins.length;
    if (first>ret.rva) return false;
    if (ret.bare_exit)
        return first==ret.rva && !ret.op->incoming && ret.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP;
    if (ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET || ret.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        ret.op->ins.operand_width!=64 || ret.op->ins.operand_count_visible) return false;
    const bool joined=std::binary_search(shared.begin(),shared.end(),static_cast<U32>(first));
    if (first==ret.rva) return !ret.op->incoming || joined;
    return !ret.op->incoming && restores(code,hidden,first,ret.rva,joined);
}

void set_exit(BodyRow &site,const BodyRow &result,U32 action) {
    site.result_bits=result.result_bits;
    // 'ret' describes only the machine transfer. Do not infer a void
    // result or discard a write on an untyped path.
    site.bare_exit=!result.result_bits;
    if (action) {
        site.inline_action=action;
        if (result.saved_input) site.saved_input=true;
    }
}

// A branch may replace a jump to RET only when *every* incoming edge at
// the label is represented by an ordinary visible transfer. A merged
// short-circuit predicate contributes one edge per physical comparison.
void share_results(const Image &image,const FunctionCode &code,FunctionBody &body,
                   std::span<const U32> hidden,bool value,std::vector<U32> &shared) {
    auto &rows=body.rows;
    auto &index=body.compact_rows;
    const auto size=index.empty() ? rows.size() : index.size();
    const auto at=[&](std::size_t i){return index.empty() ? i : index[i];};
    const bool structured=code.bound && !code.inferred && !code.windowed && !image.project;
    struct Exit {
        std::size_t marker;
        unsigned expected,seen=0;
        bool fall,separate,keep_label=false,late=false;
        std::vector<BodyRow*> branches;
    };
    std::map<U32,Exit> targets;
    for (std::size_t i=1;i<size;++i) {
        const auto &ret=rows[at(i)],&label=rows[at(i-1)];
        if ((ret.kind!=Kind::ReturnValue && ret.kind!=Kind::Statement) ||
            label.kind!=Kind::Text || label.text!="L"+hex_rva(label.rva)+":" ||
            label.rva>ret.rva || label.indented!=ret.indented || anchored(image,code,ret.rva) ||
            anchored(image,code,label.rva)) continue;
        bool separate=false;
        if (ret.op->ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (value || ret.op->ins.operand_width!=64 || ret.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                ret.op->ins.operand_count_visible) continue;
        } else {
            if (!value || label.rva!=ret.rva) continue;
            separate=i+1<size && fallback_exit(image,code,hidden,shared,ret,rows[at(i+1)]);
            if (!separate && !simple_return(ret)) continue;
        }
        const auto start=code.ops.find(label.rva);
        if (start==code.ops.end() || start==code.ops.begin() || !start->second.incoming ||
            start->second.non_branch_entry || start->second.hide_label || start->second.loop_head ||
            (!structured && start->second.guard_end)) continue;
        if (label.rva<ret.rva && (ret.op->incoming || !restores(code,hidden,label.rva,ret.rva,true))) continue;
        const auto &[ip,prev]=*std::prev(start);
        const bool contiguous=std::uint64_t(ip)+prev.ins.length==label.rva;
        // Leave a loop exit to the rotated-loop pass. It may use break.
        if (!value && !ret.result_bits && contiguous && prev.ins.meta.category==ZYDIS_CATEGORY_COND_BR &&
            prev.direct && *prev.direct<ip) continue;
        if (contiguous && restore_op(prev) && std::binary_search(hidden.begin(),hidden.end(),ip)) continue;
        const bool fall=contiguous && !prev.no_return &&
            prev.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && !terminal_instruction(prev.ins,image.pe.subsystem);
        // A switch arm can end in a jump over alignment padding to the
        // next decoded instruction. It already falls through in the view.
        const bool next_jump=!code.switches.empty() && prev.folded && prev.ins.mnemonic==ZYDIS_MNEMONIC_JMP &&
            !prev.ins.raw.prefix_count && prev.ins.raw.imm[0].is_relative && prev.direct==label.rva &&
            prev.destination==&start->second && !anchored(image,code,ip);
        targets.emplace(label.rva,Exit{i-1,start->second.incoming,unsigned(next_jump),fall||next_jump,separate,false,false,{}});
    }
    if (targets.empty()) return;
    // Each table slot contributes an incoming edge, including aliases.
    // A default is already counted through its conditional instruction.
    // A shared exit can still replace ordinary branches to such a block,
    // but its original label and instructions must remain at the entry.
    for (const auto &[ip,table]:code.switches) {
        table.each_transfer([&](U32 target,unsigned count) {
            auto found=targets.find(target);
            if (found==targets.end()) return;
            found->second.seen+=count;
            found->second.keep_label=true;
        });
        if (table.otherwise) {
            auto found=targets.find(*table.otherwise);
            if (found!=targets.end()) found->second.keep_label=true;
        }
    }
    for (std::size_t i=0;i<size;++i) {
        auto &row=rows[at(i)];
        if (!row.op || !row.op->direct || !row.op->destination ||
            row.compact_count!=1 || row.op->loop_latch || row.compact_exit() || row.has_action()) continue;
        const auto found=targets.find(*row.op->direct);
        if (found==targets.end()) continue;
        const bool jump=row.kind==Kind::Statement && row.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP;
        if (jump && (row.count!=1 || row.op->non_branch_entry || row.op->ins.raw.prefix_count ||
                     !row.op->ins.raw.imm[0].is_relative)) continue;
        if (!jump && !row.conditional()) continue;
        // The false arm of an enclosing guard already falls through to
        // this exit. Count that edge but never inline its action
        // on the inverted condition or delete the original exit.
        const bool guard=row.op->guard || row.region==RegionForm::If || row.region==RegionForm::While;
        if (guard) {
            if (!structured || jump || i>=found->second.marker || row.rva>=found->first) continue;
        } else if (row.region!=RegionForm::None || row.op->inline_guard) continue;
        if (value && row.kind==Kind::ShortAssembly) continue;
        auto it=code.ops.find(row.rva);
        unsigned left=row.branch_lookahead()+1;
        while (it!=code.ops.end() && left && !anchored(image,code,it->first)) {
            if (&it->second==row.op) {
                auto &exit=found->second;
                // A direct JMP has no predicate, so the complete action
                // replaces it. Keep prefixed and annotated jumps intact.
                // Preserve the bounds check leading to the table default.
                auto table=code.switches.lower_bound(it->first);
                if (guard || (table!=code.switches.end() && table->second.proof_start<=it->first &&
                              table->second.otherwise==row.op->direct)) exit.fall=true;
                // Keep repeated status checks available to short-circuit
                // grouping when the switch shares an untyped fallback.
                else if (exit.separate && !jump && !code.switches.empty()) exit.keep_label=exit.late=true;
                else if (value && jump && (!code.bound || code.inferred || code.windowed ||
                         (image.project && image.project->has_comments())))
                    exit.keep_label=true;
                else exit.branches.push_back(&row);
                exit.seen+=row.op->branch_edges();
                break;
            }
            --left;
            ++it;
        }
    }
    std::vector<std::size_t> skip;
    for (const auto &[ip,exit]:targets) {
        if (exit.seen!=exit.expected || (exit.branches.empty() && !exit.late)) {
            // Keep a proven terminal pair available to the final graph
            // layout. With no sites here it cannot inline an early edge.
            if (exit.separate && structured && code.switches.empty())
                body.cleanups.push_back({at(exit.marker),at(exit.marker+1),at(exit.marker+2),true,true,{}});
            continue;
        }
        const auto &ret=rows[at(exit.marker+1)];
        const auto action=at(exit.marker+1);
        if (value && action>=UINT32_MAX) continue;
        // Replacing a JMP after a latch can prevent rotation of the loop.
        // Compare the two layouts before committing those exits.
        const bool loop=value && structured && code.back_edge &&
            std::any_of(exit.branches.begin(),exit.branches.end(),[](const auto *r) {
                return r->op->ins.mnemonic==ZYDIS_MNEMONIC_JMP;
            });
        if (exit.separate || loop) {
            auto &pending=body.cleanups.emplace_back(FunctionBody::Cleanup{
                at(exit.marker),action,exit.separate ? at(exit.marker+2) : action,exit.fall,exit.keep_label,{}});
            for (auto branch:exit.branches) pending.sites.push_back(branch-rows.data());
            continue;
        }
        for (auto branch:exit.branches) set_exit(*branch,ret,value ? static_cast<U32>(action+1) : 0u);
        if (exit.keep_label) continue;
        skip.push_back(at(exit.marker));
        bool keep=exit.fall;
        if (keep && !value && exit.marker && ret.result_bits) {
            auto &prior=rows[at(exit.marker-1)];
            if (prior.compact_count==1 && is_result(prior,ret,ret.result_bits,false) &&
                std::uint64_t(prior.rva)+prior.op->ins.length==ip && !anchored(image,code,prior.rva)) {
                prior.result_bits=ret.result_bits;
                keep=false;
            }
        }
        if (!keep) skip.push_back(at(exit.marker+1));
        else if (!value && !ret.result_bits) shared.push_back(ip);
    }
    if (skip.empty()) return;
    std::sort(skip.begin(),skip.end());
    if (index.empty()) for (std::size_t i=0;i<size;++i) index.push_back(i);
    std::erase_if(index,[&](std::size_t i){return std::binary_search(skip.begin(),skip.end(),i);});
}
void trim_jumps(const Image &image,const FunctionCode &code,FunctionBody &body);

bool closed_tables(const Image &image,const FunctionCode &code) {
    if (code.switches.empty()) return true;
    if (image.project || !code.bound || code.windowed || code.inferred || code.fragment || code.overlap ||
        !code.partial.empty()) return false;
    std::size_t budget=code.ops.size()*8+256;
    for (const auto &[ip,table]:code.switches) {
        const auto jump=code.ops.find(ip);
        if (jump==code.ops.end() || jump->second.direct || jump->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
            table.possible() || table.targets.empty()) return false;
        bool complete=true;
        table.each_transfer([&](U32 target,unsigned count) {
            if (!complete || !budget) { complete=false; return; }
            --budget;
            const auto entry=code.ops.find(target);
            if (entry==code.ops.end() || entry->second.incoming<count) complete=false;
        });
        if (!complete) return false;
    }
    return true;
}
} // namespace

// Compact-only. Keep the assignment's RVA and the unmodified rows for
// decompile. Only a result previously proven by identify_results qualifies.
void compact_results(const Image &image,const FunctionCode &code,FunctionBody &body,
                     std::span<const U32> hidden) {
    const bool share=code.has_targets && code.jumps.empty() && closed_tables(image,code);
    if (!share && hidden.empty()) return;
    auto &index=body.compact_rows;
    // Resolve physical returns before examining their incoming edges.
    // Only the frame pass can authorize crossing a restore sequence.
    std::size_t count=0;
    for (auto current:index) {
        const auto &ret=body.rows[current];
        if (count && ret.kind==Kind::ReturnValue && ret.op->ins.mnemonic==ZYDIS_MNEMONIC_RET &&
            !ret.op->incoming && !anchored(image,code,ret.rva)) {
            auto &row=body.rows[index[count-1]];
            if (row.compact_count==1 && is_result(row,ret,ret.result_bits,false) &&
                !anchored(image,code,row.rva) &&
                restores(code,hidden,std::uint64_t(row.rva)+row.op->ins.length,ret.rva)) {
                row.result_bits=ret.result_bits;
                continue;
            }
        }
        index[count++]=current;
    }
    index.resize(count);
    if (share) {
        // Resolve branches to the common restore first. The assignment
        // at the end of the fallback then has its own verified exit.
        std::vector<U32> shared;
        compact_literals(image,code,body);
        share_results(image,code,body,hidden,false,shared);
        trim_jumps(image,code,body);
        share_results(image,code,body,hidden,true,shared);
    }
    trim_jumps(image,code,body);
    if (!share || hidden.empty() || code.switches.empty()) return;
    // A case can enter the first restore directly. Keep its compact RET
    // at that address, so the case label and the action still agree.
    // The full view continues to show the original restores and RET.
    for (std::size_t i=1;i<index.size();++i) {
        const auto &label=body.rows[index[i-1]],&ret=body.rows[index[i]];
        if (index[i-1]+1>=index[i] || label.kind!=Kind::Text || label.text!="L"+hex_rva(label.rva)+":" ||
            ret.kind!=Kind::Statement || ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET || ret.result_bits ||
            ret.op->incoming || anchored(image,code,ret.rva) ||
            !restores(code,hidden,label.rva,ret.rva,true)) continue;
        auto &restore=body.rows[index[i-1]+1];
        if (restore.rva!=label.rva || !restore.op || restore.indented!=ret.indented ||
            (restore.kind!=Kind::Stack && restore.kind!=Kind::Statement)) continue;
        restore.bare_exit=true;
        index[i]=index[i-1]+1;
    }
}

namespace {
void trim_jumps(const Image &image,const FunctionCode &code,FunctionBody &body) {
    auto &index=body.compact_rows;
    if (!index.empty()) body.has_short_assembly=false;
    std::size_t count=0;
    for (auto current:index) {
        const auto &ret=body.rows[current];
        // Sharing a detached failure return can leave a jump directly
        // to the next visible row. Remove the pair only if the jump
        // owns that label and neither address carries an annotation.
        if (count && ret.kind==Kind::Text && ret.text.starts_with('L') && ret.text.ends_with(':') &&
            index[count-1]+1<current) {
            const auto &prior=body.rows[index[count-1]];
            const bool signature=prior.rva==code.ops.begin()->first && image.project &&
                image.project->return_width(prior.rva) && image.project->comment(prior.rva).empty() &&
                !code.transfers.contains(prior.rva);
            if (prior.kind==Kind::Statement && prior.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP &&
                !prior.op->ins.raw.prefix_count && prior.op->ins.raw.imm[0].is_relative &&
                prior.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR && prior.op->direct==ret.rva &&
                prior.op->destination && prior.op->destination->incoming==1 && !prior.op->incoming &&
                prior.indented==ret.indented && !prior.compact_exit() && prior.compact_count==1 &&
                (signature || !anchored(image,code,prior.rva)) && !anchored(image,code,ret.rva)) {
                --count;
                continue;
            }
        }
        const bool jump=ret.kind==Kind::Statement && ret.result_bits &&
                        ret.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP && !ret.inline_action;
        if (count && jump && !ret.op->incoming && !anchored(image,code,ret.rva)) {
            auto &row=body.rows[index[count-1]];
            if (row.compact_count==1 && is_result(row,ret,ret.result_bits) && !anchored(image,code,row.rva)) {
                row.result_bits=ret.result_bits;
                continue;
            }
        }
        body.has_short_assembly|=ret.short_assembly();
        index[count++]=current;
    }
    index.resize(count);
}
} // namespace

// Keep the exact register write explicit when no return type is known.
std::string status_return(const BodyRow &write,ZydisRegister forwarded) {
    if (!write.op || !fallback_write(*write.op,forwarded)) return {};
    const auto &op=*write.op;
    std::string value="0";
    if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
        const auto &src=op.ops[1];
        value=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? ZydisRegisterGetString(src.reg.value) :
              std::to_string(src.imm.value.s);
    }
    return std::string("ret [")+ZydisRegisterGetString(op.ops[0].reg.value)+"="+value+"]";
}

void inline_cleanups(const Image &image,const FunctionCode &code,FunctionBody &body,
                     std::span<const FunctionBody::Cleanup> cleanups) {
    std::vector<std::size_t> skip;
    for (const auto &exit:cleanups) {
        if (exit.sites.empty()) continue;
        auto action=exit.write;
        const auto &write=body.rows[action];
        if (action!=exit.ret) {
            // A single result row already has its own width-aware renderer.
            // For a separate write, show both operations explicitly.
            action=body.rows.size()+body.alternatives.size();
            if (action>=UINT32_MAX) continue;
            body.alternatives.push_back({.rva=write.rva,.kind=Kind::Text,.saved_input=write.saved_input,.op=nullptr,
                .text=status_return(write)});
        }
        for (auto site:exit.sites) set_exit(body.rows[site],write,static_cast<U32>(action+1));
        if (exit.keep_label) continue;
        skip.push_back(exit.label);
        if (!exit.fall) {
            if (exit.write!=exit.ret) skip.push_back(exit.write);
            skip.push_back(exit.ret);
        }
    }
    if (body.compact_rows.empty())
        for (std::size_t i=0;i<body.rows.size();++i) body.compact_rows.push_back(i);
    if (skip.empty()) return;
    std::sort(skip.begin(),skip.end());
    std::erase_if(body.compact_rows,[&](std::size_t i){return std::binary_search(skip.begin(),skip.end(),i);});
    trim_jumps(image,code,body);
}
} // namespace dfa::native
