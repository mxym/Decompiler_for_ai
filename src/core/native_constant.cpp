#include "native_conditions.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include "native_field_index.hpp"
#include "native_local.hpp"
#include "native_value_bits.hpp"
#include "native_xref_decode.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <bit>

namespace dfa::native {
namespace {
using Iter=decltype(FunctionCode::ops)::const_iterator;
using U64=std::uint64_t;
using Value=fixed_width::Facts;
using Reg=ZydisRegister;
using Ins=ZydisDecodedInstruction;

using fixed_width::literal_barrier;
using fixed_width::byte_shift;

using fixed_width::Bound;

bool exceptional_entry(const Image &image,const FunctionCode &code,std::uint32_t ip) {
    if (!code.cfg_eh) return false;
    const auto &cfg=function_cfg(image,code);
    const auto block=cfg.block_at(ip);
    return block==FunctionCFG::absent || (cfg.external(block) && cfg.instructions[cfg.blocks[block].first].ip==ip);
}

// Demand-driven variant of the width-limited integer folding used by
// Ghidra's OpBehavior. Work back from an actual address, within one
// bounded slice. Every operand and branch shares the same work budget.
// No expression tree, memory reads, provisional loop values or new pass.
struct Constants {
    const Image &image;
    const FunctionCode &code;
    Iter begin;
    bool straight_line,index=false;
    unsigned remaining=16,probes=32,guard_work=64;
    Constants(const Image &img,const FunctionCode &function,bool local=false)
        : image(img),code(function),begin(function.ops.begin()),straight_line(local) {}
    bool separate_entry(Iter it) const {
        if (it->second.non_branch_entry || it->second.indirect_entry || it->second.remote_label) return true;
        return exceptional_entry(image,code,it->first);
    }

    // The tested value can cease to be live before a field access.
    // Exclude an impossible predecessor before looking up a definition
    // on that path. A fresh label prevents reasoning past that entry.
    std::optional<bool> known_guard(Iter at) {
        if (!index || !guard_work || at->second.names) return {};
        auto first=at;
        while (first!=begin) {
            const auto &current=first->second;
            if (current.incoming || separate_entry(first)) break;
            if (!guard_work) return {};
            --guard_work;
            const auto p=std::prev(first);
            const auto &op=p->second;
            if (p->first+op.ins.length!=first->first || op.names || op.no_return) break;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                if (!op.direct || *op.direct==first->first || !op.destination) break;
            } else if (literal_barrier(op.ins,image.pe.subsystem)) break;
            first=p;
        }
        fixed_width::EdgeConstraints proof;
        for (;first!=at;++first) {
            if (!guard_work) return {};
            --guard_work;
            const auto &op=first->second;
            if (!proof.step(op.ins,op.ops)) return {};
        }
        return proof.forced(at->second.ins);
    }
    bool dead_fallthrough(Iter join) {
        for (auto it=join;it!=begin && guard_work && index;) {
            --guard_work;
            const auto next=it->first;
            const auto &op=(--it)->second;
            if (it->first+op.ins.length!=next || op.no_return) break;
            if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR)
                return op.direct && *op.direct!=next && op.destination && known_guard(it)==true;
            if (op.incoming || separate_entry(it) ||
                literal_barrier(op.ins,image.pe.subsystem)) break;
        }
        return false;
    }

    // Only cross straight-line flag-preserving instructions. A second
    // entry between CMP and Jcc may bring entirely different flags.
    Iter comparison(Iter stop,Reg r) {
        auto it=stop;
        for (unsigned n=0;n<5 && it!=begin && probes;++n) {
            const auto &[next,use]=*it;
            if (use.incoming || separate_entry(it)) break;
            --probes;
            const auto &[pc,op]=*--it;
            const auto &ins=op.ins;
            if (pc+ins.length!=next || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (ins.operand_count_visible!=2) break;
            if (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST) return it;
            if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_LEA &&
                ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX && ins.mnemonic!=ZYDIS_MNEMONIC_MOVSX &&
                ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) break;
            const auto &dst=op.ops[0];
            if (dst.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(dst.reg.value)==gpr_number(r)) break;
        }
        return stop;
    }

    Value edge(Iter it,Reg r,bool taken,const Bound *pending) {
        const auto &branch=it->second;
        const auto &ins=branch.ins;
        if (!remaining || !branch.direct || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
        --remaining;
        if (ins.mnemonic==ZYDIS_MNEMONIC_JMP && taken && ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR)
            return before(it,r,pending);
        // Only ordinary Jcc. LOOP also modifies the count register.
        if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR ||
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return {};
        if (const auto known=known_guard(it);known && *known!=taken) return Value::bottom();
        unsigned cc=(ins.opcode&15)^!taken;
        if (cc<2 || cc==10 || cc==11) return before(it,r,pending);
        const auto at=comparison(it,r);
        if (at==it) return before(it,r,pending);
        const auto &cmp=at->second;
        bool bit_test=cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST;
        if (bit_test) {
            // TEST clears CF and OF. Below is impossible, above-or-
            // equal is unconstrained. The remaining unsigned orders
            // reduce to a zero check and JL/JGE to the sign bit.
            if (cc==2) return Value::bottom();
            if (cc==3) return before(it,r,pending);
            if (cc==6 || cc==7) cc-=2;
            if (cc==12 || cc==13) cc-=4;
        } else if (cc==8 || cc==9) return before(it,r,pending);
        const auto matches=[&](const auto &arg) {
            return arg.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(arg.reg.value)==gpr_number(r);
        };
        const bool reversed=!matches(cmp.ops[0]);
        if (reversed && !matches(cmp.ops[1])) return before(it,r,pending);
        const auto &arg=cmp.ops[reversed],&other=cmp.ops[!reversed];
        const unsigned width=arg.size,shift=byte_shift(arg.reg.value);
        const auto mask=fixed_width::low(width);
        U64 rhs;
        std::optional<Value> prior;
        if (other.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) rhs=other.imm.value.u&mask;
        else if (other.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (other.reg.value==arg.reg.value) {
                if (!bit_test) {
                    if (Bound(cc,width,shift,0,nullptr).apply(Value::exact(0)).is_bottom())
                        return Value::bottom();
                    return before(it,r,pending);
                }
                rhs=mask;
            } else {
                // Find our definition first. Tracing an unrelated register
                // can exhaust the budget before a nearby literal is seen.
                prior=before(at,r,pending);
                if (prior->is_bottom() || !remaining) return *prior;
                const auto v=before(at,other.reg.value).slice(width,byte_shift(other.reg.value));
                if (!v.full()) return *prior;
                rhs=v.value;
            }
        } else return before(it,r,pending);
        if (reversed && !bit_test) {
            if (cc>=12) cc^=3;
            else if (cc!=4 && cc!=5) cc^=5;
        }
        if (bit_test && (cc==8 || cc==9)) {
            rhs&=U64{1}<<(width-1);
            cc=cc==8 ? 5 : 4;
        }
        if (bit_test && cc>=14) {
            if (rhs!=mask) return prior ? *prior : before(it,r,pending);
            bit_test=false;
            rhs=0;
        }
        const Bound bound(cc,width,shift,rhs,pending,bit_test);
        const auto v=prior ? *prior : before(at,r,&bound);
        return bound.apply(v);
    }

    // Follow the CFG edges in descending source order. Physical branch
    // and fallthrough edges to the same address have distinct guards,
    // even though there is just one parent in the CSR. Calls, recovered
    // indirect edges and back edges cannot prove a local literal here.
    Value join(Iter it,Reg r,const Bound *pending) {
        auto need=it->second.incoming;
        if (need>remaining || !probes) return {};
        const auto &cfg=function_cfg(image,code);
        const auto index=cfg.index_at(it->first);
        if (!index || index==FunctionCFG::absent) return {};
        const auto block=cfg.owner[index];
        if (cfg.blocks[block].first!=index || cfg.external(block)) return {};
        std::optional<Value> common;
        if (cfg.blocks[cfg.owner[index-1]].fall==block) {
            common=dead_fallthrough(it) ? Value::bottom() : before(it,r,pending,true);
            if (common->is_top()) return {};
        }
        const auto parents=cfg.predecessors(block);
        for (auto p=parents.rbegin();p!=parents.rend();++p) {
            const auto &b=cfg.blocks[*p];
            if (b.taken!=block) {
                if (b.fall==block) continue;
                return {};
            }
            if (!need || !probes || !remaining || b.last>=index) return {};
            --probes;
            const auto at=code.ops.find(cfg.instructions[b.last].ip);
            if (at==code.ops.end() || at->second.destination!=&it->second) return {};
            const auto v=edge(at,r,true,pending);
            common=common ? common->join(v) : v;
            if (common->is_top()) return {};
            --need;
        }
        return need || !common ? Value{} : *common;
    }

    Value before(Iter it,Reg r,const Bound *pending=nullptr,bool fallthrough=false,
                 bool *unchanged_entry=nullptr,unsigned *stack_offset=nullptr) {
        const auto id=gpr_number(r);
        if (id<0 || id==gpr_number(ZYDIS_REGISTER_RSP)) return {};
        while (remaining && it!=begin) {
            const auto &use=it->second;
            if (separate_entry(it)) return {};
            if (use.incoming && !fallthrough) return straight_line ? Value{} : join(it,r,pending);
            fallthrough=false;
            const auto next=it->first;
            const auto &[ip,op]=*--it;
            const auto &ins=op.ins;
            if (ip+ins.length!=next) return {};
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) return straight_line ? Value{} : edge(it,r,false,pending);
            --remaining;
            if (literal_barrier(ins,image.pe.subsystem)) return {};
            const auto instruction=micro_op(image,code,ip,op);
            if (!instruction) return {};
            const auto args=instruction.operands;
            // A changed RSP invalidates the coordinate even when the
            // address register itself survives the operation.
            if (stack_offset && (op.names || !visible_data(ins) || (instruction.gprs().written&(1u<<4))))
                stack_offset=nullptr;
            const auto write=instruction.gpr(id);
            if (write.operand!=UINT32_MAX) {
                const auto &v=args[write.operand];
                if (exhausted_counter(ins,v.reg.value)) return Value::exact(0);
                // SETcc writes either 0 or 1 to just one byte. Only the
                // reaching definition can establish the remaining bits.
                if (&v==args.data() && ins.operand_count_visible==1 && v.size==8 &&
                    ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.opcode_map==ZYDIS_OPCODE_MAP_0F &&
                    (ins.opcode&0xf0)==0x90 && ins.meta.category==ZYDIS_CATEGORY_SETCC &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                    const auto shift=byte_shift(v.reg.value);
                    return before(it,r).insert(8,shift,Value::bits(~U64{1},0));
                }
                // Index calculations can combine partial writes. A call
                // keeps the physical setters and their explicit extensions.
                if (index && &v==args.data() && (v.size==8 || v.size==16) && ins.operand_count_visible==2 &&
                    ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                    !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                    const auto &src=op.ops[1];
                    const unsigned bits=v.size,shift=byte_shift(v.reg.value);
                    Value part;
                    if (ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
                        if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) part=Value::exact(src.imm.value.u);
                        else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0)
                            part=before(it,src.reg.value).slice(bits,byte_shift(src.reg.value));
                        else return {};
                    } else if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                               src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==v.reg.value)
                        part=Value::exact(0);
                    else return {};
                    return before(it,r).insert(bits,shift,part);
                }
                if (&v!=args.data() || !ins.operand_count_visible || v.size<32) return {};
                if (v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE) {
                    // A 32-bit CMOV clears the upper half on both paths.
                    // Project the old value before joining its range.
                    if (straight_line || ins.meta.category!=ZYDIS_CATEGORY_CMOV || ins.operand_count_visible!=2 ||
                        op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
                    const auto left=before(it,r);
                    const auto right=before(it,op.ops[1].reg.value);
                    return left.slice(op.ops[0].size).join(right.slice(op.ops[0].size));
                }
                return definition(it,stack_offset);
            }
        }
        if (unchanged_entry && remaining && it==begin && !it->second.incoming && !separate_entry(it))
            *unchanged_entry=true;
        return {};
    }

    Value definition(Iter it,unsigned *stack_offset) {
        const auto read=[&](Reg r,unsigned *slot=nullptr) {
            return before(it,r,nullptr,false,nullptr,slot);
        };
        return fixed_width::gpr_definition(it->second.ins,it->second.ops,read,stack_offset);
    }
};
} // namespace

std::optional<std::uint64_t> register_literal(const Image &image,const FunctionCode &code,std::uint32_t ip,
                                               const ZydisDecodedOperand &src,bool straight_line,bool *unchanged_entry,
                                               unsigned *stack_offset) {
    if (unchanged_entry) *unchanged_entry=false;
    if (stack_offset) *stack_offset=0;
    if (code.overlap || code.fragment || code.windowed || code.resume_rva || (!straight_line && !code.partial.empty()) ||
        src.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(src.reg.value)<0) return {};
    const auto it=code.ops.find(ip);
    if (it==code.ops.end()) return {};
    Constants constants{image,code,straight_line};
    const auto value=constants.before(it,src.reg.value,nullptr,false,unchanged_entry,
                                      src.size==64 ? stack_offset : nullptr)
        .slice(src.size,byte_shift(src.reg.value));
    if (value.full()) return value.value;
    return {};
}

// A copy changes the source of the earlier part of the walk. In
// particular, overwriting that source *after* the copy is harmless.
bool StoredLiteral::trace(const Image &image,std::uint32_t ip,const Ins &ins,
                          std::span<const ZydisDecodedOperand> operands) {
    const auto vector=xmm_id(reg);
    const auto root=gpr_number(reg);
    for (const auto &dst:operands) {
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        if (vector>=0 ? xmm_id(dst.reg.value)!=vector : gpr_number(dst.reg.value)!=root) continue;
        if (exhausted_counter(ins,dst.reg.value)) { value=0; return false; }
        if (&dst!=operands.data() || ins.operand_count_visible<2 ||
            (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return false;
        const auto &src=operands[1];
        // MOVD/Q between a GPR and an XMM register preserves the bits.
        // Require an independently selected scalar width. A full vector
        // query does not acquire a floating type from an integer copy.
        if ((bits==32 || bits==64) && ins.operand_count_visible==2 &&
            src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ((vector>=0 && gpr_number(src.reg.value)>=0) || (root>=0 && xmm_id(src.reg.value)>=0)) &&
            (ins.mnemonic==ZYDIS_MNEMONIC_MOVQ || ins.mnemonic==ZYDIS_MNEMONIC_VMOVQ ||
             (bits==32 && (ins.mnemonic==ZYDIS_MNEMONIC_MOVD || ins.mnemonic==ZYDIS_MNEMONIC_VMOVD)))) {
            reg=src.reg.value;
            return true;
        }
        if (vector>=0) {
            const auto scalar=xmm_scalar_result_bits(ins);
            if (bits==128 && scalar) bits=scalar;
            const auto need=bits==32 ? 1u : bits==64 ? 3u : 15u;
            const auto effect=xmm_write(ins,operands.data(),need);
            if (!effect.known || effect.masked || effect.affected!=need) return false;
            if (effect.zero==need) value=0;
            else if (xmm_load_copy(ins,operands.data()) && src.size==bits && scalar==bits) {
                if (const auto addr=xref::static_address(image,ip,ins,src)) value=image.fixed_word(*addr,bits);
            } else {
                const auto m=ins.mnemonic;
                const auto last=ins.operand_count_visible-1;
                const auto &from=operands[last];
                if ((xmm_full_copy(ins) || (scalar==bits &&
                    (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
                     m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
                     m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ))) &&
                    from.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(from.reg.value)>=0 &&
                    effect.inputs[last]==need) {
                    reg=from.reg.value;
                    return true;
                }
            }
        } else {
            if (dst.size<32 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                ins.operand_count_visible==2 && !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) {
                const auto offset=byte_shift(reg),start=byte_shift(dst.reg.value);
                if (offset<start || offset+bits>start+dst.size) return false;
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    value=(src.imm.value.u>>(offset-start))&fixed_width::low(bits);
                else if ((ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
                         src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==dst.reg.value) value=0;
                return false;
            }
            value=direct_gpr_literal(ins,operands.data());
            if (!value && ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.size==dst.size) {
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(src.reg.value)>=0 &&
                    (dst.size==32 || dst.size==64) && !byte_shift(reg)) {
                    // A dword destination cleared its high half. Retain
                    // that truncation through subsequent qword copies.
                    bits=std::min<unsigned>(bits,dst.size);
                    reg=src.reg.value;
                    return true;
                }
                if (const auto addr=xref::static_address(image,ip,ins,src)) value=image.fixed_word(*addr,src.size);
            }
            if (value) *value=(*value>>byte_shift(reg))&fixed_width::low(bits);
        }
        return false;
    }
    return true;
}

static StoredLiteral nearby_source(const Image &image,const FunctionCode &code,Iter at,StoredLiteral source) {
    for (unsigned n=0;n<16 && at!=code.ops.begin();++n) {
        const auto &[next,use]=*at;
        if (use.incoming || use.non_branch_entry || use.remote_label || exceptional_entry(image,code,next)) break;
        const auto &[ip,op]=*--at;
        if (std::uint64_t(ip)+op.ins.length!=next || op.names || literal_barrier(op.ins,image.pe.subsystem) ||
            op.ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(op.ins.mnemonic)) break;
        const auto operation=micro_op(image,code,ip,op);
        if (!operation || !source.trace(image,ip,op.ins,operation.operands)) break;
    }
    return source;
}

StoredLiteral nearby_xmm_literal(const Image &image,const FunctionCode &code,Iter assignment) {
    const auto &[ip,op]=*assignment;
    if (op.ins.operand_count_visible<2 || op.names || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        xmm_id(op.ops[0].reg.value)<0) return {ZYDIS_REGISTER_NONE,0};
    StoredLiteral source{op.ops[0].reg.value,128};
    if (!source.trace(image,ip,op.ins,{op.ops,op.ins.operand_count_visible})) return source;
    return nearby_source(image,code,assignment,source);
}

std::optional<U64> stored_register(const Image &image,const FunctionCode &code,Iter store,bool verified_local) {
    const auto &copy=store->second;
    const auto *v=copy.ops;
    if (code.overlap || code.fragment || code.resume_rva ||
        (!verified_local && ((code.windowed && !code.window_incoming) || !code.partial.empty())) || copy.names || copy.ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        v[0].actions!=ZYDIS_OPERAND_ACTION_WRITE ||
        (v[0].size!=8 && v[0].size!=16 && v[0].size!=32 && v[0].size!=64) ||
        v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (copy.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !xmm_store_copy(copy.ins,v))) return {};
    const auto reg=v[1].reg.value;
    if (gpr_number(reg)<0 && xmm_id(reg)<0) return {};
    auto value=nearby_source(image,code,store,{reg,v[0].size}).value;
    if (value || gpr_number(reg)<0 || !code.operand_names.empty()) return value;
    // Arithmetic between the original literal and this save may change
    // the low bits. Evaluate the source at the store, before any reuse.
    Constants arithmetic{image,code,true};
    const auto bits=arithmetic.before(store,reg).slice(v[0].size,byte_shift(reg));
    return bits.full() ? std::optional{bits.value} : std::nullopt;
}

namespace {
// A local array or structure can occupy the same offsets as the outgoing
// arguments. Only show optional stores in the contiguous setup beginning
// after the shadow space, below any address-taken or reused local.
struct StackSetup {
    unsigned initialized=0;
    bool active=false;
    unsigned permitted=~0u;
    bool changed_base=false;
    unsigned narrow=0;

    void exclude_from(std::int64_t start) {
        if (start>=32 && start<32+8*std::int64_t(CallWrites::store_count))
            permitted&=(1u<<((start-32)/8))-1;
    }

    void finish(CallWrites &writes) const {
        // A byte or word in the first slot needs its own callee read.
        // It cannot anchor a larger group of possible local stores.
        const auto slots=(narrow&1u) ? 1u : (writes.stack[0] ? initialized : initialized&~narrow);
        for (unsigned i=std::countr_one(slots&permitted);i<writes.stack.size();++i) writes.stack[i]=0;
    }
};

// A read on the continuation can disqualify optional evidence. Never
// propagate a value across the call or infer anything on another path.
void exclude_live_slots(StackSetup &setup,const FunctionCode &code,Iter call,unsigned subsystem,unsigned base) {
    auto taken=code.ops.end();
    const auto inspect=[&](Iter it,std::uint64_t expected,bool branch) {
        for (unsigned n=0;n<10 && setup.permitted && it!=code.ops.end();++it,++n) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (ip!=expected || op.remote_label || op.non_branch_entry) break;
            expected+=ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                // The taken arm can reuse a local which the fallthrough
                // overwrites. Check one such continuation without chaining.
                if (branch && taken==code.ops.end() && op.destination && op.direct && *op.direct>expected)
                    taken=code.ops.find(*op.direct);
                continue;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
            if (literal_barrier(ins,subsystem) || !visible_data(ins)) break;
            for (unsigned j=0;j<ins.operand_count_visible;++j) {
                const auto &v=op.ops[j];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                    (gpr_number(v.reg.value)==4 || (base && gpr_number(v.reg.value)==5))) return;
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return;
                if (v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE)
                    setup.exclude_from(v.mem.disp.value);
                if (base && v.mem.base==ZYDIS_REGISTER_RBP && v.mem.index==ZYDIS_REGISTER_NONE)
                    setup.exclude_from(v.mem.disp.value+base);
            }
        }
    };
    inspect(std::next(call),std::uint64_t(call->first)+call->second.ins.length,true);
    if (taken!=code.ops.end() && setup.permitted) inspect(taken,taken->first,false);
}

// Each destination carries its own outstanding source. A MOV can
// make several arguments depend on the same earlier definition.
// Collect them in the existing bounded walk over the local setup.
struct FrameSources {
    std::array<Reg,4> source{};
    unsigned pending=0,changed=0;
    // In a short setup, several stores normally share a stack base.
    // A proved disjoint load still describes the bytes at the call.
    // Group holes conservatively and keep the PC for unknown aliases.
    Reg store_base=ZYDIS_REGISTER_NONE;
    std::int64_t low=0,high=0;
    bool unknown_store=false;

    void remember_store(const Ins &ins,const ZydisDecodedOperand &v) {
        if (unknown_store) return;
        const auto base=v.mem.base;
        if (ins.address_width!=64 || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) ||
            ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !v.size || v.mem.index!=ZYDIS_REGISTER_NONE ||
            gpr_number(base)<0 || (store_base!=ZYDIS_REGISTER_NONE && base!=store_base)) {
            unknown_store=true;
            return;
        }
        const auto a=v.mem.disp.value,b=a+v.size/8;
        if (store_base==ZYDIS_REGISTER_NONE) {
            store_base=base;
            low=a;
            high=b;
        } else {
            low=std::min(low,a);
            high=std::max(high,b);
        }
    }

    bool may_overlap(const ZydisDecodedOperand &src) const {
        if (unknown_store) return true;
        if (store_base==ZYDIS_REGISTER_NONE) return false;
        const auto off=src.mem.disp.value;
        return src.mem.base!=store_base || src.mem.index!=ZYDIS_REGISTER_NONE ||
               (off<high && off+src.size/8>low);
    }

    void step(CallWrites &out,const FunctionOp &op,std::uint32_t pc,std::span<const ZydisDecodedOperand> operands) {
        const auto &ins=op.ins;
        // The micro instruction exposes hidden writes whenever the
        // visible list is insufficient (e.g. DIV, PUSH, REP STOS).
        for (const auto &v:operands) {
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                remember_store(ins,v);
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto id=gpr_number(v.reg.value);
            if (id<0) continue;
            if (id==4) {
                pending=0;
                return;
            }
            changed|=1u<<id;
            for (unsigned active=pending;active;active&=active-1) {
                const unsigned i=std::countr_zero(active);
                if (id!=gpr_number(source[i])) continue;
                pending&=~(1u<<i);
                if (op.names || &v!=operands.data() || ins.operand_count_visible!=2 ||
                    v.actions!=ZYDIS_OPERAND_ACTION_WRITE || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) continue;
                const auto &src=op.ops[1];
                // Only the final setter can be quoted as a direct copy.
                // Frame recovery can keep walking through older MOVs.
                if ((out.requested_copies&(1u<<i)) && !out.assigned[i] &&
                    ins.mnemonic==ZYDIS_MNEMONIC_MOV && (v.size==32 || v.size==64) &&
                    src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==v.size &&
                    src.actions==ZYDIS_OPERAND_ACTION_READ) {
                    const auto from=gpr_number(src.reg.value);
                    if (from>=0 && from!=4 && !(changed&(1u<<from))) {
                        out.copied|=1u<<i;
                        out.assigned[i]=pc;
                    }
                }
                // Only the last independent setter defines this argument.
                if ((out.requested_copies&(1u<<i)) && !out.assigned[i] && physical_input_expression(op)) {
                    const auto overwritten=[&](Reg reg) {
                        const auto from=gpr_number(reg);
                        return from>=0 && (changed&(1u<<from));
                    };
                    const bool memory=src.type==ZYDIS_OPERAND_TYPE_MEMORY;
                    const bool load=memory && ins.mnemonic!=ZYDIS_MNEMONIC_LEA;
                    if (memory ? ((load && may_overlap(src)) || overwritten(src.mem.base) ||
                        (!op.fixed_index && overwritten(src.mem.index))) : overwritten(src.reg.value))
                        out.historical|=1u<<i;
                    out.computed|=1u<<i;
                    out.assigned[i]=pc;
                }
                if (v.size!=64 || !(out.addresses&(1u<<i))) continue;
                if (!out.assigned[i]) out.assigned[i]=pc;
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    src.size==64 && gpr_number(src.reg.value)>=0 && src.reg.value!=ZYDIS_REGISTER_RSP) {
                    source[i]=src.reg.value;
                    pending|=1u<<i;
                } else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                           src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RSP &&
                           src.mem.index==ZYDIS_REGISTER_NONE && src.mem.disp.value>=32 &&
                           src.mem.disp.value<=INT32_MAX) {
                    out.frame[i]=static_cast<unsigned>(src.mem.disp.value);
                }
            }
        }
    }
};

void prior_writes(CallWrites &writes,StackSetup &setup,const FunctionOp &op,std::uint32_t pc,
                  std::span<const ZydisDecodedOperand> operands) {
    const auto &ins=op.ins;
    if (ins.mnemonic==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(ins.mnemonic)) writes.vectors=0;
    bool duplicate=false;
    for (const auto &v:operands) {
        const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (write && gpr_number(v.reg.value)==4) {
                writes.slots=0;
                setup.active=false;
            }
            if (write && gpr_number(v.reg.value)==5) setup.changed_base=true;
            if (!writes.vectors) continue;
            const auto id=xmm_id(v.reg.value);
            if (id<0 || id>=4 || !(writes.vectors&(1u<<id))) continue;
            // A full copy between two selected positions leaves the
            // same value in both. Any other use can be a temporary.
            if (write && &v==operands.data() && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                writes.xmm[id]=pc;
                duplicate=ins.operand_count_visible==2 && xmm_full_copy(ins);
            } else if (!write && duplicate && &v==operands.data()+1) continue;
            writes.vectors&=~(1u<<id);
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
        if (writes.vectors) {
            const auto id=xmm_id(v.mem.index);
            if (id>=0 && id<4) writes.vectors&=~(1u<<id);
        }
        if (!setup.active) continue;
        const bool rbp=v.mem.base==ZYDIS_REGISTER_RBP;
        if (rbp && !setup.changed_base) writes.uses_base=true;
        // The call's frame coordinate applies only up to the closest
        // RBP definition. A partial write or POP invalidates it too.
        const bool relative=rbp && writes.base && !setup.changed_base;
        const bool local=v.mem.base==ZYDIS_REGISTER_RSP || relative;
        const auto start=v.mem.disp.value+(relative ? writes.base : 0);
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && local) {
            setup.exclude_from(start);
            continue;
        }
        const bool exact=local && frame_slot(v,ins.address_width);
        const bool condition=write && stack_setcc(ins,v);
        const bool fixed=write && &v==operands.data() && fixed_memory_assignment(ins,op.ops);
        if (!exact || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !v.size ||
            (write && ins.mnemonic!=ZYDIS_MNEMONIC_MOV && !fixed && !condition && !xmm_store_copy(ins,op.ops))) {
            if (write || (local && !exact)) writes.slots=0;
            continue;
        }
        if (write && start>=32 && start<32+8*std::int64_t(writes.stack.size()) && start%8==0 &&
            v.size>=32 && v.size<=64 && (fixed || v.actions==ZYDIS_OPERAND_ACTION_WRITE))
            setup.initialized|=1u<<((start-32)/8);
        // Test only overlapping slots. A frame local far outside the
        // setup doesn't need a loop over the entire tracking window.
        const auto end=start+int((v.size+7)/8);
        if (end<=32 || start>=32+8*std::int64_t(CallWrites::store_count)) continue;
        const unsigned first=start<=32 ? 0 : unsigned((start-32)/8);
        const unsigned last=std::min(CallWrites::store_count,unsigned((end-32+7)/8));
        const auto touched=(1u<<last)-(1u<<first);
        for (auto mask=(writes.slots|setup.narrow)&touched;mask;mask&=mask-1) {
            const auto i=std::countr_zero(mask);
            const auto at=32+8*i;
            // An earlier access to the same eight-byte region can make
            // a short store part of a local object or an existing save.
            if (setup.narrow&(1u<<i)) {
                setup.exclude_from(at);
                continue;
            }
            if (start==at && &v==operands.data() && (condition || ins.operand_count_visible==2) &&
                (fixed || v.actions==ZYDIS_OPERAND_ACTION_WRITE)) {
                if (v.size==8 || v.size==16) {
                    setup.narrow|=1u<<i;
                    setup.initialized|=1u<<i;
                    writes.stack[i]=pc;
                } else if (v.size==32 || v.size==64) writes.stack[i]=pc;
            }
            writes.slots&=~(1u<<i);
        }
    }
}
}

bool physical_input_expression(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (op.names || ins.operand_count_visible!=2 || ins.address_width!=64 ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return false;
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
        gpr_number(dst.reg.value)<0 ||
        (dst.reg.value>=ZYDIS_REGISTER_AH && dst.reg.value<=ZYDIS_REGISTER_BH)) return false;
    const auto m=ins.mnemonic;
    const bool extend=m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
    if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
        if (m==ZYDIS_MNEMONIC_LEA) return src.mem.base!=ZYDIS_REGISTER_RIP;
        return (m==ZYDIS_MNEMONIC_MOV || extend) && src.actions==ZYDIS_OPERAND_ACTION_READ;
    }
    return extend && src.type==ZYDIS_OPERAND_TYPE_REGISTER;
}

FunctionCode::KnownCall::Literals nearby_call_literals(const Image &image,const FunctionCode &code,
    decltype(FunctionCode::ops)::const_iterator at,std::span<const ZydisRegister> slots,unsigned requested,
    CallWrites *writes) {
    FunctionCode::KnownCall::Literals result;
    const auto landing=writes ? writes->landing : 0u;
    if (code.overlap || (code.fragment && !landing) || code.resume_rva) return result;
    if ((code.windowed && !code.window_incoming) || !code.partial.empty()) {
        if (!writes) return result;
        // Partial windows may quote a direct instruction on the local
        // path. No stack, frame or vector facts cross this boundary.
        if (!writes->verified_local && (!writes->path_literals || writes->slots ||
            writes->addresses || writes->vectors || code.partial.empty())) return result;
    }
    const auto begin=code.ops.begin();
    if (at==code.ops.end()) return result;
    const auto call=at;
    StackSetup setup{0,writes && writes->slots};
    FrameSources frame;
    if (writes && (writes->addresses|writes->requested_copies) && slots.size()==frame.source.size()) {
        frame.pending=(writes->addresses|writes->requested_copies)&15u;
        std::ranges::copy(slots,frame.source.begin());
    }
    // The preceding call is a barrier. A literals-only walk of a
    // complete block can inspect every intervening instruction once
    // across the entire caller. Keep speculative setup and focused
    // path observations within their original, shorter window.
    const bool whole_block=!writes && code.bound && !image.sysv_abi() && !code.inferred &&
        !code.windowed && !code.apx && !code.separate_cleanup && !code.switch_limited &&
        code.local_dispatch_closed();
    unsigned seen=0;
    ZyanU32 guard_flags=0;
    for (unsigned n=0;at!=begin && (!writes || n<48);++n) {
        if (writes && (n==16 || n==32)) {
            // Continue an active run of adjacent stores. A single slot
            // never justifies fishing for higher locals. With a sparse
            // setup, fill only holes below an already observed write.
            if (!setup.active || !writes->slots) break;
            unsigned group=0;
            for (unsigned i=0;i<writes->stack.size();++i)
                if (writes->stack[i]) group|=1u<<i;
            group&=setup.permitted;
            const unsigned run=group&~(seen|setup.narrow);
            if (!(run&(run>>1))) {
                if (n==32 || !(group&(group+1))) break;
                writes->slots&=std::bit_ceil(group+1)-1;
            }
            writes->slots&=setup.permitted&~group;
            seen=group;
            writes->vectors=0;
            frame.pending=0;
        }
        if (writes && n>=16 && (!setup.active || !writes->slots)) break;
        // A stack setup may already visit an earlier integer setter.
        // Keep tracking GPRs during that walk, without extending the
        // instruction window or changing layout and path-only queries.
        if (!whole_block && n>=12 && (n>=24 || code.windowed || !setup.active)) requested=0;
        if (!requested && !setup.active && !frame.pending && (!writes || !writes->vectors)) break;
        const auto &[next,use]=*at;
        if (next<=landing || use.incoming || use.non_branch_entry || use.remote_label ||
            exceptional_entry(image,code,next)) break;
        const auto &[pc,op]=*--at;
        if (std::uint64_t(pc)+op.ins.length!=next) break;
        if (literal_barrier(op.ins,image.pe.subsystem)) {
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) frame.pending=0;
            // A direct Jcc doesn't change stack bytes. Only its unique
            // fallthrough is in this walk. Keep registers and frames
            // scoped to the original block, and stop at every join.
            if (guard_flags || !setup.active || !writes->slots || !code.partial.empty() || code.windowed ||
                !op.direct || !op.destination || !xref::conditions::flag_branch(op.ins) ||
                !op.ins.cpu_flags || !op.ins.cpu_flags->tested) break;
            requested=frame.pending=writes->vectors=0;
            guard_flags=op.ins.cpu_flags->tested;
            continue;
        }
        // Only collect stores scheduled between this guard's flag
        // producer and its branch. Earlier writes often initialize
        // local objects used by either arm of the condition.
        if (const auto *f=op.ins.cpu_flags; guard_flags && f &&
            (guard_flags&(f->modified|f->set_0|f->set_1|f->undefined))) break;
        const auto operation=micro_op(image,code,pc,op);
        if (!operation) break;
        const auto operands=operation.operands;
        if (frame.pending) frame.step(*writes,op,pc,operands);
        if (writes && (writes->vectors || setup.active)) prior_writes(*writes,setup,op,pc,operands);
        if (!requested) continue;
        for (const auto &v:operands) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            const auto key=gpr_number(v.reg.value);
            const auto dest=std::ranges::find_if(slots,[&](auto reg){return gpr_number(reg)==key;});
            if (dest==slots.end()) continue;
            const auto index=static_cast<unsigned>(dest-slots.begin());
            const auto bit=1u<<index;
            if (!(requested&bit)) continue;
            requested&=~bit;
            std::optional<U64> n;
            if (exhausted_counter(op.ins,v.reg.value)) n=0;
            else if (&v==operands.data() && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))
                n=direct_gpr_literal(op.ins,op.ops);
            if (n) {
                result.mask|=bit;
                result.values[index]=*n;
                if (writes && index<writes->gpr.size()) writes->gpr[index]=pc;
            }
        }
        // Without a callee-side read, a register consumed by a more
        // recent instruction may be just a temporary for that operation.
        if (writes) {
            const auto used=[&](Reg reg) {
                const auto key=gpr_number(reg);
                if (key<0) return;
                for (unsigned i=0;i<slots.size();++i)
                    if (gpr_number(slots[i])==key) requested&=~(1u<<i);
            };
            for (const auto &v:operands) {
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    used(v.mem.base);
                    used(v.mem.index);
                } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                           (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) used(v.reg.value);
            }
        }
    }
    if (writes) {
        if (at!=begin && !code.windowed && code.partial.empty())
            writes->unreached|=frame.pending&writes->requested_copies;
        if ((setup.initialized&setup.permitted)&1u) exclude_live_slots(setup,code,call,image.pe.subsystem,writes->base);
        setup.finish(*writes);
    }
    return result;
}

namespace {
// Enumerate the facts in the scaled index's address width. Range and
// known bits must both agree. A fifth value invalidates the entire set.
FieldOffsets offsets(Value value,unsigned scale,U64 displacement) {
    FieldOffsets result;
    auto first=value.lo;
    while (true) {
        if (first>value.hi || (first&value.known)!=value.value || result.count==result.offsets.size()) return {};
        const auto delta=std::bit_cast<std::int64_t>(first*scale+displacement);
        if (delta<INT32_MIN || delta>INT32_MAX) return {};
        result.offsets[result.count++]=static_cast<std::int32_t>(delta);
        if (first==value.hi) break;
        first=Value::next(first+1,value.known,value.value);
    }
    return result.count>=2 ? result : FieldOffsets{};
}

void index_fact(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                FieldOffsets *choices=nullptr,std::int64_t base_offset=0) {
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
    Constants constants{image,code};
    constants.index=true;
    const auto value=constants.before(it,v.mem.index);
    if (!v.mem.scale || !std::has_single_bit(v.mem.scale)) return;
    // High unknown bits can be harmless when the scale shifts them out.
    const auto shift=std::countr_zero(v.mem.scale);
    if (~value.known & (UINT64_MAX >> shift)) {
        if (choices && !value.empty())
            *choices=offsets(value.slice(64-shift),v.mem.scale,U64(base_offset)+U64(v.mem.disp.value));
        return;
    }
    // x64 address arithmetic wraps before displacement qualification.
    const auto delta=std::bit_cast<std::int64_t>(value.value*v.mem.scale+U64(v.mem.disp.value));
    if (delta<INT32_MIN || delta>INT32_MAX) return;
    op.index_displacement=static_cast<std::int32_t>(delta);
    op.fixed_index=true;
}
} // namespace

void resolve_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it) {
    index_fact(image,code,it);
}

FieldOffsets resolve_field_index(const Image &image,FunctionCode &code,decltype(FunctionCode::ops)::iterator it,
                                 std::int64_t base_offset) {
    FieldOffsets out;
    index_fact(image,code,it,&out,base_offset);
    return out;
}

std::optional<FieldOffsets> scalar_base_offsets(const Image &image,const FunctionCode &code,Iter it,
        const ZydisDecodedOperand &memory,std::int64_t displacement,bool known_pointer) {
    const auto &mem=memory.mem;
    if (mem.scale!=1 || mem.base==ZYDIS_REGISTER_RSP || mem.base==ZYDIS_REGISTER_RBP ||
        it->second.fixed_index) return {};
    // A zero-extended dword alone is weak evidence. Require an independent
    // pointer use of the other addend unless the scalar fits in 16 bits.
    const auto scalar=Constants{image,code}.before(it,mem.base);
    if (scalar.full() || scalar.hi>(known_pointer ? UINT32_MAX : UINT16_MAX)) return {};
    // Two constrained scalars cannot establish an object by position.
    if (!Constants{image,code}.before(it,mem.index).empty()) return {};
    return offsets(scalar,1,U64(displacement));
}

} // namespace dfa::native
