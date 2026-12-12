#include "native_function.hpp"
#include "native_decode.hpp"
#include <algorithm>
#include <array>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
Reg full(Reg r) { return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r); }
unsigned mask(Reg r) {
    r=full(r);
    return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 ? 1u<<(r-ZYDIS_REGISTER_RAX) : 0u;
}
unsigned operands(const ZydisDecodedOperand &v) {
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return mask(v.reg.value);
    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return mask(v.mem.base)|mask(v.mem.index);
    return 0;
}
bool implicit_touches(const Image &image,U32 ip,const FunctionOp &op,unsigned forbidden) {
    const auto &ins=op.ins;
    if (ins.operand_count_visible==ins.operand_count || ins.mnemonic==ZYDIS_MNEMONIC_CALL) return false;
    const auto bytes=image.at(ip,true);
    ZydisDecodedInstruction decoded;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
    if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
        bytes.size(),&decoded,args)) || decoded.length!=ins.length || decoded.mnemonic!=ins.mnemonic) return true;
    for (unsigned i=decoded.operand_count_visible;i<decoded.operand_count;++i) if (operands(args[i])&forbidden) return true;
    return false;
}
bool touches(const Image &image,U32 ip,const FunctionOp &op,unsigned forbidden) {
    const auto &ins=op.ins;
    for (unsigned i=0;i<ins.operand_count_visible;++i) if (operands(op.ops[i])&forbidden) return true;
    return implicit_touches(image,ip,op,forbidden);
}
unsigned adjust(const FunctionOp &op,ZydisMnemonic m) {
    if (op.ins.mnemonic!=m || op.ins.operand_count_visible!=2 || op.live_flags_after ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_RSP ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    const auto n=op.ops[1].imm.value.u;
    return n<=4096 && !(n%8) ? static_cast<unsigned>(n) : 0;
}
Reg saved_register(const FunctionOp &op) {
    return op.ins.operand_width==64 && op.ins.operand_count_visible==1 &&
           op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? op.ops[0].reg.value : ZYDIS_REGISTER_NONE;
}
bool marked(const Image &image,U32 ip) {
    return image.project && (!image.project->comment(ip).empty() || !image.project->label(ip).empty());
}

bool home(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==64 &&
           v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE &&
           v.mem.segment==ZYDIS_REGISTER_SS;
}

// Reject a conflicting entry even with a declaration. Check the straight
// prefix for an actual argument read, a nonvolatile input other than a
// save, or a possible SysV stack argument. A later branch need not use
// every declared argument.
bool consistent_entry(const Image &image,U32 target,unsigned args) {
    auto bytes=image.at(target,true);
    if (auto range=image.function_range(target)) {
        if (range->first!=target || range->second<=target) return false;
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),range->second-target));
    }
    const bool sysv=image.sysv_abi();
    unsigned defined=0,seen=0,saved=0;
    bool frame=false;
    for (int r=ZYDIS_REGISTER_RAX;r<=ZYDIS_REGISTER_R15;++r)
        if (nonvolatile_gpr(Reg(r),sysv)) saved|=mask(Reg(r));
    for (unsigned n=0;n<16 && !bytes.empty();++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,v)))
            return false;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(ins,image.pe.subsystem)) break;
        bytes=bytes.subspan(ins.length);
        if (address_hint(ins)) continue;
        const auto m=ins.mnemonic;
        const bool clear=(m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR) && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                         v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==v[1].reg.value;
        unsigned writes=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &x=v[i];
            if (x.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if ((x.actions&ZYDIS_OPERAND_ACTION_WRITE) && x.size>=32) writes|=operands(x);
                if (clear || !(x.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || m==ZYDIS_MNEMONIC_PUSH ||
                    (m==ZYDIS_MNEMONIC_MOV && i==1 && home(v[0]))) continue;
            } else if (x.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (sysv && x.mem.disp.value>0 && (x.mem.base==ZYDIS_REGISTER_RSP ||
                    (frame && x.mem.base==ZYDIS_REGISTER_RBP)))
                    return false;
            } else continue;
            const auto live=operands(x)&~defined;
            if (live&saved) return false;
            seen|=live&args;
        }
        if (m==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RSP) frame=true;
        defined|=writes;
    }
    return seen!=0;
}

// A private call can consume additional registers or a hidden stack
// argument. Require an ordinary, non-variadic declaration from matching
// debug information before omitting an input copy or SysV alignment slot.
struct Callees {
    const Image &image;
    std::vector<U32> accepted;
    bool ordinary(U32 target) {
        if (std::find(accepted.begin(),accepted.end(),target)!=accepted.end()) return true;
        if (accepted.size()>=8 || image.at(target,true).empty() ||
            (!image.sysv_abi() && image.vectorcall_entry(target)) ||
            !import_thunk_name(image,target).empty()) return false;
        auto types=Project::automatic(image,target);
        constexpr Reg windows[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        constexpr Reg unix_slots[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                    ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        const auto slots=image.sysv_abi() ? std::span<const Reg>(unix_slots) : std::span<const Reg>(windows);
        if (!types || types->parameter(target,static_cast<unsigned>(slots.size())).bits ||
            (image.project && image.project->typed(target))) return false;
        unsigned args=0;
        for (unsigned i=0;i<slots.size() && types->parameter(target,i).bits;++i) args|=mask(slots[i]);
        if (!args || !consistent_entry(image,target,args)) return false;
        const auto display=image.display_name(target);
        std::string_view symbol=display;
        if (symbol.starts_with("sym:")) symbol.remove_prefix(4);
        else if (symbol.starts_with("export:")) symbol.remove_prefix(7);
        if (!display.empty() && symbol!=types->label(target)) return false;
        accepted.push_back(target);
        return true;
    }
};

struct Frame {
    std::array<Reg,8> saves{};
    unsigned count=0,active=0,allocation=0;
    bool closing=false,padding=false;
    bool operator==(const Frame &) const =default;
};

// At every join, including a back edge, all incoming paths must agree on
// the complete live frame. Visit each instruction once. Interleaved ordinary
// arithmetic may neither inspect the stack nor touch a register before its
// save or after its restoration.
std::vector<U32> frame_rows(const Image &image,const FunctionCode &code,Callees &checks) {
    const bool sysv=image.sysv_abi();
    unsigned all=0;
    bool call=false,allocated=false,padding=false,initial=true;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (reg==ZYDIS_REGISTER_RAX) {
                // Accept only the untouched incoming RAX after a sequence
                // of saves. A computed value may be a real stack argument.
                if (!sysv || padding || !initial || op.incoming || !code.automatic_types) return {};
                padding=true;
            } else {
                if (!nonvolatile_gpr(reg,sysv) || (all&mask(reg))) return {};
                if (op.incoming) initial=false;
                all|=mask(reg);
            }
        } else {
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64 || op.incoming) initial=false;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL) call=true;
            else if (adjust(op,ZYDIS_MNEMONIC_SUB)) allocated=true;
        }
    }
    if ((!call && !allocated) || (!all && !allocated && !padding)) return {};
    using Iterator=decltype(code.ops)::const_iterator;
    std::vector<std::pair<Iterator,Frame>> pending{{code.ops.begin(),{}}};
    std::map<U32,Frame> joins;
    std::vector<U32> hidden;
    std::size_t visited=0;
    bool returned=false;
    while (!pending.empty()) {
        auto [it,state]=pending.back();
        pending.pop_back();
        for (;;) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            if (op.incoming || it==code.ops.begin()) {
                auto [seen,fresh]=joins.emplace(ip,state);
                if (!fresh) {
                    if (seen->second!=state) return {};
                    break;
                }
            }
            if (++visited>code.ops.size()) return {};
            if (m==ZYDIS_MNEMONIC_RET) {
                if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                    ins.operand_count_visible || state.count || state.allocation) return {};
                returned=true;
                break;
            }
            if (op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
                ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return {};
            bool hide=true;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                const auto reg=saved_register(op);
                if (state.closing || state.allocation || state.count>=state.saves.size() || (state.active&mask(reg)))
                    return {};
                if (reg==ZYDIS_REGISTER_RAX) {
                    state.allocation=8;
                    state.padding=true;
                } else {
                    state.saves[state.count++]=reg;
                    state.active|=mask(reg);
                }
            } else if (m==ZYDIS_MNEMONIC_POP) {
                const auto reg=saved_register(op);
                if (state.allocation || !state.count || state.saves[state.count-1]!=reg) return {};
                state.saves[--state.count]=ZYDIS_REGISTER_NONE;
                state.active&=~mask(reg);
                state.closing=true;
            } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
                if (state.closing || state.allocation) return {};
                state.allocation=n;
            } else if (const auto add=adjust(op,ZYDIS_MNEMONIC_ADD)) {
                if (state.allocation!=add) return {};
                state.allocation=0;
                state.padding=false;
                state.closing=true;
            } else {
                hide=false;
                if (touches(image,ip,op,mask(ZYDIS_REGISTER_RSP)|(all&~state.active))) return {};
                if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    if (state.closing || m!=ZYDIS_MNEMONIC_CALL || op.destination ||
                        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || (state.allocation+state.count*8)%16!=8 ||
                        (!sysv && state.allocation<32)) return {};
                    if (state.padding && (!op.direct || !checks.ordinary(*op.direct))) return {};
                }
                if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!op.destination || !op.direct || !op.destination->incoming) return {};
                    const auto target=code.ops.find(*op.direct);
                    if (target==code.ops.end() || &target->second!=op.destination) return {};
                    pending.emplace_back(target,state);
                    if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
            }
            if (hide) {
                if (op.folded || op.loop_head || op.loop_latch || marked(image,ip) ||
                    (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND))) return {};
                hidden.push_back(ip);
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) return {};
        }
    }
    if (!returned || visited!=code.ops.size()) return {};
    return hidden;
}

struct Copy {
    U32 ip;
    unsigned bit,bits;
    std::string_view name;
};

bool named_read(const FunctionOp &op,unsigned i,const Copy &copy) {
    if (!op.names || i>=op.names->inputs.size()) return false;
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: break;
    default: return false;
    }
    const auto &v=op.ops[i];
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER)
        return v.actions==ZYDIS_OPERAND_ACTION_READ && v.size==copy.bits && op.names->inputs[i]==copy.name;
    const std::string_view field=op.names->field;
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && copy.bits==64 && mask(v.mem.base)==copy.bit &&
           v.mem.index==ZYDIS_REGISTER_NONE && field.starts_with(copy.name) &&
           field.substr(copy.name.size()).starts_with("->");
}

// Project::bind names exact-width input reads and verified member accesses.
// An entry copy into a saved register is redundant only if all uses already
// refer to that very parameter, and each normal exit replaces the register.
void copy_rows(const Image &image,const FunctionCode &code,const FunctionBody &body,Callees &checks,
               std::vector<U32> &hidden) {
    if (!code.automatic_types || code.operand_names.empty() || code.ops.size()>512 ||
        (!image.sysv_abi() && image.vectorcall_entry(code.ops.begin()->first))) return;
    const bool sysv=image.sysv_abi();
    std::array<Copy,8> copies{};
    unsigned saved=0,active=0,n=0,restored=0,steps=0,assigned=0;
    bool prologue=true,returned=false;
    std::vector<U32> callees;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto *v=op.ops;
        // Count only full-width kills in the straight block ending at a
        // return. A jump around even one restore invalidates that copy.
        if (op.incoming) restored=0;
        if (op.incoming || ++steps>24 || ins.meta.category==ZYDIS_CATEGORY_CALL ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)
            prologue=false;
        if (!prologue && !active) return;
        if (prologue && m==ZYDIS_MNEMONIC_PUSH) saved|=mask(saved_register(op));
        if (prologue && m==ZYDIS_MNEMONIC_MOV && home(v[0]) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
            saved|=mask(v[1].reg.value);
        if (m==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible && ins.operand_width==64 &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            active&=restored;
            returned=true;
            restored=0;
            prologue=false;
            continue;
        }
        if (op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!op.direct || !op.destination) return;
            if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) restored=0;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!op.direct || op.destination || m!=ZYDIS_MNEMONIC_CALL ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return;
            if (std::find(callees.begin(),callees.end(),*op.direct)==callees.end()) {
                if (callees.size()>=8) return;
                callees.push_back(*op.direct);
            }
        }
        if (active && implicit_touches(image,ip,op,active)) return;
        for (unsigned j=0;j<ins.operand_count_visible && active;++j) {
            const auto bits=active&operands(v[j]);
            if (!bits) continue;
            if (!j && ((m==ZYDIS_MNEMONIC_POP && saved_register(op)!=ZYDIS_REGISTER_NONE) ||
                       (m==ZYDIS_MNEMONIC_MOV && home(v[1])))) {
                restored|=bits;
                continue;
            }
            for (unsigned i=0;i<n;++i) if ((bits&copies[i].bit) && !named_read(op,j,copies[i]))
                active&=~copies[i].bit;
        }
        if (!prologue || m!=ZYDIS_MNEMONIC_MOV || !op.names || op.names->inputs[1].empty() ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[0].size<32 || v[0].size!=v[1].size || op.folded || marked(image,ip)) continue;
        const auto dest=full(v[0].reg.value),src=full(v[1].reg.value);
        const auto bit=mask(dest);
        if (!(saved&bit) || (assigned&bit) || !nonvolatile_gpr(dest,sysv) ||
            nonvolatile_gpr(src,sysv) || n==copies.size()) continue;
        if (src!=ZYDIS_REGISTER_RCX && src!=ZYDIS_REGISTER_RDX && src!=ZYDIS_REGISTER_R8 && src!=ZYDIS_REGISTER_R9 &&
            src!=ZYDIS_REGISTER_RDI && src!=ZYDIS_REGISTER_RSI) continue;
        assigned|=bit;
        active|=bit;
        copies[n++]={ip,bit,v[0].size,op.names->inputs[1]};
    }
    if (!active || !returned) return;
    // Raw assembly and register min/max can print physical operands
    // even when a name is available on the instruction.
    unsigned single=0;
    for (const auto &row:body.rows) {
        if (row.kind==BodyRowKind::Statement && row.compact_count==1 && !row.indented &&
            row.region==RegionForm::None)
            for (unsigned i=0;i<n;++i) if (copies[i].ip==row.rva) single|=copies[i].bit;
        if (row.kind==BodyRowKind::Assembly || row.kind==BodyRowKind::Select) {
            const auto &op=std::next(code.ops.find(row.rva),row.kind==BodyRowKind::Select ? row.count-1 : 0)->second;
            for (unsigned j=0;j<op.ins.operand_count_visible;++j) active&=~operands(op.ops[j]);
        }
    }
    active&=single;
    if (!active) return;
    for (auto target:callees) if (!checks.ordinary(target)) return;
    for (unsigned i=0;i<n;++i) if (active&copies[i].bit) hidden.push_back(copies[i].ip);
}

// Without a proved frame, rewrite a shared RET only in a plain leaf.
// A jump into a partly restored frame is not an ordinary early return.
bool plain_leaf(const Image &image,const FunctionCode &code,const FunctionBody &body) {
    if (!code.has_targets || std::none_of(body.rows.begin(),body.rows.end(),[](const BodyRow &row) {
        return row.kind==BodyRowKind::ReturnValue && row.op->ins.mnemonic==ZYDIS_MNEMONIC_RET && row.op->incoming;
    })) return false;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            op.ins.operand_width==64 && !op.ins.operand_count_visible) continue;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || touches(image,ip,op,mask(ZYDIS_REGISTER_RSP))) return false;
    }
    return true;
}
} // namespace

// Keep the original body, assembly addresses and labels intact. Only
// the index used to paginate the compact explanation changes.
void compact_frame(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.ops.size()<4 || !code.jumps.empty() || !code.switches.empty()) return;
    Callees checks{image,{}};
    auto hidden=frame_rows(image,code,checks);
    const bool frame=!hidden.empty();
    copy_rows(image,code,body,checks,hidden);
    if (hidden.empty()) {
        if (plain_leaf(image,code,body)) compact_results(image,code,body,{});
        return;
    }
    std::sort(hidden.begin(),hidden.end());
    std::vector<std::size_t> visible;
    auto keep=[&](std::size_t i) {
        const auto &row=body.rows[i];
        if (row.kind==BodyRowKind::Text || !std::binary_search(hidden.begin(),hidden.end(),row.rva))
            visible.push_back(i);
    };
    if (body.compact_rows.empty()) {
        for (std::size_t i=0;i<body.rows.size();++i) keep(i);
    } else for (auto i:body.compact_rows) keep(i);
    if (visible.size()<2) return;
    body.compact_rows=std::move(visible);
    if (frame) compact_results(image,code,body,hidden);
}
} // namespace dfa::native
