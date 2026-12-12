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
Reg full(Reg r) {return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);}
unsigned bit(Reg r) {
    r=full(r);
    return r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15 ? 1u<<(r-ZYDIS_REGISTER_RAX) : 0;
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

// A snapshot lists only the adjacent setup instructions. No arity, return
// register, or unseen argument is inferred. A destination must not feed the
// call target, an address calculation, or any other grouped assignment.
unsigned setup(const Image &image,std::span<const BodyRow> rows,const BodyRow &call,unsigned possible,bool untyped) {
    if (call.op->incoming || call.op->ins.operand_count_visible!=1 ||
        call.op->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        (call.op->direct && (*call.op->direct==call.rva+call.op->ins.length || call.op->destination))) return 0;
    const auto marked=[&](U32 at) {
        return image.project && (!image.project->comment(at).empty() || !image.project->label(at).empty());
    };
    U32 ip=call.rva;
    if (marked(ip)) return 0;
    unsigned reads=inputs(call.op->ops[0]),writes=0,count=0;
    bool load=call.op->ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY;
    bool extra=untyped;
    for (auto it=rows.rbegin();it!=rows.rend();++it) {
        const auto &row=*it;
        if (row.kind!=BodyRowKind::Statement || row.region!=RegionForm::None || row.indented!=call.indented ||
            row.rva+row.op->ins.length!=ip || marked(row.rva)) break;
        const auto &op=*row.op;
        if (op.ins.operand_count_visible!=2 || op.ops[0].size<32) break;
        const auto m=op.ins.mnemonic;
        const auto &dst=op.ops[0],&src=op.ops[1];
        // One explicit stack write may accompany independent register
        // assignments. Keep the actual address and width. Do not label it
        // as a parameter or group it with any other memory access.
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (!extra || load || op.names || m!=ZYDIS_MNEMONIC_MOV ||
                !frame_slot(dst,op.ins.address_width) || dst.mem.base!=ZYDIS_REGISTER_RSP ||
                dst.mem.disp.value!=(image.sysv_abi() ? 0 : 32) || (dst.size!=32 && dst.size!=64) ||
                (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                 (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || !bit(src.reg.value) || src.size!=dst.size)) ||
                (inputs(src)&writes)) break;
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
        if ((dest&(reads|writes)) || (used&writes) || (load && memory)) break;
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
        if (op.incoming) break;
    }
    return writes&possible ? count : 0;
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

// Track copies only for already grouped, untyped register snapshots. A
// changed join must be propagated again, including through loop back edges.
// Do not publish provisional states if the small local budget is exhausted.
void entry_copies(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry,U32 last) {
    if (code.ops.empty() || code.ops.size()>384 || !code.partial.empty() ||
        code.ops.begin()->first!=entry || !code.jumps.empty() || !code.switches.empty()) return;
    // A local CALL can enter the setup again with other registers, even
    // when it follows the last snapshot and there is no backward jump.
    std::uint16_t count=0;
    for (auto &[ip,op]:code.ops) {
        const bool call=op.ins.meta.category==ZYDIS_CATEGORY_CALL;
        if (call && op.destination) return;
        if (call || op.incoming) op.flow_index=count++;
    }
    const auto args=slots(image);
    Copies start;
    for (unsigned i=0;i<args.size();++i) start.regs[args[i]-ZYDIS_REGISTER_RAX]=i+1;
    // A call which is itself a jump target needs just one merged state.
    struct Point { Copies before; unsigned preserved=0; bool reached=false; };
    using Iter=decltype(code.ops)::const_iterator;
    std::vector<std::pair<Iter,Copies>> work{{code.ops.begin(),start}};
    std::vector<Point> points(count);
    unsigned probes=16,budget=768;
    while (!work.empty()) {
        auto [it,state]=work.back();
        work.pop_back();
        for (;;) {
            if (!budget) return;
            --budget;
            const auto &[ip,op]=*it;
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
                state.step(image,ip,op);
                if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!op.direct) return;
                    if (op.destination) {
                        if (!op.destination->incoming) return;
                        work.emplace_back(code.ops.find(*op.direct),state);
                    }
                    if (kind==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) break;
        }
    }
    for (auto &row:body.rows) {
        if (row.kind!=BodyRowKind::CallSetup) continue;
        auto setup=code.ops.find(row.rva);
        const auto &call=points[row.op->flow_index];
        if (!call.reached) continue;
        for (unsigned i=0;i<row.count;++i,++setup) {
            const auto &op=setup->second;
            if (!register_copy(op) || op.names || op.ops[0].reg.value==op.ops[1].reg.value) continue;
            const auto copy=call.before.regs[full(op.ops[0].reg.value)-ZYDIS_REGISTER_RAX];
            const auto index=copy&Copies::slot;
            if (!index || ((copy&Copies::narrow) && op.ops[0].size==64) ||
                args[index-1]==full(op.ops[1].reg.value)) continue;
            row.entry_inputs|=index<<(3*i);
            if (copy&Copies::saved) row.saved_input=true;
        }
    }
}

struct Signature {
    std::string name;
    std::array<unsigned,6> widths{};
    unsigned count=0,result_bits=0;
    bool linked_cpp=false;
};

// Cross-check the declared integer slots against actual reads before the
// first branch or call. A same-name clone may have specialized its ABI.
// An unread slot in this prefix keeps the explicit snapshot instead.
bool consumes(const Image &image,U32 target,unsigned need,unsigned possible) {
    auto bytes=image.at(target,true);
    if (auto range=image.function_range(target)) {
        if (range->first!=target || range->second<=target) return false;
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),range->second-target));
    } else {
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),image.inferred_length(target,240)));
    }
    unsigned defined=0,seen=0;
    for (unsigned n=0;n<16 && !bytes.empty();++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,ops)))
            break;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_RET ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL ||
            ins.meta.category==ZYDIS_CATEGORY_SYSRET || terminal_instruction(ins,image.pe.subsystem)) break;
        bytes=bytes.subspan(ins.length);
        if (address_hint(ins)) continue;
        const bool clear=ins.operand_count_visible==2 &&
            (ins.mnemonic==ZYDIS_MNEMONIC_XOR || ins.mnemonic==ZYDIS_MNEMONIC_SUB) &&
            ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            ops[0].reg.value==ops[1].reg.value;
        unsigned reads=0,writes=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &v=ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) reads|=inputs(v);
            else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (!clear && (v.actions&ZYDIS_OPERAND_ACTION_READ)) reads|=bit(v.reg.value);
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) writes|=bit(v.reg.value);
            }
        }
        seen|=reads&possible&~defined;
        defined|=writes;
    }
    return seen==need;
}

Signature signature(const Image &image,U32 target) {
    if (image.at(target,true).empty() || (!image.sysv_abi() && image.vectorcall_entry(target)) ||
        !import_thunk_name(image,target).empty()) return {};
    const Project *info=image.project.get();
    std::unique_ptr<Project> automatic;
    if (!info || !info->typed(target)) {
        automatic=Project::automatic(image,target);
        if (!automatic) return {};
        info=automatic.get();
    }
    Signature result;
    for (unsigned i=0;i<=slots(image).size();++i) {
        const unsigned w=info->parameter(target,i).bits;
        if (!w) break;
        if (i>=slots(image).size() || (w!=32 && w!=64)) return {};
        result.widths[i]=w;
        ++result.count;
    }
    const bool pdb=automatic && automatic->from_pdb();
    result.name=image.display_name(target,automatic ? 256 : 96);
    if (automatic && automatic->linkage()) {
        // The automatic signature belongs to this exact entry. Reject a
        // missing or ambiguous symbol, clone suffix, or user label.
        if (result.name.empty() || result.name!=*automatic->linkage() ||
            (image.project && !image.project->label(target).empty()))
            return {};
        result.name=info->label(target);
        result.linked_cpp=true;
    } else if (result.name.empty()) {
        if (pdb && !image.export_aliases(target).empty()) return {};
        result.name=info->label(target);
    } else if (result.name!=info->label(target)) {
        std::string_view alias=result.name;
        if (alias.starts_with("sym:")) alias.remove_prefix(4);
        else if (alias.starts_with("export:")) alias.remove_prefix(7);
        if (alias!=info->label(target)) {
            if (!pdb || !image.pdb ||
                (image.project && !image.project->label(target).empty()) ||
                !image.pdb->matches_public(image,target,alias,info->label(target))) return {};
            result.name=info->label(target);
            result.linked_cpp=true;
        }
    }
    unsigned required=0,possible=0;
    for (auto r:slots(image)) possible|=bit(r);
    for (auto r:slots(image).first(result.count)) required|=bit(r);
    if (!required || !consumes(image,target,required,possible)) return {};
    result.result_bits=info->return_width(target);
    return result;
}

struct KnownCalls {
    const Image &image;
    FunctionCode &code;
    const bool scalar_result;
    std::map<U32,Signature> cache;
    unsigned checks=64;
    void bind(std::span<const BodyRow> assigned,const BodyRow &call) {
        if (!call.op->direct || call.op->no_return || (!code.automatic_types && !image.project)) return;
        const auto target=*call.op->direct;
        auto known=cache.find(target);
        if (known==cache.end()) {
            if (cache.size()>=12) return;
            known=cache.emplace(target,signature(image,target)).first;
        }
        const auto &sig=known->second;
        if (sig.name.empty() || sig.count<assigned.size() || checks<sig.count) return;
        const auto args=slots(image).first(sig.count);
        for (const auto &row:assigned) {
            const auto &op=*row.op;
            const auto it=std::find(args.begin(),args.end(),full(op.ops[0].reg.value));
            if (it==args.end()) return;
            const auto width=sig.widths[it-args.begin()];
            if (op.ops[0].size!=width && !(zero(op) && width==64)) return;
        }
        // A direct callee may preserve temporary registers even when the ABI
        // permits a clobber. Keep the assignment unless all continuations
        // lose this particular value before reading it.
        unsigned omit=0;
        for (const auto &row:assigned) {
            --checks;
            const auto reg=row.op->ops[0].reg.value;
            if (dead_from(image,code,call.rva+call.op->ins.length,reg,scalar_result)) omit|=bit(reg);
        }
        // Keep every observable assignment and memory acquisition in order.
        // A conventional invocation orders arguments by slot, so decline it
        // if doing so would reverse two of those operations.
        unsigned ordered=0,wide=0;
        for (const auto &row:assigned) {
            const auto &op=*row.op;
            const auto reg=full(op.ops[0].reg.value);
            if ((omit&bit(reg)) &&
                (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA || op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY)) continue;
            const auto index=static_cast<unsigned>(std::find(args.begin(),args.end(),reg)-args.begin());
            if (ordered>index) return;
            ordered=index+1;
        }
        for (unsigned i=0;i<sig.count;++i) if (sig.widths[i]==64) wide|=1u<<i;
        auto &site=code.known_calls[call.rva];
        site.name=sig.name;
        site.linked_cpp=sig.linked_cpp;
        site.omit=omit;
        site.count=sig.count;
        site.wide=wide;
        site.result_bits=static_cast<std::uint8_t>(sig.result_bits);
    }
};

// Short, terminated read-only bytes can explain an address load. Keep
// its original address and avoid inferring the pointed-to type. Choose the
// first occurrence once for the whole function, independently of paging.
struct Previews {
    std::array<U32,8> used{};
    unsigned count=0,probes=16;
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
            if (literal.empty() || literal.size()>18 ||
                std::none_of(literal.begin(),literal.end(),[](unsigned char c) {
                    return (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9') || c>=128;
                })) continue;
            used[count++]=*addr;
            row.preview_input=i+1;
            break;
        }
    }
};
} // namespace

void fold_call_sites(const Image &image,FunctionCode &code,FunctionBody &body,U32 entry) {
    if (code.fragment || code.overlap || !code.local_branches_known()) return;
    unsigned possible=0;
    for (auto reg:slots(image)) possible|=bit(reg);
    // Only the caller's own automatic integer/pointer result excludes a
    // secondary RDX return. A user alias or target declaration cannot do so.
    const bool scalar=code.automatic_types && code.automatic_types->return_width(entry) &&
                       (image.sysv_abi() || !image.vectorcall_entry(entry));
    KnownCalls known{image,code,scalar,{}};
    const bool untyped=!image.project && !code.automatic_types;
    U32 last_copy=0;
    Previews previews;
    auto &rows=body.rows;
    std::size_t out=0;
    body.has_short_assembly=false;
    for (std::size_t i=0;i<rows.size();++i) {
        auto &row=rows[i];
        if (row.region==RegionForm::None && (row.kind==BodyRowKind::Statement || row.kind==BodyRowKind::ShortAssembly) &&
            row.op->ins.mnemonic==ZYDIS_MNEMONIC_CALL && out) {
            const auto prior=std::span(rows).first(out);
            if (const auto count=setup(image,prior,row,possible,untyped)) {
                const auto assigned=prior.last(count);
                row.entry_inputs=0;
                if (untyped) {
                    previews.select(image,assigned,row);
                    if (std::any_of(assigned.begin(),assigned.end(),[](const auto &r) {
                        return register_copy(*r.op);
                    })) last_copy=std::max(last_copy,row.rva);
                } else known.bind(assigned,row);
                out-=count;
                row.rva=rows[out].rva;
                row.kind=BodyRowKind::CallSetup;
                row.count=static_cast<std::uint8_t>(count);
            }
        }
        body.has_short_assembly|=row.kind==BodyRowKind::ShortAssembly;
        if (out!=i) rows[out]=std::move(row);
        ++out;
    }
    rows.resize(out);
    if (last_copy) entry_copies(image,code,body,entry,last_copy);
}

std::string render_call_site(const Image &image,const FunctionCode &code,const BodyRow &row,
                             bool compact,RenderStatement statement) {
    auto begin=code.ops.find(row.rva);
    const auto ip=std::next(begin,row.count)->first;
    auto known=code.known_calls.find(ip);
    if (known!=code.known_calls.end() && !known->second.count) known=code.known_calls.end();
    // Up to six GPRs and one additional explicit assignment.
    std::array<std::string,7> values;
    for (unsigned i=0;i<row.count;++i,++begin) {
        const auto &[at,op]=*begin;
        if (const auto origin=(row.entry_inputs>>(3*i))&Copies::slot) {
            auto source=slots(image)[origin-1];
            if (op.ops[0].size==32) source=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,ZydisRegisterGetId(source));
            values[i]=std::string(ZydisRegisterGetString(op.ops[0].reg.value))+
                      (compact ? "=entry." : " = entry.")+ZydisRegisterGetString(source);
            continue;
        }
        const bool omit=known!=code.known_calls.end() && (known->second.omit&bit(op.ops[0].reg.value));
        const bool stack=op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY;
        const bool brief=compact && !omit && !stack;
        auto input=statement(image,at,op,brief,false);
        if (!brief) input.pop_back();
        if (stack && compact)
            if (const auto eq=input.find(" = ");eq!=input.npos) input.replace(eq,3,"=");
        if (row.preview_input==i+1)
            if (const auto addr=xref::static_address(image,at,op.ins,op.ops[1]))
                input+=" /* "+image.literal(*addr)+" */";
        auto index=i;
        if (known!=code.known_calls.end()) {
            const auto reg=full(op.ops[0].reg.value);
            const auto args=slots(image);
            index=static_cast<unsigned>(std::find(args.begin(),args.end(),reg)-args.begin());
            if (omit) {
                // Statement supplies an exact-width RHS even in compact
                // mode. Drop only the leading destination of this copy.
                if (const auto eq=input.find(" = ");eq!=input.npos) input.erase(0,eq+3);
                if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ops[0].size==32)
                    input="u32("+input+")";
            }
        }
        values[index]=std::move(input);
    }
    std::string joined;
    const unsigned count=known==code.known_calls.end() ? row.count : known->second.count;
    for (unsigned i=0;i<count;++i) {
        if (i) joined+=compact ? "," : ", ";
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
        if (site.linked_cpp && compact) {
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
        if (site.linked_cpp && !compact) text+=" /* +0x"+hex_rva(*row.op->direct)+" */";
    } else {
        text=statement(image,ip,*row.op,compact,row.repeated_call);
        if (compact) text+=" ["+joined+"]";
        else {
            // A named import thunk has a trailing symbol comment.
            const auto suffix=text.ends_with(");") ? text.size()-2 : text.find("); /* ");
            text.insert(suffix,", "+joined);
        }
    }
    append_transfer(code.transfers,ip,text);
    return text;
}
} // namespace dfa::native
