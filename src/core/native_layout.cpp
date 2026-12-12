#include "native_project.hpp"
#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_stride.hpp"
#include <array>
#include <tuple>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
using View=std::string_view;
constexpr U32 Missing=UINT32_MAX;

unsigned slot(Reg r) {
    const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
    return full>=ZYDIS_REGISTER_RAX && full<=ZYDIS_REGISTER_R15 ? unsigned(full-ZYDIS_REGISTER_RAX) : 16;
}

struct Field {
    U32 ip;
    unsigned path,bits;
    std::int64_t delta;
    std::string label;
    unsigned read=0,write=0;
    bool pointer=false,overlap=false,storage=false;
    U32 first_read=Missing,first_write=Missing;
};
struct Path {
    std::string text;
    View record;
    U32 parent=Missing;
    unsigned depth=0;
    bool root=false;
    bool reference=false;
    unsigned input_bits=0;
    const Project *layout=nullptr;
    bool addressable() const {return !input_bits || input_bits==64;}
    std::string address() const {return reference ? "(&"+text+")" : text;}
    std::string select(const std::string &field) const {return text+(reference ? "." : "->")+field;}
};
struct Pointer {
    unsigned path=0;
    std::int64_t offset=0;
    U32 load=0;
    bool operator==(const Pointer &) const =default;
};
using State=std::array<Pointer,16>;
struct Edge { State state{}; unsigned arrivals=0,expected=0; };

std::string displacement(std::int64_t value) {
    return (value<0 ? "-0x" : "+0x")+hex_rva(value<0 ? std::uint64_t(0)-value : value);
}
std::string note(const Field &f,const Path &p) {
    std::string text=f.label.empty() ? p.address() : p.select(f.label)+" ";
    text+=displacement(f.delta);
    text+=f.read && f.write ? " read/write" : f.read ? " read" : " write";
    text+=std::to_string(f.bits);
    if (f.read && f.write && f.first_read!=f.first_write) {
        const bool later_write=f.first_write>f.first_read;
        text+=(later_write ? " write@+" : " read@+")+hex_rva(later_write ? f.first_write : f.first_read);
    }
    if (f.pointer) text+=" ptr";
    if (f.storage) text+=" union";
    if (f.overlap) text+=" overlap";
    return text;
}

void merge(State &a,const State &b) {
    for (unsigned i=0;i<a.size();++i) if (a[i]!=b[i]) a[i]={};
}

void arrive(Edge &e,const State &state) {
    if (!e.arrivals++) e.state=state;
    else merge(e.state,state);
}

using Iter=decltype(FunctionCode::ops)::iterator;
bool falls(const Image &image,const FunctionOp &op) {
    return !op.no_return && op.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
           !terminal_instruction(op.ins,image.pe.subsystem);
}

// Optimizers move cold arms past the return instruction and jump backwards
// to a shared continuation. Such a join is not necessarily a loop header.
// Schedule it after all predecessors. True cycles retain the loop analysis.
std::vector<Iter> forward_order(const Image &image,FunctionCode &code,U32 start,
                                const std::map<U32,Edge> &branches) {
    if (!code.back_edge || !code.jumps.empty() || !code.switches.empty() || !code.partial.empty() ||
        code.ops.begin()->first!=start || branches.contains(start)) return {};
    std::map<U32,unsigned> blocked;
    for (const auto &[ip,edge]:branches) {
        auto it=code.ops.find(ip);
        if (it==code.ops.end() || it==code.ops.begin()) return {};
        const auto &[prev,op]=*std::prev(it);
        const bool adjacent=std::uint64_t(prev)+op.ins.length==ip && falls(image,op);
        blocked.emplace(ip,edge.expected+adjacent);
    }
    std::vector<Iter> order,ready{code.ops.begin()};
    order.reserve(code.ops.size());
    while (!ready.empty()) {
        auto it=ready.back();
        ready.pop_back();
        for (;;) {
            if (order.size()>=code.ops.size()) return {};
            const auto &[ip,op]=*it;
            order.push_back(it);
            if (op.destination && op.direct) {
                auto b=blocked.find(*op.direct);
                if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || b==blocked.end() || !b->second) return {};
                if (!--b->second) ready.push_back(code.ops.find(*op.direct));
            }
            if (!falls(image,op) || ++it==code.ops.end() || std::uint64_t(ip)+op.ins.length!=it->first) break;
            if (auto b=blocked.find(it->first);b!=blocked.end()) {
                if (!b->second) return {};
                if (--b->second) break;
            }
        }
    }
    if (order.size()!=code.ops.size()) return {};
    return order;
}
} // namespace

// The same access paths drive both typed operands in the body and the
// independent fields view. A second load through the same slot is a new
// pointer value, even though it contributes to the same observed layout.
void Project::bind(const Image &image,U32 entry,FunctionCode &code,const FieldCall *via) const {
    auto &output=code.observations.emplace();
    if (code.fragment || code.overlap || code.ops.empty()) return;
    const auto *fn=find(via ? via->caller : entry);
    const bool sysv=image.sysv_abi();
    if ((!sysv && image.vectorcall_entry(entry)) ||
        (image.is_elf() && image.has_entry() && entry==image.pe.entry_rva && !fn)) return;
    // A wrapper may see only a forward declaration. An independently typed
    // callee can have the definition, and casts scoped to its own registers.
    auto child_types=via && !source.empty() ? Project::automatic(image,entry) : nullptr;
    const auto *target_fn=child_types ? child_types->find(entry) : nullptr;
    const auto *local=via ? child_types.get() : this;

    std::vector<Field> fields;
    std::vector<Path> paths(1);
    std::map<std::tuple<unsigned,std::int64_t,unsigned>,unsigned> locations;
    std::map<unsigned,unsigned> children;
    std::map<std::pair<unsigned,View>,unsigned> casts;
    State state{};
    constexpr Reg win[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    constexpr Reg unix_regs[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                              ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    const auto inputs=sysv ? std::span<const Reg>(unix_regs) : std::span<const Reg>(win);
    for (unsigned i=0;i<inputs.size();++i) {
        const auto *arg=fn && i<fn->parameters.size() ? &fn->parameters[i] : nullptr;
        paths.push_back({arg ? arg->name : "arg"+std::to_string(i+1),arg ? arg->record() : View{},Missing,0,true,
                         arg && arg->reference(),arg ? arg->bits : 0u});
        if (via) {
            const auto &src=via->inputs[i];
            if (target_fn && (i>=target_fn->parameters.size() || target_fn->parameters[i].bits!=64)) continue;
            state[slot(inputs[i])]={src.argument,src.offset};
        } else if (arg || !fn || fn->result.type.empty()) state[slot(inputs[i])].path=i+1;
    }
    if (target_fn) for (unsigned i=0;i<std::min(inputs.size(),target_fn->parameters.size());++i) {
        const auto &arg=via->inputs[i];
        if (!arg.argument || arg.offset) continue;
        auto &root=paths[arg.argument];
        if (!root.record.empty() && root.record==target_fn->parameters[i].record() &&
            !records.contains(root.record) && child_types->records.contains(root.record))
            root.layout=child_types.get();
    }

    // Count edges independently of any folded comparison labels in a cached
    // body. An unknown switch input or back-edge discards ambiguous values.
    std::map<U32,Edge> forward;
    for (const auto &[ip,op]:code.ops)
        if (op.destination && op.direct && op.ins.meta.category!=ZYDIS_CATEGORY_CALL) ++forward[*op.direct].expected;
    for (const auto &[ip,table]:code.switches)
        table.each_transfer([&](U32 target,unsigned){++forward[target].expected;});
    for (const auto &[ip,targets]:code.jumps) for (auto target:targets) ++forward[target].expected;
    const auto order=forward_order(image,code,entry,forward);

    struct Array { Reg base,index; unsigned path,stride; };
    std::vector<Array> arrays;
    std::map<U32,unsigned> elements;
    std::multimap<U32,unsigned> heads;
    const auto element_record=[&](const Path &path,Reg index,unsigned stride)->View {
        // A pointer may advance by only half a record. Neither alignment nor
        // the offset of the last known field establishes sizeof(record).
        if (index==ZYDIS_REGISTER_NONE && !path.record.empty()) {
            const auto &sizes=path.layout ? path.layout->record_sizes : record_sizes;
            const auto size=sizes.find(path.record);
            if (size!=sizes.end() && size->second==stride) return path.record;
        }
        return {};
    };
    if (code.back_edge && order.empty()) for (const auto &walk:array_walks(image,code)) {
        if (walk.argument>(sysv ? 6u : 4u) || slot(walk.base)>=16) continue;
        const auto id=static_cast<unsigned>(arrays.size());
        unsigned path=0;
        if (walk.argument) {
            const auto initial=state[slot(inputs[walk.argument-1])];
            if (!initial.path || initial.offset) continue;
            const auto &root=paths[initial.path];
            if (!root.addressable()) continue;
            path=static_cast<unsigned>(paths.size());
            paths.push_back({root.address()+"[i*"+std::to_string(walk.stride)+"]",
                             element_record(root,walk.index,walk.stride),Missing,0,false,false,0,root.layout});
        } else heads.emplace(walk.head,id);
        arrays.push_back({walk.base,walk.index,path,walk.stride});
        for (U32 ip:walk.accesses) {
            auto [it,inserted]=elements.emplace(ip,id);
            if (!inserted) it->second=Missing;
        }
    }

    std::optional<U32> next=entry;
    // Exact local copies help debug builds. Forget a slot after an ambiguous
    // store, frame change, control-flow join or call, even for saved pointers.
    using Slot=std::pair<Reg,std::int64_t>;
    std::map<Slot,Pointer> saved;
    bool frame=false;
    unsigned call_budget=64;
    auto cursor=code.ops.begin();
    for (std::size_t n=0;n<code.ops.size();++n) {
        auto &[ip,op]=*(order.empty() ? cursor++ : order[n]);
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (!order.empty() && next && *next!=ip) {
            // A physical fall-through was deferred until its other input
            // arrived. Save it as one more predecessor of that join.
            if (auto dest=forward.find(*next);dest!=forward.end()) {
                ++dest->second.expected;
                arrive(dest->second,state);
            }
            next.reset();
        }
        if (auto found=forward.find(ip);found!=forward.end()) {
            const auto &edge=found->second;
            if (edge.expected==1 && (edge.arrivals || next==ip)) {
                // For a rotated loop the fall-through path is the back edge.
                const auto &initial=edge.arrivals ? edge.state : state;
                const auto [first,last]=heads.equal_range(ip);
                for (auto it=first;it!=last;++it) {
                    auto &array=arrays[it->second];
                    const auto pointer=initial[slot(array.base)];
                    if (!pointer.path || pointer.offset || !paths[pointer.path].addressable()) continue;
                    const auto &path=paths[pointer.path];
                    array.path=static_cast<unsigned>(paths.size());
                    paths.push_back({path.address()+"[i*"+std::to_string(array.stride)+"]",
                                     element_record(path,array.index,array.stride),path.parent,path.depth,
                                     false,false,0,path.layout});
                }
            }
            saved.clear();
            frame=false;
            if (edge.arrivals!=edge.expected) {
                unsigned candidates=0;
                if (next==ip && !edge.arrivals)
                    for (unsigned i=0;i<state.size();++i) if (state[i].path) candidates|=1u<<i;
                const auto live=candidates ? invariant_registers(image,code,ip,edge.expected,candidates) : 0;
                for (unsigned i=0;i<state.size();++i) if (!(live&(1u<<i))) state[i]={};
            } else if (next==ip) merge(state,edge.state);
            else state=edge.state;
            forward.erase(found);
        } else if (next!=ip) {
            state={};
            saved.clear();
            frame=false;
        }
        next=ip+ins.length;

        // Substitute only an intact, exact-width input read. In particular,
        // never turn a register update into an assignment to the parameter.
        if (fn && !fn->parameters.empty()) for (unsigned i=0;i<ins.operand_count_visible && i<2;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(v.reg.value)>=16 ||
                !(v.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                (v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH)) continue;
            const auto ptr=state[slot(v.reg.value)];
            if (!ptr.path || ptr.offset || paths[ptr.path].input_bits!=v.size) continue;
            auto &names=code.operand_names[ip];
            names.inputs[i]=paths[ptr.path].address();
            op.names=&names;
        }

        Pointer loaded{};
        const auto stack_slot=[&](const ZydisDecodedOperand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 && v.mem.segment==ZYDIS_REGISTER_SS &&
                   v.mem.index==ZYDIS_REGISTER_NONE && (v.mem.base==ZYDIS_REGISTER_RSP ||
                   (frame && v.mem.base==ZYDIS_REGISTER_RBP));
        };
        if (!saved.empty() && m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
            stack_slot(op.ops[1]) && op.ops[1].size==64) {
            const auto &mem=op.ops[1].mem;
            auto it=saved.find({mem.base,mem.disp.value});
            if (it!=saved.end()) loaded=it->second;
        }
        if (ins.address_width==64 && !address_hint(ins) && !bit_string_index(ins,op.ops))
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || stack_slot(v) ||
                (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) continue;
            const auto base=slot(v.mem.base);
            if (base>=16) continue;
            auto ptr=state[base];
            if (ptr.path && !paths[ptr.path].addressable()) ptr={};
            if (auto a=elements.find(ip);a!=elements.end() && a->second!=Missing) {
                const auto &array=arrays[a->second];
                if (array.base!=v.mem.base || array.index!=v.mem.index) continue;
                if (array.index==ZYDIS_REGISTER_NONE &&
                    (v.mem.disp.value<0 || v.mem.disp.value+std::int64_t(v.size/8)>array.stride)) continue;
                ptr={array.path};
            } else if (v.mem.index!=ZYDIS_REGISTER_NONE) {
                // A scale alone is not a record size. Show the live index
                // register for this instruction without merging other sites.
                if (!ptr.path || slot(v.mem.index)>=16 || v.mem.index==v.mem.base ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || m==ZYDIS_MNEMONIC_LEA) continue;
                const auto &path=paths[ptr.path];
                std::string index=ZydisRegisterGetString(v.mem.index);
                if (v.mem.scale>1) index+="*"+std::to_string(v.mem.scale);
                ptr.path=static_cast<unsigned>(paths.size());
                paths.push_back({path.address()+"["+index+"]",{},path.parent,path.depth});
            }
            if (!ptr.path) continue;
            const auto offset=ptr.offset+v.mem.disp.value;
            if (offset<INT32_MIN || offset>INT32_MAX) continue;
            if (m==ZYDIS_MNEMONIC_LEA && i==1 && op.ops[0].size==64) {
                loaded={ptr.path,offset,ptr.load};
                continue;
            }
            if (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !v.size || v.size>512 || v.size%8) continue;
            const bool reads=v.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
            const bool writes=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
            if (!reads && !writes) continue;
            unsigned within=0;
            const auto *table=paths[ptr.path].layout ? paths[ptr.path].layout : this;
            const auto *named=offset>=0 ? table->member(paths[ptr.path].record,static_cast<U32>(offset),v.size,within) : nullptr;
            if (!named && offset>=0 && paths[ptr.path].root && local && !local->aliases.empty()) {
                // Both variables must occupy this exact argument register for
                // the complete instruction. Do not extend a debug range to
                // copies, or silently change the formal parameter's type.
                View record;
                if (!ptr.offset) for (const auto &alias:local->aliases) {
                    if (alias.argument>=inputs.size()) continue;
                    if (via) {
                        const auto &src=via->inputs[alias.argument];
                        if (src.argument!=ptr.path || src.offset) continue;
                    } else if (alias.argument+1!=ptr.path) continue;
                    if (ip<alias.begin || std::uint64_t(ip)+ins.length>alias.end ||
                        alias.reg!=ZydisRegisterGetString(v.mem.base)) continue;
                    if (!record.empty() && record!=alias.record) { record={}; break; }
                    record=alias.record;
                }
                named=local->member(record,static_cast<U32>(offset),v.size,within);
                if (!named) record={};
                const auto key=std::tuple{ptr.path,static_cast<U32>(offset),unsigned(v.size)};
                auto [site,first]=code.field_casts.try_emplace(key,record);
                if (!first && site->second!=record) site->second.clear();
                if (named) {
                    auto [cast,fresh]=casts.emplace(std::pair{ptr.path,record},static_cast<unsigned>(paths.size()));
                    if (fresh) paths.push_back({"(("+std::string(record)+"*)"+paths[ptr.path].address()+")",
                                                record,Missing,0,true,false,0,local});
                    ptr.path=cast->second;
                }
            }
            const auto &path=paths[ptr.path];
            if (path.parent!=Missing) fields[path.parent].pointer=true;
            auto [pos,added]=locations.emplace(std::tuple{ptr.path,offset,unsigned(v.size)},static_cast<unsigned>(fields.size()));
            if (added) fields.push_back({ip,ptr.path,v.size,offset,named ? named->name : ""});
            auto &field=fields[pos->second];
            field.storage=named && named->storage();
            if (added && named && named->array_count) field.label+=named->subscript(within);
            else if (added && within) field.label+="["+displacement(within)+"]";
            field.ip=std::min(field.ip,ip);
            field.read+=reads;
            field.write+=writes;
            if (reads) field.first_read=std::min(field.first_read,ip);
            if (writes) field.first_write=std::min(field.first_write,ip);
            if (named && (path.root || !ptr.offset)) {
                const auto expr=path.root ? path.select(named->name) :
                    std::string(ZydisRegisterGetString(v.mem.base))+"->"+named->name;
                auto &names=code.operand_names[ip];
                names.field=named->access(expr,v.size,within);
                op.names=&names;
            }
            if (m==ZYDIS_MNEMONIC_MOV && i==1 && v.size==64 && path.depth<4 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64) {
                auto [child,fresh]=children.emplace(pos->second,static_cast<unsigned>(paths.size()));
                if (fresh) {
                    auto text=named ? named->access(path.select(named->name),v.size,within) :
                        "*("+path.address()+displacement(offset)+")";
                    paths.push_back({std::move(text),named ? named->record() : View{},pos->second,path.depth+1,
                                     false,false,0,path.layout});
                }
                loaded={child->second,0,ip};
            }
        }

        // Wrappers often pass a pointer on without touching it. Save just
        // the live input registers at a direct transfer. Discovery of the
        // callee is deferred to an explicit, otherwise empty fields query.
        if (!via && fields.empty() && code.partial.empty() && op.direct && !op.destination &&
            (m==ZYDIS_MNEMONIC_CALL || m==ZYDIS_MNEMONIC_JMP) &&
            (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR ||
             (m==ZYDIS_MNEMONIC_JMP && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_SHORT))) {
            FieldCall call{entry,ip,*op.direct};
            bool any=false;
            for (unsigned i=0;i<inputs.size();++i) {
                const auto arg=state[slot(inputs[i])];
                if (!arg.path || arg.path>inputs.size() || !paths[arg.path].addressable()) continue;
                call.inputs[i]={arg.path,static_cast<std::int32_t>(arg.offset)};
                any=true;
            }
            if (any) {
                auto prior=std::find_if(code.field_calls.begin(),code.field_calls.end(),[&](const auto &other) {
                    return other.target==call.target && other.inputs==call.inputs;
                });
                if (prior!=code.field_calls.end()) {
                    ++prior->sites;
                    prior->ip=std::min(prior->ip,ip);
                } else if (code.field_calls.size()<8) code.field_calls.push_back(call);
                else code.field_limit=true;
            }
        }
        if (m==ZYDIS_MNEMONIC_CALL) {
            saved.clear();
            for (unsigned i=0;i<state.size();++i) {
                auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+i);
                if (!state[i].path || nonvolatile_gpr(reg,sysv)) continue;
                if (op.direct && call_budget) {
                    --call_budget;
                    if (direct_call_preserves(image,ip,ins,reg)) continue;
                }
                state[i]={};
            }
            // A fresh return value in the callee is not derived from any
            // forwarded argument. It can be shown only in that callee's view.
            if (!via && op.direct) {
                if (const auto *callee=find(*op.direct);callee && !callee->result.record().empty()) {
                    state[0]={static_cast<unsigned>(paths.size()),0,ip};
                    paths.push_back({"rax@"+hex_rva(ip),callee->result.record()});
                }
            }
            if (op.no_return) next.reset();
            continue;
        }

        Pointer moved{};
        const bool assign=ins.operand_count_visible>=2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                          (op.ops[0].size==64 || (op.ops[0].size==32 && m==ZYDIS_MNEMONIC_MOV)) &&
                          slot(op.ops[0].reg.value)<16;
        if (assign) {
            const auto &src=op.ops[1];
            if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(src.reg.value)<16) {
                moved=state[slot(src.reg.value)];
                if (op.ops[0].size==32 && paths[moved.path].addressable()) moved={};
            }
            else if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_LEA) moved=loaded;
            else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                moved=state[slot(op.ops[0].reg.value)];
                const auto distance=static_cast<std::int32_t>(src.imm.value.u);
                moved.offset+=m==ZYDIS_MNEMONIC_ADD ? std::int64_t(distance) : -std::int64_t(distance);
                if (moved.offset<INT32_MIN || moved.offset>INT32_MAX) moved={};
            }
        }
        // Inspect implicit writes as well. For example CDQ overwrites RDX
        // without mentioning it among the visible operands.
        if (!saved.empty() || std::any_of(state.begin(),state.end(),[](auto p){return p.path!=0;})) {
            const auto bytes=image.at(ip,true);
            ZydisDecodedInstruction full;
            ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
            if (bytes.empty() || !ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
                    bytes.size(),&full,operands)) || full.length!=ins.length) {
                state={};
                moved={};
                saved.clear();
                frame=false;
            } else for (unsigned i=0;i<full.operand_count;++i) {
                const auto &v=operands[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(v.reg.value)<16) {
                    const auto r=slot(v.reg.value);
                    state[r]={};
                    if (r==slot(ZYDIS_REGISTER_RBP) || r==slot(ZYDIS_REGISTER_RSP)) {
                        saved.clear();
                        if (r==slot(ZYDIS_REGISTER_RBP))
                            frame=m==ZYDIS_MNEMONIC_MOV && v.reg.value==ZYDIS_REGISTER_RBP &&
                                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==ZYDIS_REGISTER_RSP;
                    }
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (!stack_slot(v) || !v.size || v.size%8) {
                        saved.clear();
                        continue;
                    }
                    const auto offset=v.mem.disp.value;
                    if (!saved.empty() && saved.begin()->first.first!=v.mem.base) saved.clear();
                    const auto first=saved.lower_bound({v.mem.base,offset-7});
                    saved.erase(first,saved.lower_bound({v.mem.base,offset+v.size/8}));
                    if (!i && m==ZYDIS_MNEMONIC_MOV && v.size==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        slot(op.ops[1].reg.value)<16 && saved.size()<64) {
                        const auto ptr=state[slot(op.ops[1].reg.value)];
                        if (ptr.path) saved[{v.mem.base,offset}]=ptr;
                    }
                }
            }
        }
        if (assign && moved.path) state[slot(op.ops[0].reg.value)]=moved;
        const auto kind=ins.meta.category;
        if ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
            op.direct && (*op.direct>ip || !order.empty()) && op.destination) {
            arrive(forward[*op.direct],state);
        }
        if (!falls(image,op)) next.reset();
    }

    // Report overlaps instead of selecting a union member or extending a
    // field to cover a wider vectorized load. Each width remains auditable.
    auto furthest=locations.end();
    for (auto it=locations.begin();it!=locations.end();++it) {
        auto &current=fields[it->second];
        if (furthest!=locations.end()) {
            auto &previous=fields[furthest->second];
            const auto end=previous.delta+previous.bits/8;
            if (previous.path==current.path && current.delta<end) {
                previous.overlap=current.overlap=true;
                if (current.delta+current.bits/8<=end) continue;
            }
        }
        furthest=it;
    }
    for (const auto &field:fields)
        output.push_back({field.ip,note(field,paths[field.path])});
    if (!order.empty())
        std::stable_sort(output.begin(),output.end(),[](const auto &a,const auto &b){return a.rva<b.rva;});
    if (!output.empty()) {
        code.field_calls.clear();
        code.field_limit=false;
    }
}
} // namespace dfa::native
