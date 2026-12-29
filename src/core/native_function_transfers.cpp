#include "native_function.hpp"
#include "native_call_predecessors.hpp"
#include "native_dispatch_targets.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_flow.hpp"
#include "native_pointer_returns.hpp"

namespace dfa::native {
void CallPredecessors::index(std::uint32_t entry,std::span<const FlowInstruction> ops,
                             const std::map<std::uint32_t,SwitchTable> &switches,const JumpEdges &jumps,
                             std::span<const std::uint32_t> indirect_calls) {
    if (!entries.empty()) return;
    entries.push_back(entry);
    entries.insert(entries.end(),indirect_calls.begin(),indirect_calls.end());
    for (const auto &op:ops) {
        if (op.target==UINT32_MAX) continue;
        if (op.flow==Flow::Call) entries.push_back(op.target);
        else if (op.flow==Flow::Jump || op.flow==Flow::Conditional)
            edges.push_back((std::uint64_t(op.target)<<32)|op.ip);
    }
    for (const auto &[ip,table]:switches)
        table.each_transfer([&](auto target,unsigned){edges.push_back((std::uint64_t(target)<<32)|ip);});
    for (const auto &[ip,targets]:jumps)
        for (auto target:targets) edges.push_back((std::uint64_t(target)<<32)|ip);
    std::sort(entries.begin(),entries.end());
    std::sort(edges.begin(),edges.end());
    edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
}

// A long straight-line body costs no more address entries than a short
// one. Charge branches and calls, including physical switch destinations.
// A refused window index must not rescan a dense body at every call site.
bool CallPredecessors::prepare_window(std::uint32_t entry,const FlowListing &graph) {
    if (!entries.empty()) return true;
    if (window_limited) return false;
    window_limited=true;
    std::size_t room=65536;
    for (const auto &[ip,table]:graph.switches) {
        const auto n=table.aliases.empty() ? table.targets.size() : table.aliases.size();
        if (n>room) return false;
        room-=n;
    }
    for (const auto &[ip,dest]:graph.jumps) {
        if (dest.size()>room) return false;
        room-=dest.size();
    }
    if (graph.ops.size()>room) for (const auto &op:graph.ops) {
        if (op.target==UINT32_MAX) continue;
        if (!room) return false;
        --room;
    }
    index(entry,graph.ops,graph.switches,graph.jumps,graph.call_entries);
    window_limited=false;
    return true;
}

namespace {
struct LocalPredecessors : CallPredecessors {
    struct Incoming {
        std::uint32_t first=0;
        std::uint8_t count=0,previous=0;
        mutable std::uint8_t root=0;
    };
    struct Run {
        std::uint32_t base=0,length=0,offset=0;
    };
    mutable Run hot;
    mutable std::vector<Run> runs;
    mutable std::vector<Incoming> incoming;
    mutable std::pair<std::uint32_t,std::uint32_t> interior{};
    mutable unsigned probes=0;

    Incoming *record_at(std::uint32_t ip) const {
        if (ip-hot.base>=hot.length) {
            if (runs.empty()) return nullptr;
            const auto it=std::upper_bound(runs.begin(),runs.end(),ip,
                [](auto key,const Run &run) { return key<run.base; });
            if (it==runs.begin() || ip-it[-1].base>=it[-1].length) return nullptr;
            hot=it[-1];
        }
        return &incoming[hot.offset+(ip-hot.base)];
    }

    // A compiler can put a cold arm into a distant section. Keep direct
    // lookups inside each piece, without allocating a table over the gap.
    void cache_edges(std::span<const FlowInstruction> ops) const {
        if (ops.empty() || edges.size()>UINT32_MAX) return;
        const auto base=ops.front().ip;
        auto length=std::uint64_t(ops.back().ip)-base+1;
        const auto limit=std::min<std::size_t>(ops.size()*8,4*1024*1024);
        if (length>limit) {
            std::vector<Run> pieces;
            length=0;
            auto first=base;
            for (std::size_t i=1;i<=ops.size();++i) {
                if (i<ops.size() && ops[i].ip-ops[i-1].ip<=64) continue;
                const auto size=std::uint64_t(ops[i-1].ip)-first+1;
                if (size>limit-length || pieces.size()==256) return;
                pieces.push_back({first,static_cast<std::uint32_t>(size),static_cast<std::uint32_t>(length)});
                length+=size;
                if (i<ops.size()) first=ops[i].ip;
            }
            runs=std::move(pieces);
            hot=runs.front();
        } else hot={base,static_cast<std::uint32_t>(length),0};
        incoming.resize(static_cast<std::size_t>(length));
        for (std::size_t i=1;i<ops.size();++i) {
            const auto &prev=ops[i-1];
            if (!prev.stops() && ops[i].ip-prev.ip>=prev.length)
                if (auto *rec=record_at(prev.ip+prev.length)) rec->previous=prev.length;
        }
        for (std::size_t i=0;i<edges.size();++i) {
            auto *rec=record_at(static_cast<std::uint32_t>(edges[i]>>32));
            if (!rec) continue;
            if (!rec->count) rec->first=static_cast<std::uint32_t>(i);
            if (rec->count<=64) ++rec->count;
        }
    }
    LocalPredecessors(std::uint32_t entry,std::span<const FlowInstruction> ops,
                      const std::map<std::uint32_t,SwitchTable> &switches,const JumpEdges &jumps,
                      std::span<const std::uint32_t> indirect_calls={},CallPredecessors saved={})
        :CallPredecessors(std::move(saved)) {
        index(entry,ops,switches,jumps,indirect_calls);
    }
    // Save a long walk per call in generated visitors. Only accept an
    // unconditional copy in a straight-line prologue, with no redefinition
    // in the body. POP is harmless only in an uninterrupted exit sequence.
    void saved_inputs(const Image &image,std::span<const FlowInstruction> ops,xref::TransferPaths &paths) const {
        if (ops.empty() || image.symbols || !std::binary_search(entries.begin(),entries.end(),ops.front().ip) ||
            image.go_code(ops.front().ip)) return;
        const auto fn=image.function_range(ops.front().ip);
        if (!fn || fn->first!=ops.front().ip || ops.back().ip>=fn->second ||
            (image.pe.entry_rva>fn->first && image.pe.entry_rva<fn->second)) return;
        const auto extra=std::upper_bound(entries.begin(),entries.end(),fn->first);
        if (extra!=entries.end() && *extra<fn->second) return;
        const auto edge=std::lower_bound(edges.begin(),edges.end(),std::uint64_t(fn->first)<<32);
        const auto first_target=edge==edges.end() ? UINT32_MAX : static_cast<std::uint32_t>(*edge>>32);
        decltype(paths.saved_inputs) inputs{};
        unsigned clean=(1u<<1)|(1u<<2)|(1u<<8)|(1u<<9);
        bool prologue=true;
        unsigned active=0;
        auto next=fn->first;
        for (std::size_t i=0;i<ops.size();++i) {
            const auto &op=ops[i];
            prologue &= op.ip==next && op.ip<first_target && op.flow==Flow::Next;
            if (!prologue && !active) return;
            next=op.ip+op.length;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(op.ip,true),ins,v) || ins.length!=op.length) return;
            for (unsigned j=0;j<ins.operand_count;++j) {
                if (v[j].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto dst=gpr_number(v[j].reg.value);
                if (dst<0) continue;
                clean&=~(1u<<dst);
                if (!win64_nonvolatile_gpr(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+dst))) continue;
                if (prologue && !j && ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].size==64 &&
                    v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v[1].reg.value)==ZYDIS_REGCLASS_GPR64) {
                    const auto src=ZydisRegisterGetId(v[1].reg.value);
                    if (src<16 && (clean&(1u<<src))) {
                        inputs[dst]={next,src};
                        active|=1u<<dst;
                        continue;
                    }
                }
                if (!(active&(1u<<dst))) continue;
                if (!j && ins.mnemonic==ZYDIS_MNEMONIC_POP) {
                    auto n=i+1;
                    while (n<ops.size() && ops[n].ip==ops[n-1].ip+ops[n-1].length && n-i<=16 &&
                           ops[n].flow==Flow::Next) ++n;
                    if (n<ops.size() && ops[n].ip==ops[n-1].ip+ops[n-1].length && ops[n].flow==Flow::Stop) continue;
                }
                active&=~(1u<<dst);
                inputs[dst]={};
            }
        }
        paths.saved_inputs=inputs;
    }
    // A compiler may merge the final register JMP of many dispatches.
    // Check each incoming leg against the same complete immutable byte
    // table without growing the general value walk or its edge budget.
    bool shared_dispatch(const Image &image,xref::FilePointers &slots,std::span<const FlowInstruction> ops,
                         const xref::TransferPaths &paths,std::uint32_t site,xref::PointerSource input,
                         xref::TransferTargets &result) const {
        if (input.reg<0 || input.stack || paths.root(site) || !result.imports.empty()) return false;
        const auto key=std::uint64_t(site)<<32;
        auto first=std::lower_bound(edges.begin(),edges.end(),key);
        const auto last=std::upper_bound(first,edges.end(),key|UINT32_MAX);
        const bool fallthrough=paths.previous(site)!=0;
        if (last-first<(fallthrough ? 1 : 2) || last-first>512) return false;
        // Limit each proof to a straight prefix ending at the dispatch.
        // Only site itself may have siblings, which we check separately.
        auto leg=paths;
        leg.decoded=nullptr;
        leg.predecessors=[&](auto ip,const auto &) {
            if (ip==site) return true;
            bool branch=false;
            return paths.predecessors(ip,[&](auto){branch=true;}) && !branch;
        };
        xref::TransferTargets joined;
        auto check=[&](std::uint32_t ip) {
            auto value=leg.resolve(image,slots,ip,input);
            if (!value.complete || !value.byte_table || !value.imports.empty()) return false;
            if (!joined.byte_table) joined=std::move(value);
            else if (joined.byte_table!=value.byte_table) return false;
            return true;
        };
        if (fallthrough && !check(site)) return false;
        for (;first!=last;++first) {
            const auto ip=static_cast<std::uint32_t>(*first);
            const auto at=std::ranges::lower_bound(ops,ip,{},&FlowInstruction::ip);
            if (at==ops.end() || at->ip!=ip || at->flow!=Flow::Jump || at->target!=site ||
                !check(ip)) return false;
        }
        for (auto value:result.values)
            if (!std::binary_search(joined.values.begin(),joined.values.end(),value)) return false;
        result=std::move(joined);
        return true;
    }
    xref::TransferPaths paths(const Image &image,std::span<const FlowInstruction> ops) const {
        return {
            [this,ops](std::uint32_t ip)->unsigned {
                // A single site can traverse a large loop. Pay for the
                // dense predecessor map only when the walk lasts, and
                // never expand a large listing just for a single probe.
                if (incoming.empty() && ops.size()>=32 && ops.size()<=4096 && ++probes==64)
                    cache_edges(ops);
                if (const auto *rec=record_at(ip)) return rec->previous;
                const auto it=std::lower_bound(ops.begin(),ops.end(),ip,[](const auto &op,auto key){return op.ip<key;});
                if (it==ops.begin() || it[-1].stops() || ip-it[-1].ip!=it[-1].length) return 0;
                return it[-1].length;
            },
            [this,&image](std::uint32_t ip) {
                const auto *memo=record_at(ip);
                if (memo && memo->root) return memo->root==1;
                bool root=std::binary_search(entries.begin(),entries.end(),ip) || ip==image.pe.entry_rva;
                if (!root) root=image.runtime_start(ip,interior);
                if (memo) memo->root=root ? 1 : 2;
                return root;
            },
            [this](std::uint32_t ip,const auto &visit) {
                if (const auto *rec=record_at(ip)) {
                    for (unsigned i=0;i<rec->count && i<64;++i)
                        visit(static_cast<std::uint32_t>(edges[rec->first+i]));
                    return rec->count<=64;
                }
                auto it=std::lower_bound(edges.begin(),edges.end(),std::uint64_t(ip)<<32);
                for (unsigned n=0;it!=edges.end() && (*it>>32)==ip;++it) {
                    if (++n>64) return false;
                    visit(static_cast<std::uint32_t>(*it));
                }
                return true;
            }
        };
    }
};

// For JMP [base+index*scale+disp] the effective address is already
// visible. Only name the base if all incoming paths agree on its entry
// register or the exact load. Never treat that fact as a destination.
std::string indexed_jump_base(const Image &image,const xref::TransferPaths &paths,
                              std::uint32_t entry,std::uint32_t site,ZydisRegister base) {
    if (image.is_elf() || image.go_code(site) || base==ZYDIS_REGISTER_NONE) return {};
    const auto owner=image.function_range(site);
    if (!owner || owner->first!=entry) return {};
    struct Copy {
        std::uint32_t ip;
        ZydisRegister reg;
        bool operator==(const Copy &) const = default;
    };
    std::array<Copy,64> work{{{site,base}}};
    unsigned end=1;
    bool abi=false;
    std::optional<Copy> source;
    auto agree=[&](Copy value) {
        if (source && *source!=value) return false;
        source=value;
        return true;
    };
    for (unsigned i=0;i<end;++i) {
        const auto [at,reg]=work[i];
        bool found=paths.root(at);
        if (found && (at!=entry || (reg!=ZYDIS_REGISTER_RCX && reg!=ZYDIS_REGISTER_RDX &&
            reg!=ZYDIS_REGISTER_R8 && reg!=ZYDIS_REGISTER_R9) ||
            !agree({entry,reg}))) return {};
        bool valid=true;
        auto step=[&](std::uint32_t before) {
            if (!valid) return;
            found=true;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (before<entry || before>=at || !intel_decoder().read_data(image.at(before,true),ins,v)) {
                valid=false; return;
            }
            const auto kind=ins.meta.category;
            if (kind==ZYDIS_CATEGORY_CALL) {
                if (!win64_nonvolatile_gpr(reg)) { valid=false; return; }
                abi=true;
            } else if (kind==ZYDIS_CATEGORY_INTERRUPT || kind==ZYDIS_CATEGORY_SYSCALL ||
                       kind==ZYDIS_CATEGORY_SYSTEM || kind==ZYDIS_CATEGORY_SYSRET || kind==ZYDIS_CATEGORY_RET) {
                valid=false; return;
            }
            auto prior=reg;
            for (unsigned j=0;j<ins.operand_count;++j) {
                if (v[j].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                    gpr_number(v[j].reg.value)!=gpr_number(reg)) continue;
                if (j || ins.mnemonic!=ZYDIS_MNEMONIC_MOV || v[0].size!=64) { valid=false; return; }
                if (xref::indexed_pointer(ins,v[1])) {
                    valid=agree({before,ZYDIS_REGISTER_NONE});
                    return;
                }
                if (v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    ZydisRegisterGetClass(v[1].reg.value)!=ZYDIS_REGCLASS_GPR64) { valid=false; return; }
                prior=v[1].reg.value;
            }
            const Copy next{before,prior};
            if (std::find(work.begin(),work.begin()+end,next)!=work.begin()+end) return;
            if (end==work.size()) { valid=false; return; }
            work[end++]=next;
        };
        if (const auto len=paths.previous(at)) step(at-len);
        if (!paths.predecessors(at,step) || !found || !valid) return {};
    }
    if (!source) return {};
    auto text=std::string(" ; ")+ZydisRegisterGetString(base);
    if (source->reg==ZYDIS_REGISTER_NONE) text+=" loaded @+0x"+hex_rva(source->ip);
    else text+=std::string("=entry.")+ZydisRegisterGetString(source->reg);
    if (abi) text+=" (ABI)";
    return text;
}
} // namespace

std::uint64_t conditional_successor_rows(const Image &image,std::span<const FlowInstruction> arm,
        std::uint32_t entry,std::uint32_t load,std::uint32_t base,ZydisRegister table,ZydisRegister selector) {
    const LocalPredecessors index(entry,arm,{},{});
    return index.paths(image,arm).successor_rows(image,entry,load,base,table,selector);
}

CallbackNotes callback_notes(const Image &image,std::uint32_t entry,const FlowListing &code,
                             std::span<const std::uint32_t> sites,CallCases *cases) {
    CallPredecessors scratch;
    return callback_page(image,entry,code,sites,scratch,false,cases);
}

CallbackNotes callback_page(const Image &image,std::uint32_t entry,const FlowListing &code,
                            std::span<const std::uint32_t> sites,CallPredecessors &saved,bool more,
                            CallCases *cases,std::span<CallCases> batch) {
    CallbackNotes notes;
    if (!batch.empty() && batch.size()!=sites.size()) return notes;
    const bool conditional_only=code.partial=="interrupt transfer";
    if (sites.empty() || code.overlapping || (!code.partial.empty() && !conditional_only) || code.resume) return notes;
    xref::FilePointers slots(image);
    // Large functions can have millions of edges. Limit the index to a
    // basic block there, keeping a page of calls independent of graph size.
    auto collect=[&](const xref::TransferPaths &paths) {
        std::size_t n=0;
        for (auto site:sites) {
            if (paths.decoded) paths.decoded->next_site();
            auto *selection=batch.empty() ? cases : &batch[n++];
            if (!batch.empty()) selection->callbacks_only=true;
            auto note=paths.callback(image,slots,site,conditional_only,selection);
            if (!note.empty()) notes.emplace(site,std::move(note));
        }
    };
    if (code.ops.size()<=16384) {
        LocalPredecessors index(entry,code.ops,code.switches,code.jumps,code.call_entries,std::move(saved));
        auto paths=index.paths(image,code.ops);
        xref::TransferDecode decoded;
        paths.decoded=&decoded;
        collect(paths);
        // Bound even a single view with a switch containing many aliases.
        if (more && index.storage_bytes()<=512u*1024u) saved=std::move(index);
        else saved={};
    } else {
        auto boundary=[&](std::uint32_t ip) {
            if (std::binary_search(code.labels.begin(),code.labels.end(),ip) || ip==image.pe.entry_rva) return true;
            const auto piece=image.function_range(ip);
            return piece && piece->first==ip;
        };
        collect({[&](std::uint32_t ip)->unsigned {
                     const auto it=std::lower_bound(code.ops.begin(),code.ops.end(),ip,
                         [](const auto &op,auto at){return op.ip<at;});
                     if (it==code.ops.begin() || it[-1].stops() || ip-it[-1].ip!=it[-1].length || boundary(ip)) return 0;
                     return it[-1].length;
                 },boundary,[](std::uint32_t,const auto &){return true;}});
    }
    return notes;
}

// Some C++ wrappers keep a callable in the first two words of a small
// object, followed by a manager and an invoker. Require the receiving
// code to read the callable and both control words from that argument.
// This is layout evidence only. It never creates an edge in the CFG.
bool consumes_record(const Image &image,std::uint32_t ip,ZydisRegister input,unsigned field) {
    const auto region=image.function_range(ip);
    if (!region || region->first!=ip) return false;
    auto bit=[](ZydisRegister reg)->unsigned {
        const auto id=gpr_number(reg);
        return id>=0 ? 1u<<id : 0;
    };
    unsigned aliases=bit(input),reads=0;
    for (unsigned step=0;step<80 && aliases && ip<region->second;++step) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length>region->second-ip ||
            terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return false;
        ip+=ins.length;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!ins.raw.imm[0].is_relative) return false;
            for (unsigned i=0;i<16;++i)
                if (!win64_nonvolatile_gpr(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+i))) aliases&=~(1u<<i);
            continue;
        }
        unsigned copy=0,clobber=0;
        if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[0].size==64 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && (bit(v[1].reg.value)&aliases)) copy=bit(v[0].reg.value);
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &a=v[i];
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                clobber|=bit(a.reg.value);
            if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY || a.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                !(aliases&bit(a.mem.base)) || a.mem.segment==ZYDIS_REGISTER_FS || a.mem.segment==ZYDIS_REGISTER_GS)
                continue;
            if (a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) return false;
            if (ins.address_width!=64 || a.mem.index!=ZYDIS_REGISTER_NONE || !(a.actions&ZYDIS_OPERAND_ACTION_READ) ||
                (a.size!=64 && a.size!=128)) continue;
            const auto off=a.mem.disp.value;
            if (off<0 || off>24 || off%8) continue;
            reads|=(a.size==64 ? 1u : 3u)<<(off/8);
        }
        if ((reads&12)==12 && (reads&(1u<<(field/8)))) return true;
        aliases=(aliases&~clobber)|copy;
    }
    return false;
}

namespace {
void captured_callback(const Image &image,xref::FilePointers &slots,const FlowListing &code,
        std::uint32_t home,std::uint32_t producer,std::uint32_t entry,unsigned field,
        std::vector<CallbackBinding> &bindings) {
    if (code.overlapping || code.resume || !code.partial.empty() || code.ops.size()>16384) return;
    const auto end=code.ops.end();
    auto op=std::lower_bound(code.ops.begin(),end,producer,[](const auto &item,auto ip){return item.ip<ip;});
    if (op==end || op->ip!=producer) return;
    unsigned fuel=64;
    while (op!=end && op->flow==Flow::Next && fuel) {
        --fuel;
        const auto next=op->ip+op->length;
        if (++op==end || op->ip!=next) return;
    }
    if (op==end || op->flow!=Flow::Call || op->target==UINT32_MAX) return;
    LocalPredecessors index(home,code.ops,code.switches,code.jumps,code.call_entries);
    index.cache_edges(code.ops);
    auto paths=index.paths(image,code.ops);
    paths.capture_record=true;
    auto value=[&](std::int64_t offset)->std::uint32_t {
        auto proof=paths.resolve(image,slots,op->ip,{4,true,false,offset});
        return proof.complete && proof.imports.empty() && proof.values.size()==1 ? proof.values.front() : 0;
    };
    // Re-read from the call point so later stores and intervening aliases
    // invalidate the association, including packed XMM overwrites.
    for (unsigned arg:{1u,2u,8u,9u}) {
        auto input=paths.resolve(image,slots,op->ip,{static_cast<int>(arg)});
        if (!input.complete || !input.stack_base) continue;
        const auto base=*input.stack_base;
        if (base<32 || base>INT32_MAX-32 || (base&7) || value(base+24)!=entry) continue;
        const auto manager=value(base+16),target=value(base+field);
        if (!manager || !target || manager==entry || target==entry || target==manager) continue;
        const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+arg);
        if (consumes_record(image,op->target,reg,field)) bindings.push_back({target,op->ip,reg});
    }
}
} // namespace

// An explicit reverse selection may use the existing reachable xref
// index. Ordinary function rendering never triggers a whole-image walk.
std::vector<CallbackBinding> callback_bindings(const Image &image,FlowSession &flow,FlowRange range,
                                               std::uint32_t site,const CallerLookup &lookup) {
    std::vector<CallbackBinding> bindings;
    ZydisDecodedInstruction ins;
    if (!intel_decoder().read(image.at(site,true),ins,nullptr) || ins.raw.imm[0].is_relative ||
        (ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR && ins.meta.category!=ZYDIS_CATEGORY_CALL)) return bindings;
    xref::FilePointers slots(image);
    xref::PointerReturns inputs;
    if (!xref::callback_inputs(image,slots,range.start,site,inputs)) return bindings;
    const auto &v=inputs.values[0];
    const bool capture=inputs.count==1 && !inputs.optional && v.base==xref::ReturnedPointer::Base::Input &&
        v.reg==1 && (v.offset[0]==0 || v.offset[0]==8) && !image.symbols && !image.go_code(range.start);
    const bool record=capture && v.depth==1 && !v.offset[1];
    const bool nested=capture && (v.depth==3 || v.depth==4) && !v.offset[v.depth] &&
        !v.offset[v.depth-2] && v.offset[v.depth-1]>=0 && v.offset[v.depth-1]<32768 &&
        !(v.offset[v.depth-1]&7);
    const auto refs=lookup(range.start);
    std::uint32_t fuel=512*1024;
    for (const auto &row:refs.lines) {
        if (row.text!="call" && (!(record || nested) || row.text!="address")) continue;
        const auto home=image.function_home(row.rva);
        if (!home || home->first==range.start || home->second<=home->first) continue;
        const auto length=home->second-home->first;
        if (length>65536 || length>fuel) continue;
        fuel-=length;
        const FlowRange caller{home->first,home->second};
        if (row.text=="call") {
            const auto calls=flow.call_cases(caller,row.rva,{});
            if (!calls.callback || calls.jump!=site) continue;
            for (const auto &choice:calls.rows) bindings.push_back({choice.target,row.rva,ZYDIS_REGISTER_NONE,calls.optional});
        } else if (const auto *code=flow.body_listing(caller,true)) {
            if (nested) nested_callbacks(image,*code,home->first,row.rva,range.start,
                                         std::span(v.offset).first(v.depth),bindings);
            else captured_callback(image,slots,*code,home->first,row.rva,range.start,
                              static_cast<unsigned>(v.offset[0]),bindings);
        }
    }
    return bindings;
}

// Construct predecessor records only for the function being read. Indirect
// exits do not require opening the whole-file reverse-reference index.
void append_conditional_jump(std::string &scope,std::uint32_t site) {
    if (site) scope+="; conditional slots +0x"+hex_rva(site)+"[*]";
}

// A speculative arm is a separate entry. A nested transfer may use a
// table built inside that arm, but must not inherit a base through the
// unresolved dispatch that led here. Do not install any control-flow edges.
std::vector<RelativeArmTable> relative_arm_tables(const Image &image,FunctionRegions::Span function,
        std::span<const FlowInstruction> ops,std::span<const std::uint32_t> entries,
        std::span<const std::uint32_t> sites) {
    if (ops.empty() || sites.empty()) return {};
    LocalPredecessors index(function.first,ops,{},{},entries);
    auto paths=index.paths(image,ops);
    xref::TransferDecode decoded;
    paths.decoded=&decoded;
    xref::FilePointers slots(image);
    std::vector<RelativeArmTable> found;
    for (auto ip:sites) {
        decoded.next_site();
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(ip,true),ins,args) || ins.operand_count_visible!=1 ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || args[0].size!=64) continue;
        const auto &v=args[0];
        xref::PointerSource source;
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64)
            source.reg=ZydisRegisterGetId(v.reg.value);
        else if (frame_slot(v,ins.address_width))
            source={ZydisRegisterGetId(v.mem.base),true,false,v.mem.disp.value};
        else continue;
        xref::DispatchInput info;
        std::string origin;
        paths.resolve(image,slots,ip,source,&origin,function.first,&info);
        if (!info.relative || info.conditional_base || info.spill || info.index<0 || origin.empty() ||
            origin.ends_with(" (ABI)")) continue;
        info.site=ip;
        DispatchPreview preview;
        xref::dispatch_evidence(image,slots,function,info,ops,&preview,paths);
        if (preview.count) found.push_back({ip,info.relative,std::move(preview)});
    }
    return found;
}

static std::optional<std::uint32_t> apx_transfer_target(
    const Image &image,const FlowInstruction &op,const xref::TransferPaths &paths,xref::FilePointers &slots) {
    const auto bytes=image.at(op.ip,true);
    if (bytes.size()<op.length) return {};
    const auto apx=decode_apx(bytes.first(op.length),image.pe.image_base+op.ip);
    if (apx.length!=op.length || (apx.transfer!=ApxInstruction::Transfer::Call &&
                                  apx.transfer!=ApxInstruction::Transfer::Jump)) return {};
    if (apx.reference)
        if (const auto slot=image.from_va(*apx.reference)) return slots.get(*slot);
    if (apx.transfer_register>=32) return {};
    // No operand can be carried across an entry or an incoming jump.
    auto previous=[&](std::uint32_t at) {
        bool edge=false;
        if (paths.root(at) || !paths.predecessors(at,[&](auto){edge=true;}) || edge) return 0u;
        return paths.previous(at);
    };
    auto producer=op.ip;
    const auto target=xref::apx_register_target(apx.transfer_register,op.ip,image,slots,previous,producer);
    if (target && *target && !image.physical_at(*target,true).empty()) return target;
    return {};
}

// A unique resolved target alone can have come from a getter, a different
// block or an ABI assumption. For call: admit only a physical MOV from the
// same ordinary slot into the called register, followed by plain setup.
static bool local_import_load(const Image &image,const xref::TransferPaths &paths,const FlowInstruction &call,
                              ZydisRegister reg,std::uint32_t slot) {
    if (reg==ZYDIS_REGISTER_RSP || image.sysv_abi() || image.go_code(call.ip)) return false;
    auto pc=call.ip;
    for (unsigned i=0;i<8;++i) {
        bool branch=false;
        if (paths.root(pc) || !paths.predecessors(pc,[&](auto){branch=true;}) || branch) return false;
        const auto length=paths.previous(pc);
        if (!length || length>pc) return false;
        pc-=length;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(pc,true),ins,args) || ins.length!=length ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.operand_count_visible!=2) return false;
        // These forms write no hidden GPR. Even an 8-bit write to the
        // enclosing register must end the walk.
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: break;
        default: return false;
        }
        if (args[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || enclosing64(args[0].reg.value)!=reg) continue;
        return ins.mnemonic==ZYDIS_MNEMONIC_MOV && args[0].reg.value==reg &&
               args[1].type==ZYDIS_OPERAND_TYPE_MEMORY && args[1].size==64 &&
               args[1].mem.base==ZYDIS_REGISTER_RIP && xref::static_address(image,pc,ins,args[1])==slot &&
               image.readonly_section(pc,call.ip-pc+call.length,true);
    }
    return false;
}

TransferSummary function_transfer_notes(const Image &image,FunctionRegions &regions,std::span<const FlowInstruction> ops,
                             const std::map<std::uint32_t,SwitchTable> &switches,JumpEdges &jumps,
                             TransferNotes &notes,std::vector<std::uint32_t> &destinations,ByteTables *bytes,
                             ConditionalTables *conditional,std::vector<std::uint32_t> *call_entries,TransferView view,const FlowListing *parent) {
    // A one-hop field query consumes control-flow edges, including
    // indirect calls into the same function. Dispatch previews are
    // presentation only and can require a separate scan of the image.
    const bool render=view==TransferView::Full;
    auto candidate=[&](const FlowInstruction &op) {
        return (op.flow==Flow::IndirectJump && !switches.contains(op.ip)) ||
               (op.flow==Flow::Call && op.target==UINT32_MAX);
    };
    if (std::none_of(ops.begin(),ops.end(),candidate)) return {true};
    // A fragment can start after the one definition of a table base. Only
    // reuse a closed parent graph when every instruction in the fragment
    // is the same physical instruction. Never seed local register values.
    if (parent && (!render || parent->overlapping || parent->resume || !parent->partial.empty() ||
                   parent->apx || parent->switches.empty())) parent=nullptr;
    if (parent) {
        auto pos=parent->ops.begin();
        for (const auto &op:ops) {
            pos=std::lower_bound(pos,parent->ops.end(),op.ip,
                [](const FlowInstruction &item,auto pc) {return item.ip<pc;});
            if (pos==parent->ops.end() || pos->ip!=op.ip || pos->length!=op.length ||
                pos->flow!=op.flow || pos->target!=op.target) {
                parent=nullptr;
                break;
            }
            ++pos;
        }
    }
    const std::span<const std::uint32_t> extra=call_entries ? std::span(*call_entries) : std::span<std::uint32_t>{};
    LocalPredecessors index(regions.initial.first,ops,switches,jumps,extra);
    auto paths=index.paths(image,ops);
    xref::TransferDecode decoded;
    paths.decoded=&decoded;
    paths.edges_only=!render;
    // Amortize a single register-write pass across many transfers.
    if (ops.size()>192 && std::count_if(ops.begin(),ops.end(),candidate)>=8) {
        index.cache_edges(ops);
        index.saved_inputs(image,ops,paths);
    }
    xref::FilePointers slots(image);
    auto analyze=[&] {
        bool all_exits=true,all_local=true,indirect_call=false;
        std::uint32_t conditional_jump=0;
        notes.clear();
        if (bytes) bytes->clear();
        if (conditional) conditional->clear();
        for (const auto &op:ops) {
            if (!candidate(op)) continue;
            decoded.next_site();
            const bool jump=op.flow==Flow::IndirectJump;
            indirect_call|=!jump;
            if (parent && jump) {
                // This instruction redispatches to the table outside the
                // selected arm. Leave all of its slots available on [*],
                // without recursively rendering every sibling arm.
                const auto hit=parent->switches.find(op.ip);
                if (hit!=parent->switches.end()) {
                    const auto &t=hit->second;
                    if (!t.possible() && !t.prefix && !t.roots_only && !t.targets.empty()) {
                        notes[op.ip].text=" ; dispatch +0x"+hex_rva(op.ip)+"[*] ("+
                            std::to_string(t.targets.size())+" slots)";
                        continue;
                    }
                }
            }
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
            xref::TransferTargets result;
            std::string origin;
            xref::DispatchInput info;
            auto call_reg=ZYDIS_REGISTER_NONE;
            bool field_candidate=false,receiver_operand=false;
            const auto code=image.at(op.ip,true);
            if (intel_decoder().read(code,ins,args) && ins.operand_count_visible==1 &&
                ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && args[0].size==64) {
                const auto &v=args[0];
                xref::PointerSource source;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64) {
                    source.reg=ZydisRegisterGetId(v.reg.value);
                    if (!jump && ins.mnemonic==ZYDIS_MNEMONIC_CALL && ins.length==op.length) call_reg=v.reg.value;
                } else if (frame_slot(v,ins.address_width))
                    source={ZydisRegisterGetId(v.mem.base),true,false,v.mem.disp.value};
                else if (xref::indexed_pointer(ins,v)) source.table=true;
                else if (auto slot=xref::static_address(image,op.ip,ins,v)) {
                    const auto &guards=image.guard_slots();
                    if (*slot && *slot==guards.dispatch && *slot!=guards.check) {
                        // The dispatch slot is loader-owned. Only the value
                        // presented by this caller identifies the callee.
                        if (render) notes[op.ip].text=" ; CFG dispatch via rax";
                        source.reg=0;
                    }
                    else if (*slot && *slot==guards.check && *slot!=guards.dispatch) {
                        if (render) notes[op.ip].text=" ; CFG check";
                    }
                    // A named IAT tail transfer leaves this function. There
                    // is no local destination to recover from the file bytes.
                    else if (jump && ordinary_import_transfer(image,op.ip,ins,v)) continue;
                    else if (auto target=slots.get(*slot)) result.values.push_back(*target);
                    else {
                        if (slots.writable(*slot))
                            result=paths.resolve(image,slots,op.ip,xref::PointerSource::global(*slot),nullptr,regions.initial.first);
                        if ((jump || (!image.symbols && image.xref_dirs.exports.present && slots.writable(*slot))) &&
                            result.values.empty()) {
                            origin="[image+0x"+hex_rva(*slot)+"]";
                            info.global=*slot;
                        }
                    }
                }
                if (source.table || source.reg>=0) {
                    receiver_operand=ins.address_width==64 && (v.type==ZYDIS_OPERAND_TYPE_REGISTER ||
                        (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.index==ZYDIS_REGISTER_NONE &&
                         gpr_number(v.mem.base)>=0));
                    const bool evidence=jump || (render && image.is_elf() && !elf_class_bindings(image).empty()) ||
                        (!image.symbols && (image.xref_dirs.relocations.present ||
                        image.xref_dirs.exports.present || image.import_directory.present));
                    field_candidate=!jump && evidence && image.xref_dirs.exports.present && ops.size()<=512;
                    result=paths.resolve(image,slots,op.ip,source,evidence ? &origin : nullptr,
                                         regions.initial.first,evidence ? &info : nullptr);
                    // Even a fully enumerated join loses its selector-to-arm
                    // mapping when its reaching definitions are merged.
                    if (jump && !result.byte_table && !result.values.empty() &&
                        (!result.complete || (render && jumps.contains(op.ip))) &&
                        index.shared_dispatch(image,slots,ops,paths,op.ip,source,result)) {
                        origin.clear();
                        info={};
                    }
                    if (render && jump && source.table && v.mem.index!=ZYDIS_REGISTER_NONE &&
                        origin.empty() && result.values.empty() && result.imports.empty() && !info.abi_byte_table) {
                        auto note=indexed_jump_base(image,paths,regions.initial.first,op.ip,v.mem.base);
                        if (!note.empty()) notes[op.ip].text=std::move(note);
                    }
                }
            } else if (!code.empty() && (code[0]==0xd5 || code[0]==0x67)) {
                if (const auto target=apx_transfer_target(image,op,paths,slots)) result.values.push_back(*target);
                else result.complete=false;
            }
            if (render && jump && info.abi_byte_table && !result.complete &&
                result.values.empty() && result.imports.empty() && !jumps.contains(op.ip)) {
                if (bytes) (*bytes)[op.ip]={info.abi_byte_table,true};
                if (!conditional_jump) conditional_jump=op.ip;
                notes[op.ip].text+=" -> table +0x"+hex_rva(info.abi_byte_table)+"[0..255] (Win64 ABI)";
                all_local=all_exits=false;
                continue;
            }
            info.site=op.ip;
            DispatchPreview preview;
            // The generic transfer walk cannot express an addition of
            // two correlated register paths. Recover it only for a local
            // view and only when metadata corroborates the adjustment.
            if (render && receiver_operand && info.receiver<0 && !info.global && !info.instance &&
                !info.getter && !info.constructor && !info.relative && !info.descriptor[0] &&
                result.values.empty() && result.imports.empty() && ops.size()<=512 &&
                (image.is_elf() ? !elf_class_bindings(image).empty() : image.xref_dirs.relocations.present)) {
                auto adjusted=info;
                bool abi_path=false;
                if (xref::adjusted_receiver(image,paths,regions.initial.first,op.ip,args[0],adjusted,abi_path)) {
                    auto evidence=xref::dispatch_evidence(image,slots,regions.initial,adjusted,ops,&preview,paths);
                    if (!preview.mappings.rows.empty()) {
                        // The view is not an edge. Leave the original
                        // unresolved jump and all its graph flags intact.
                        if (abi_path && !adjusted.abi_exclusion) evidence+=" (ABI)";
                        if (adjusted.spill) evidence+=" if saved stack slot unchanged";
                        preview.mappings.abi|=abi_path;
                        preview.mappings.spill|=adjusted.spill;
                        notes[op.ip].text+=evidence;
                        origin.clear();
                        field_candidate=false;
                        info=adjusted;
                    }
                }
            }
            constexpr std::string_view abi_tag=" (ABI)";
            const bool abi=origin.ends_with(abi_tag);
            auto share_abi=[&](std::string_view note) {
                if (abi && !info.spill && note.ends_with(" (Win64 ABI)")) origin.resize(origin.size()-abi_tag.size());
            };
            constexpr auto spill_condition=" if saved stack slot unchanged";
            if (info.spill && !origin.empty()) origin+=spill_condition;
            if (render && !jump && (!origin.empty() || field_candidate)) {
                // For an ordinary call, suppress the raw register expression.
                // Keep only conditional destinations backed by a known type
                // or construction. These are not new control-flow edges.
                if (abi && info.global && ordinary_import_slot(image,info.global) &&
                    origin.find(" or ")==std::string::npos) {
                    notes[op.ip].text+=" ; import "+image.import_slot_name(info.global)+" (ABI)";
                    if (info.spill) notes[op.ip].text+=spill_condition;
                } else if (result.values.empty() && result.imports.empty() && (info.receiver>=0 || info.getter || info.constructor || info.nested || info.descriptor[0] ||
                    info.instance || (info.global && image.xref_dirs.exports.present) ||
                    (field_candidate && !info.global && !info.compared && !info.relative)) &&
                    origin.find(" or ")==std::string::npos) {
                    auto evidence=info.global ? xref::callback_writes(image,slots,info,&preview) :
                        xref::dispatch_evidence(image,slots,regions.initial,info,ops,&preview,paths);
                    if (!preview.mappings.rows.empty()) {
                        share_abi(evidence);
                        if ((preview.mappings.descriptors || preview.mappings.writers) && !origin.empty()) notes[op.ip].text+=" ; via "+origin;
                        if (!preview.mappings.descriptors && !preview.mappings.writers) {
                            if (abi && !info.abi_exclusion && !evidence.ends_with(" (Win64 ABI)") && !evidence.ends_with(" (ABI)")) evidence+=" (ABI)";
                            if (info.spill) evidence+=spill_condition;
                        }
                        notes[op.ip].text+=evidence;
                    } else if (evidence.find(" => ")!=std::string::npos) {
                        if (info.spill) evidence+=spill_condition;
                        if (abi && !info.abi_exclusion && !evidence.ends_with(" (Win64 ABI)") && !evidence.ends_with(" (ABI)")) evidence+=" (ABI)";
                        notes[op.ip].text+=evidence;
                    }
                }
                origin.clear();
            }
            if (render && jump) {
                if (info.abi_indices)
                    for (const auto &choice:result.selected)
                        if (choice.first<64) info.abi_indices&=~(UINT64_C(1)<<choice.first);
                if (!origin.empty()) {
                    auto evidence=xref::dispatch_evidence(image,slots,regions.initial,info,ops,&preview,paths);
                    share_abi(evidence);
                    if (abi && info.abi_exclusion && !info.spill && origin.ends_with(abi_tag))
                        origin.resize(origin.size()-abi_tag.size());
                    origin+=evidence;
                }
                // Keep one queryable site on a short first page. A
                // preview contributes neither successors nor xrefs.
                if (!conditional_jump && preview.count && (!result.complete ||
                    (result.values.empty() && result.imports.empty()))) conditional_jump=op.ip;
            }
            if (conditional && (!preview.mappings.rows.empty() || (jump && (preview.count || !result.selected.empty())))) {
                auto &selected=result.selected;
                std::sort(selected.begin(),selected.end());
                selected.erase(std::unique(selected.begin(),selected.end()),selected.end());
                preview.mappings.abi|=abi;
                preview.mappings.spill|=info.spill;
                conditional->emplace(op.ip,ConditionalTable{info.relative,preview,regions.initial,
                                                         info.conditional_base,std::move(selected),info.guarded_indices,info.abi_indices,
                                                         info.loop_base ? info.load : 0,{}});
            }
            // Keep the proven first transition visible when following
            // its body uncovers a second, data-dependent route back.
            if (jump && !result.complete) {
                if (const auto known=jumps.find(op.ip);known!=jumps.end())
                    for (auto target:known->second)
                        if (std::find(result.values.begin(),result.values.end(),target)==result.values.end())
                            result.values.push_back(target);
            }
            if (result.values.empty() && result.imports.empty()) {
                if (render && !origin.empty() && (origin!="entry.rax" || !notes.contains(op.ip))) notes[op.ip].text+=" ; via "+origin;
                if (jump) all_local=all_exits=false;
                continue;
            }
            if (!jump && call_entries) {
                for (auto target:result.values) {
                    if (target<ops.front().ip || target>ops.back().ip) continue;
                    const auto it=std::lower_bound(ops.begin(),ops.end(),target,
                        [](const auto &item,auto ip){return item.ip<ip;});
                    if (it!=ops.end() && it->ip==target) call_entries->push_back(target);
                }
            }
            if (jump) {
                all_exits &= result.complete;
                all_local &= result.complete || info.same_local_targets;
                for (auto target:result.values) {
                    if (!regions.locate(target).second) continue;
                    auto &known=jumps[op.ip];
                    if (std::find(known.begin(),known.end(),target)==known.end()) {
                        known.push_back(target);
                        destinations.push_back(target);
                    }
                }
            }
            if (!render) continue;
            auto &note=notes[op.ip];
            auto &text=note.text;
            if (call_reg!=ZYDIS_REGISTER_NONE && result.complete && result.values.empty() && result.imports.size()==1)
                note.register_import=local_import_load(image,paths,op,call_reg,result.imports.front());
            if (result.byte_table && result.complete) {
                if (bytes && jump) (*bytes)[op.ip]={*result.byte_table,false};
                if (result.values.size()>8) {
                    text+=" -> table +0x"+hex_rva(*result.byte_table)+"[0..255], "+std::to_string(result.values.size())+" targets";
                    continue;
                }
            }
            text+=" -> ";
            std::sort(result.values.begin(),result.values.end());
            std::sort(result.imports.begin(),result.imports.end());
            const auto total=result.values.size()+result.imports.size();
            const auto count=std::min<std::size_t>(8,total);
            for (std::size_t i=0;i<count;++i) {
                if (i) text+=", ";
                if (i<result.values.size()) text+="+0x"+hex_rva(result.values[i]);
                else text+=image.import_slot_name(result.imports[i-result.values.size()]);
            }
            if (count<total) text+=", +"+std::to_string(total-count)+" more";
            if (!result.complete) text+=", ?";
            else if (!result.first_if.empty()) text+=" ; first if "+result.first_if;
            if (!origin.empty()) text+=" ; via "+origin;
            if ((!jump || !result.first_if.empty()) && result.complete && result.imports.empty() &&
                result.values.size()>1 && !result.byte_table)
                note.choices=std::make_shared<const TransferNote::Choices>(
                    TransferNote::Choices{std::move(result.values),std::move(result.first_if)});
        }
        // Discovery temporarily treats candidate table slots as roots,
        // even when a register jump later accounts for them. Keep them
        // as barriers for ordinary queries. In the ABI projection every
        // root must already have a real edge, with no possible local
        // indirect call sharing the root.
        if (!all_exits && all_local && destinations.empty() && call_entries && !call_entries->empty()) {
            if (indirect_call) all_local=false;
            else {
                std::vector<std::uint32_t> reached;
                for (const auto &[source,targets]:jumps)
                    reached.insert(reached.end(),targets.begin(),targets.end());
                std::sort(reached.begin(),reached.end());
                all_local=std::ranges::all_of(*call_entries,[&](auto ip) {
                    return std::binary_search(reached.begin(),reached.end(),ip);
                });
            }
        }
        return TransferSummary{all_exits,conditional_jump,!all_exits && all_local};
    };
    // An indirect call into already-decoded code contributes a new root.
    // Repeat only when an earlier proof could have crossed such a root.
    // Keep discoveries monotone, even when the second pass is incomplete.
    for (unsigned pass=0;;++pass) {
        const auto old=call_entries ? call_entries->size() : 0;
        const auto complete=analyze();
        if (!call_entries || call_entries->size()==old) return complete;
        auto &entries=*call_entries;
        std::sort(entries.begin(),entries.end());
        entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
        if (entries.size()==old) return complete;
        if (pass==3) return {false};
        paths.saved_inputs={};
        ++paths.revision;
        // A new root can invalidate a prior constant-operand proof.
        decoded={};
        for (auto ip:entries)
            if (auto *rec=index.record_at(ip)) rec->root=1;
        index.entries.insert(index.entries.end(),entries.begin(),entries.end());
        std::sort(index.entries.begin(),index.entries.end());
        index.entries.erase(std::unique(index.entries.begin(),index.entries.end()),index.entries.end());
    }
}
} // namespace dfa::native
