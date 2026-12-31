#include "native_function.hpp"
#include "native_dispatch_registers.hpp"
#include "native_dispatch_targets.hpp"
#include "native_pointer_returns.hpp"
#include "native_xref_indirect.hpp"

namespace dfa::native {
namespace {
using namespace xref;
// Stack and image locations have fixed identities. Each executed call
// receives a separate token for its result, without assuming that the
// callee is an allocator. Only a later vptr store and RET can use it.
enum Space : std::uint32_t { Unknown, Stack, Global, IncomingReceiver, FirstResult };
struct Pointer {
    std::uint32_t space=Unknown;
    std::int64_t offset=0;
    bool operator==(const Pointer &) const = default;

    Pointer add(std::int64_t n) const {
        return space ? Pointer{space,offset+n} : Pointer{};
    }
};
struct Cell {
    Pointer at,value;
    std::uint32_t store;
    unsigned calls;
};
struct CallEvent {
    std::uint32_t ip;
    std::array<Pointer,16> registers;
};

struct Path {
    std::uint32_t ip;
    std::array<Pointer,48> regs{};
    std::uint32_t delegate=0;
    bool forwarding=true;
    std::vector<Cell> cells;
    // In the caller, each returned pointer holds a potential factory
    // identity. All register copies and spills share that identity.
    std::vector<std::uint32_t> factories;
    std::vector<std::uint32_t> back_edges;
    std::optional<bool> zero;
    std::vector<CallEvent> calls;
    bool observation=false;
    bool returned_observation=false;

    Pointer reg(ZydisRegister r) const {
        if (r<ZYDIS_REGISTER_RAX || r>ZYDIS_REGISTER_R15) return {};
        return regs[r-ZYDIS_REGISTER_RAX];
    }
    const Cell *cell(Pointer at) const {
        for (const auto &stored:cells) if (stored.at==at) return &stored;
        return nullptr;
    }
    Pointer load(Pointer at) const {
        const auto stored=cell(at);
        return stored ? stored->value : Pointer{};
    }
    void invalidate(Pointer at,unsigned bytes) {
        // An unmodelled store can overlap a saved return value or the
        // object's vptr. No later reload may resurrect that evidence.
        if (!at.space || !bytes) {
            cells.clear();
            std::fill(factories.begin(),factories.end(),0);
            return;
        }
        if (at.space>=FirstResult && at.space<factories.size() && at.offset<8 && at.offset+bytes>0)
            factories[at.space]=0;
        std::erase_if(cells,[&](const Cell &cell) {
            // Distinct symbolic addresses can still name the same object.
            if (observation && at.space!=cell.at.space && at.space!=Stack && cell.at.space!=Stack) return true;
            return at.space==cell.at.space && at.offset<cell.at.offset+8 && at.offset+bytes>cell.at.offset;
        });
    }
    void store(FilePointers &slots,Pointer at,unsigned bytes,Pointer value,std::uint32_t ip) {
        if (returned_observation && (at.space==Stack || at.space>=FirstResult)) {
            // A helper result may point into the caller's frame. Physical
            // stores invalidate the corresponding saved value or member.
            std::erase_if(cells,[&](const Cell &cell){
                return at.space==Stack ? cell.at.space>=FirstResult : cell.at.space==Stack;
            });
        }
        invalidate(at,bytes);
        if (!at.space || bytes!=8 || !value.space || cells.size()>=256) return;
        if (at.space==Stack && (at.offset<regs[4].offset || at.offset+8>0)) return;
        if (at.space==Global && (at.offset<=0 || at.offset>UINT32_MAX ||
            !slots.writable(static_cast<std::uint32_t>(at.offset)))) return;
        cells.push_back({at,value,ip,static_cast<unsigned>(calls.size())});
    }
    void call(std::uint32_t token,const AbiDescriptor &abi=win64_abi) {
        // An observed receiver may retain its fields conditionally across
        // ordinary calls. A stack pointer may have escaped to a callee.
        if (observation) std::erase_if(cells,[](const Cell &cell){return cell.at.space<IncomingReceiver;});
        else {
            invalidate(regs[4].add(-8),abi.entry_stack());
            for (unsigned i:abi.gprs) {
                if (regs[i].space==Stack || regs[i].space==Global) invalidate(regs[i],8);
            }
        }
        for (unsigned i=0;i<16;++i) {
            if (abi.volatile_gpr&(1u<<i)) regs[i]={};
            if (abi.volatile_xmm&(1u<<i)) regs[16+2*i]=regs[17+2*i]={};
        }
        regs[0]={token,0};
        zero.reset();
    }
};

bool transfer(const Image &image,FilePointers &slots,Path &p,std::uint32_t ip,
              const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    const auto m=ins.mnemonic;
    const auto sp=p.regs[4];
    if (const auto f=ins.cpu_flags; f && ((f->modified|f->set_0|f->set_1|f->undefined)&ZYDIS_CPUFLAG_ZF))
        p.zero.reset();
    if ((m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
        v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        v[0].reg.value==v[1].reg.value) p.zero=true;
    if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
        if (ins.operand_width!=64 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[0].reg.value<ZYDIS_REGISTER_RAX || v[0].reg.value>ZYDIS_REGISTER_R15 ||
            v[0].reg.value==ZYDIS_REGISTER_RSP) return false;
        if (m==ZYDIS_MNEMONIC_PUSH) {
            p.regs[4]=sp.add(-8);
            p.store(slots,p.regs[4],8,p.reg(v[0].reg.value),ip);
        } else {
            p.regs[v[0].reg.value-ZYDIS_REGISTER_RAX]=p.load(sp);
            p.invalidate(sp,8);
            p.regs[4]=sp.add(8);
        }
        return p.regs[4].offset<=0;
    }
    DispatchStep<Pointer> op{image,ip,ins,v,p.regs};
    const auto address=[&](const auto &arg,auto absolute) -> Pointer {
        return op.address(arg,absolute ? Pointer{Global,*absolute} : Pointer{});
    };
    auto load=[&](const auto &src,auto absolute) -> DispatchStep<Pointer>::Pair {
        auto at=address(src,absolute);
        if (m==ZYDIS_MNEMONIC_LEA) return {at};
        DispatchStep<Pointer>::Pair result{};
        for (unsigned i=0;i<result.size() && src.size>=64*(i+1);++i,at=at.add(8)) {
            if (at.space==Global && at.offset>0 && at.offset<=UINT32_MAX)
                if (const auto ptr=slots.mapped(static_cast<std::uint32_t>(at.offset))) result[i]={Global,*ptr};
            if (!result[i].space) result[i]=p.load(at);
        }
        return result;
    };
    if ((m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) && ins.operand_count_visible==2 && v[0].size==64) {
        const auto a=op.read(v[0],load)[0],b=op.read(v[1],load)[0];
        if (a.space==Stack || a.space==Global) {
            if (a.space==b.space && m==ZYDIS_MNEMONIC_CMP) p.zero=a==b;
            if (a==b && m==ZYDIS_MNEMONIC_TEST) p.zero=false;
        }
    }
    op.apply(load,[&](unsigned i,const auto &dst,const auto &values) {
        const auto at=address(dst,static_address(image,ip,ins,dst));
        if (at.space!=Stack) p.forwarding=false;
        if (ins.attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE))
            p.invalidate({},0);
        else if (p.observation && (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) p.store(slots,at,(dst.size+7u)/8,{},ip);
        else if (!i && dst.size==128) {
            p.store(slots,at,8,values[0],ip);
            p.store(slots,at.add(8),8,values[1],ip);
        } else p.store(slots,at,(dst.size+7u)/8,i ? Pointer{} : values[0],ip);
    },op.adjusted());
    if (p.regs[4].space!=Stack || p.regs[4].offset>0 || p.regs[4].offset<-(1<<20)) return false;
    if (sp.offset<p.regs[4].offset) p.invalidate(sp,static_cast<unsigned>(p.regs[4].offset-sp.offset));
    return true;
}

struct ReceiverObservation {
    struct MemberCall {
        std::uint32_t ip;
        std::array<std::int64_t,16> receiver_offsets;
    };
    struct Witness {
        CallbackWriteTarget target;
        std::vector<MemberCall> calls;
    };
    const FlowListing &code;
    const AbiDescriptor &abi;
    bool &partial;
    const InitialPointerPath *reader=nullptr;
    std::uint32_t write=0,producer=0,getter=0;
    unsigned reg=0,method_slot=0;
    std::vector<Witness> witnesses;

    void witness(const Image &image,FilePointers &slots,const Path &p) {
        const auto object=p.regs[reg];
        if ((reader && object.space!=IncomingReceiver) || object.space<Global ||
            object.offset<INT32_MIN || object.offset>UINT32_MAX) return;
        const auto field=object.add(reader ? reader->offsets[0] : 0);
        if (field.offset<INT32_MIN || field.offset>UINT32_MAX) return;
        const auto vptr=p.cell(field);
        if (!vptr || !vptr->store || vptr->value.space!=Global || vptr->value.offset<=0 ||
            vptr->value.offset>=image.pe.image_size) return;
        auto pointer=static_cast<std::uint32_t>(vptr->value.offset);
        const auto offsets=reader ? std::span(reader->offsets).subspan(1,reader->count-1) : std::span<const std::int64_t>{};
        auto read=[&](std::int64_t offset) {
            const auto address=std::int64_t(pointer)+offset;
            if (address<=0 || address+8>image.pe.image_size || image.guard_slots().overlaps(static_cast<std::uint32_t>(address)))
                return false;
            const auto next=slots.mapped(static_cast<std::uint32_t>(address));
            if (!next) return false;
            pointer=*next;
            return true;
        };
        for (const auto offset:offsets) if (!read(offset)) return;
        if (!reader && !read(method_slot)) return;
        const auto from="entry."+std::string(ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+abi.gprs[0])));
        auto address=[&](std::int64_t offset) {
            return from+(offset<0 ? "-0x" : "+0x")+hex_rva(static_cast<std::uint32_t>(offset<0 ? -offset : offset));
        };
        const auto table=hex_rva(static_cast<std::uint32_t>(vptr->value.offset));
        auto condition=reader ? "[possible] if write +0x"+hex_rva(write)+" to [+0x"+hex_rva(reader->root)+"]="+
            address(object.offset)+" retained and load ["+address(field.offset)+"] reads +0x"+table :
            "[possible] if result of call +0x"+hex_rva(producer)+" to +0x"+hex_rva(getter)+" retains vptr +0x"+table;
        condition+=" from store +0x"+hex_rva(vptr->store);
        if (producer || !p.calls.empty()) condition+=abi.id==AbiId::Win64 ? " (Win64 ABI)" : " (SysV ABI)";
        if (vptr->calls<p.calls.size()) condition+=" with field retained across intervening calls";
        auto target=callback_write_target(image,reader ? write : vptr->store,pointer,std::move(condition));
        if (!target) return;
        auto &row=witnesses.emplace_back(Witness{std::move(*target),{}});
        for (const auto &call:std::span(p.calls).subspan(vptr->calls)) {
            auto &member=row.calls.emplace_back();
            member.ip=call.ip;
            for (unsigned i=0;i<member.receiver_offsets.size();++i) {
                const auto value=call.registers[i];
                member.receiver_offsets[i]=value.space==field.space ? value.offset-field.offset : INT64_MIN;
            }
        }
    }

    std::vector<CallbackWriteTarget> verify(const Image &image,FilePointers &slots) {
        // Start with the fewest intervening calls. Repeated paths may
        // reach the same call with the same incoming receiver aliases.
        std::ranges::stable_sort(witnesses,{},[](const auto &row){return row.calls.size();});
        using CallKey=std::pair<std::uint32_t,std::array<std::int64_t,16>>;
        std::map<CallKey,bool> overwritten;
        std::vector<CallbackWriteTarget> targets;
        unsigned work=CallbackWriteBudget::member_instructions;
        for (auto &row:witnesses) {
            if (std::ranges::any_of(targets,[&](const auto &prior) {
                return prior.target==row.target.target && prior.condition==row.target.condition;
            })) continue;
            const auto rejected=std::ranges::any_of(row.calls,[&](const auto &call) {
                const auto key=CallKey{call.ip,call.receiver_offsets};
                if (const auto found=overwritten.find(key);found!=overwritten.end()) return found->second;
                if (!work) {partial=true;return true;}
                const bool writes=observed_member_write(image,slots,call.ip,call.receiver_offsets,work);
                if (!writes && !work) {partial=true;return true;}
                overwritten.emplace(key,writes);
                return writes;
            });
            if (!rejected) targets.push_back(std::move(row.target));
        }
        return targets;
    }
};

struct FactoryBudget {
    static constexpr unsigned helper_depth=4,body_bytes=16384,paths=96;
};

// A factory observation follows a normal return to its caller. A
// publication observation follows an entry-to-write path in the same
// interpreter. Both require a store to the receiver's actual field.
void walk_factory_paths(const Image &image,FilePointers &slots,std::uint32_t entry,std::int64_t displacement,
                        std::vector<std::uint32_t> *tables,unsigned &fuel,unsigned depth=0,ReceiverObservation *publication=nullptr) {
    const auto range=image.function_range(entry);
    if (depth>=FactoryBudget::helper_depth || !fuel || !range || range->first!=entry ||
        range->second-entry>FactoryBudget::body_bytes) {
        if (publication) publication->partial=true;
        return;
    }
    std::vector<Path> work(1);
    work.front().ip=entry;
    work.front().regs[4]={Stack};
    if (publication) {
        work.front().observation=true;
        work.front().returned_observation=!publication->reader;
        work.front().regs[publication->abi.gprs[0]]={IncomingReceiver};
    }
    std::uint32_t next=FirstResult;
    for (std::size_t n=0;n<work.size() && fuel;++n) {
        auto p=std::move(work[n]);
        while (fuel && p.ip>=entry && p.ip<range->second) {
            --fuel;
            const auto pc=p.ip;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(pc,true),ins,v) || ins.length>range->second-pc) break;
            if (publication) {
                const auto &ops=publication->code.ops;
                const auto op=std::ranges::lower_bound(ops,pc,{},&FlowInstruction::ip);
                if (op==ops.end() || op->ip!=pc || op->length!=ins.length ||
                    !image.readonly_section(pc,ins.length,true) || !image.loader_unchanged(pc,ins.length)) {
                    publication->partial=true;
                    break;
                }
                if (pc==publication->write) {publication->witness(image,slots,p);break;}
            }
            p.ip+=ins.length;
            const auto cat=ins.meta.category;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
                if (publication) {
                    if (!publication->reader && !p.regs[4].offset && ins.operand_width==64 && !ins.operand_count_visible &&
                        ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) publication->witness(image,slots,p);
                    break;
                }
                const auto object=p.regs[0].add(displacement);
                if (p.regs[4].offset || object.space<Global || object.offset<0 || object.offset>UINT32_MAX) break;
                // A forwarding getter may return a subobject of a shared
                // instance. Carry the adjustment into the callee, and
                // require a store to that exact subobject on a return path.
                if (object.space>=FirstResult && p.forwarding && p.delegate) {
                    walk_factory_paths(image,slots,p.delegate,object.offset,tables,fuel,depth+1);
                    break;
                }
                const auto table=p.load(object);
                if (table.space!=Global || table.offset<=0 || table.offset>UINT32_MAX || (table.offset&7)) break;
                const auto addr=static_cast<std::uint32_t>(table.offset);
                if (const auto first=slots.get(addr); first && !image.at(*first,true).empty()) tables->push_back(addr);
                break;
            }
            if (terminal_instruction(ins,image.pe.subsystem) || cat==ZYDIS_CATEGORY_INTERRUPT ||
                cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM) break;
            const auto dest=ins.raw.imm[0].is_relative ? std::int64_t(p.ip)+ins.raw.imm[0].value.s : -1;
            if (cat==ZYDIS_CATEGORY_CALL) {
                const bool known=dest>0 && dest<image.pe.image_size &&
                    !image.at(static_cast<std::uint32_t>(dest),true).empty();
                if (publication) {
                    const auto owner=known ? image.runtime_piece(static_cast<std::uint32_t>(dest)) : std::nullopt;
                    const auto &abi=publication->abi;
                    if (!known || (owner && owner->entry!=dest) || abi_at(image,static_cast<std::uint32_t>(dest)).id!=abi.id ||
                        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 || !abi.call_frame(p.regs[4].offset) ||
                        p.calls.size()==CallbackWriteBudget::publication_calls) {publication->partial=true;break;}
                    auto &call=p.calls.emplace_back();
                    call.ip=pc;
                    std::copy_n(p.regs.begin(),call.registers.size(),call.registers.begin());
                    p.call(publication->reader ? 0 : next++,abi);
                    continue;
                }
                if (!known || p.delegate) p.forwarding=false;
                else p.delegate=static_cast<std::uint32_t>(dest);
                p.call(known || !import_target(image,pc,ins,v[0]).empty() ? next++ : 0u);
            } else if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                const bool z=ins.mnemonic==ZYDIS_MNEMONIC_JZ;
                const bool equality=z || ins.mnemonic==ZYDIS_MNEMONIC_JNZ;
                const bool forced=equality && p.zero.has_value();
                if ((!forced || *p.zero==z) && dest>=entry && dest<range->second && work.size()<FactoryBudget::paths &&
                    std::find(p.back_edges.begin(),p.back_edges.end(),pc)==p.back_edges.end()) {
                    auto &taken=work.emplace_back(p);
                    taken.ip=static_cast<std::uint32_t>(dest);
                    if (equality) taken.zero=z;
                    if (dest<=pc) taken.back_edges.push_back(pc);
                } else if (publication && (!forced || *p.zero==z)) publication->partial=true;
                if (cat==ZYDIS_CATEGORY_UNCOND_BR || (forced && *p.zero==z)) break;
                if (equality) p.zero=!z;
            } else if (!transfer(image,slots,p,pc,ins,v)) {
                if (publication) publication->partial=true;
                break;
            }
        }
    }
}

struct Use {
    Pointer record,manager,object;
    std::uint32_t ip=0;
    ZydisRegister input=ZYDIS_REGISTER_NONE;
};

std::optional<std::uint32_t> method(const Image &image,FilePointers &slots,std::uint32_t table,unsigned slot) {
    if (std::uint64_t(table)+slot+8>image.pe.image_size || !image.readonly_section(table,slot+8)) return {};
    std::optional<std::uint32_t> target;
    for (unsigned off=0;off<=slot;off+=8) {
        target=slots.get(table+off);
        if (!target || image.at(*target,true).empty()) return {};
    }
    return target;
}
} // namespace

std::vector<CallbackWriteTarget> xref::published_callback_writes(const Image &image,FilePointers &slots,
    const FlowListing &code,std::uint32_t entry,const InitialPointerPath &reader,std::uint32_t write,int reg,bool &partial) {
    if (reader.count<2 || image.dump || image.is_macho() || image.go_code(entry) || reg<0 || reg>=16 ||
        !slots.writable(reader.root) || image.guard_slots().overlaps(reader.root) || !image.import_slot_name(reader.root).empty())
        return {};
    const auto &abi=abi_at(image,entry);
    if (abi.id!=AbiId::Win64 && abi.id!=AbiId::SysV64) return {};
    const auto owner=image.runtime_piece(entry);
    if (!owner || owner->entry!=entry) {partial=true;return {};}
    ReceiverObservation publication{.code=code,.abi=abi,.partial=partial,.reader=&reader,.write=write,
                                    .reg=static_cast<unsigned>(reg)};
    unsigned fuel=CallbackWriteBudget::publication_instructions;
    walk_factory_paths(image,slots,entry,0,nullptr,fuel,0,&publication);
    partial|=!fuel;
    return publication.verify(image,slots);
}

std::vector<CallbackWriteTarget> xref::returned_callback_writes(const Image &image,FilePointers &slots,
    const FlowListing &code,const DispatchInput &input,bool &partial) {
    if (!input.getter_call || !input.getter_entry || input.slot<0 || input.slot>=32768 || image.dump ||
        image.is_macho() || image.go_code(input.getter_entry)) return {};
    const auto &abi=abi_at(image,input.getter_entry);
    if (abi.id!=AbiId::Win64 && abi.id!=AbiId::SysV64) return {};
    const auto owner=image.runtime_piece(input.getter_entry);
    if (!owner || owner->entry!=input.getter_entry) {partial=true;return {};}
    ReceiverObservation returned{.code=code,.abi=abi,.partial=partial,.producer=input.getter_call,
                                 .getter=input.getter_entry,.method_slot=static_cast<unsigned>(input.slot)};
    unsigned fuel=CallbackWriteBudget::publication_instructions;
    walk_factory_paths(image,slots,input.getter_entry,0,nullptr,fuel,0,&returned);
    partial|=!fuel;
    return returned.verify(image,slots);
}

// Only on an explicit callback query. Interpret the caller using the
// same register, lane and memory identities as the factory path. A
// conditional binding is evidence for one reachable use of the record.
void nested_callbacks(const Image &image,const FlowListing &code,std::uint32_t home,
                      std::uint32_t producer,std::uint32_t entry,std::span<const std::int64_t> offsets,
                      std::vector<CallbackBinding> &bindings) {
    if (code.overlapping || code.resume || !code.partial.empty() || code.ops.empty() ||
        code.ops.front().ip!=home || code.ops.size()>16384) return;
    xref::FilePointers slots(image);
    Path p{};
    p.regs[4]={Stack};
    p.factories.resize(FirstResult);
    std::map<std::uint32_t,std::vector<std::pair<std::uint32_t,std::uint32_t>>> cache;
    unsigned item=0,fuel=16384;
    auto emit=[&](const Use &use) {
        ++item;
        const auto object=use.object;
        if (object.space<FirstResult || object.space>=p.factories.size() || object.offset) return;
        const auto getter=p.factories[object.space];
        if (!getter) return;
        auto [it,inserted]=cache.try_emplace(getter);
        if (inserted) {
            std::vector<std::uint32_t> tables;
            unsigned budget=std::min(fuel,2048u);
            const auto before=budget;
            walk_factory_paths(image,slots,getter,0,&tables,budget);
            fuel-=before-budget;
            std::sort(tables.begin(),tables.end());
            tables.erase(std::unique(tables.begin(),tables.end()),tables.end());
            for (auto table:tables)
                if (auto target=method(image,slots,table,static_cast<unsigned>(offsets.back())))
                    it->second.emplace_back(table,*target);
        }
        for (auto [table,target]:it->second)
            bindings.push_back({target,use.ip,use.input,false,table,getter,item});
    };
    auto find_use=[&](std::uint32_t pc,std::uint32_t dest)->Use {
        Use use;
        for (unsigned arg:{1u,2u,8u,9u}) {
            const auto base=p.regs[arg];
            if (base.space!=Stack || base.offset<p.regs[4].offset+32 || (base.offset&7) ||
                base.offset+32>0 || p.load(base.add(24))!=Pointer{Global,entry}) continue;
            const auto manager=p.load(base.add(16));
            if (manager.space!=Global || manager.offset<=0 || manager.offset>=image.pe.image_size ||
                manager.offset==entry || image.at(static_cast<std::uint32_t>(manager.offset),true).empty()) continue;
            const auto input=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+arg);
            if (dest!=UINT32_MAX && !consumes_record(image,dest,input,static_cast<unsigned>(offsets[0]))) continue;
            auto object=p.load(base.add(offsets[0]));
            if (offsets.size()==4) {
                if (object.space!=Stack) continue;
                const auto member=object.add(offsets[1]);
                if (member.offset<p.regs[4].offset+32 || member.offset+8>0 ||
                    (member.offset<base.offset+32 && member.offset+8>base.offset)) continue;
                object=p.load(member);
            }
            if (use.ip) return {}; // ambiguous record argument
            use={base,manager,object,pc,input};
        }
        return use;
    };
    Use pending;
    bool produced=false;
    std::uint32_t site=0;
    auto op=code.ops.begin();
    // Do not infer an array length from adjacent stores. Follow a loop
    // only when its back edge is proved by the current pointer comparison.
    // An earlier exit can skip later uses, hence the per-item condition.
    for (unsigned steps=0;steps<4096 && op!=code.ops.end() && item<128;++steps) {
        const auto pc=op->ip;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(pc,true),ins,v) || op->length!=ins.length ||
            terminal_instruction(ins,image.pe.subsystem)) break;
        if (pc==producer) produced=true;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL) {
            if (pending.ip) {
                // An indirect recipient has no body to inspect. Require
                // cleanup through the same manager with both aliases.
                const auto rec=pending.record;
                if (v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || p.reg(v[0].reg.value)!=pending.manager ||
                    p.regs[1]!=rec || p.regs[2]!=rec || p.load(rec.add(16))!=pending.manager ||
                    p.load(rec.add(24))!=Pointer{Global,entry}) break;
                emit(pending);
                pending={};
            } else if (produced) {
                if (site && pc!=site) break;
                const auto use=find_use(pc,op->target);
                if (!use.ip) break;
                site=pc;
                if (op->target==UINT32_MAX) pending=use;
                else emit(use);
            }
            std::uint32_t token=0;
            if (op->target!=UINT32_MAX && ins.raw.imm[0].is_relative) {
                token=static_cast<std::uint32_t>(p.factories.size());
                p.factories.push_back(op->target);
            }
            p.call(token);
        } else if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
            const auto dest=op->target;
            if (dest==UINT32_MAX) break;
            const bool z=ins.mnemonic==ZYDIS_MNEMONIC_JZ;
            const bool known=(z || ins.mnemonic==ZYDIS_MNEMONIC_JNZ) && p.zero.has_value();
            if (!known && (dest<=pc || !item || pending.ip)) break;
            if (cat==ZYDIS_CATEGORY_UNCOND_BR || (known && *p.zero==z)) {
                if (dest<=pc && (!site || dest>site || pending.ip)) break;
                op=std::lower_bound(code.ops.begin(),code.ops.end(),dest,
                    [](const auto &x,auto at){return x.ip<at;});
                if (op==code.ops.end() || op->ip!=dest) break;
                continue;
            }
            if (dest<=pc) break;
        } else if (op->flow!=Flow::Next || !transfer(image,slots,p,pc,ins,v)) break;
        if (++op!=code.ops.end() && op->ip!=pc+ins.length) break;
    }
}
} // namespace dfa::native
