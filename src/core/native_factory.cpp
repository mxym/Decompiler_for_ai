#include "native_function.hpp"
#include "native_callback_lanes.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_indirect.hpp"

namespace dfa::native {
namespace {
using namespace xref;
// Stack and image locations have fixed identities. Each executed call
// receives a separate token for its result, without assuming that the
// callee is an allocator. Only a later vptr store and RET can use it.
enum Space : std::uint32_t { Unknown, Stack, Global, FirstResult };
struct Pointer {
    std::uint32_t space=Unknown;
    std::int64_t offset=0;
    bool operator==(const Pointer &) const = default;

    Pointer add(std::int64_t n) const {
        return space ? Pointer{space,offset+n} : Pointer{};
    }
};
struct Cell { Pointer at,value; };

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

    Pointer reg(ZydisRegister r) const {
        if (r<ZYDIS_REGISTER_RAX || r>ZYDIS_REGISTER_R15) return {};
        return regs[r-ZYDIS_REGISTER_RAX];
    }
    Pointer load(Pointer at) const {
        for (const auto &cell:cells) if (cell.at==at) return cell.value;
        return {};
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
            return at.space==cell.at.space && at.offset<cell.at.offset+8 && at.offset+bytes>cell.at.offset;
        });
    }
    void store(FilePointers &slots,Pointer at,unsigned bytes,Pointer value) {
        invalidate(at,bytes);
        if (!at.space || bytes!=8 || !value.space || cells.size()>=256) return;
        if (at.space==Stack && (at.offset<regs[4].offset || at.offset+8>0)) return;
        if (at.space==Global && (at.offset<=0 || at.offset>UINT32_MAX ||
            !slots.writable(static_cast<std::uint32_t>(at.offset)))) return;
        cells.push_back({at,value});
    }
    void call(std::uint32_t token) {
        // Win64 outgoing shadow space and the callee's return address
        // are not local spills. An explicitly passed spill may be written.
        invalidate(regs[4].add(-8),40);
        for (unsigned i:{1u,2u,8u,9u}) {
            if (regs[i].space==Stack || regs[i].space==Global) invalidate(regs[i],8);
        }
        for (unsigned i:{0u,1u,2u,8u,9u,10u,11u}) regs[i]={};
        std::fill(regs.begin()+16,regs.begin()+28,Pointer{}); // XMM0..5 are volatile.
        regs[0]={token,0};
        zero.reset();
    }
};

Pointer address(const Image &image,const Path &p,std::uint32_t ip,const ZydisDecodedInstruction &ins,
                const ZydisDecodedOperand &op) {
    if (ins.address_width!=64 || op.mem.index!=ZYDIS_REGISTER_NONE ||
        op.mem.segment==ZYDIS_REGISTER_FS || op.mem.segment==ZYDIS_REGISTER_GS) return {};
    if (const auto slot=static_address(image,ip,ins,op)) return {Global,*slot};
    return p.reg(op.mem.base).add(op.mem.disp.value);
}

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
            p.store(slots,p.regs[4],8,p.reg(v[0].reg.value));
        } else {
            p.regs[v[0].reg.value-ZYDIS_REGISTER_RAX]=p.load(sp);
            p.invalidate(sp,8);
            p.regs[4]=sp.add(8);
        }
        return p.regs[4].offset<=0;
    }
    // Evaluate both lanes before invalidating either destination. The low
    // lane often contains the old value of the destination register.
    Pointer values[2];
    auto source=[&](const ZydisDecodedOperand &src,unsigned lane=0)->Pointer {
        if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto id=callback_register(src.reg.value);
            if (id<16) return !lane && src.size==64 ? p.regs[id] : Pointer{};
            if (id<48) return p.regs[id+lane];
        } else if (src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.size>=64*(lane+1)) {
            const auto at=address(image,p,ip,ins,src).add(lane*8);
            if (at.space==Global && at.offset>0 && at.offset<=UINT32_MAX)
                if (auto ptr=slots.mapped(static_cast<std::uint32_t>(at.offset))) return {Global,*ptr};
            return p.load(at);
        }
        return {};
    };
    if (ins.operand_count_visible==2 && v[0].size==64) {
        if (m==ZYDIS_MNEMONIC_LEA) values[0]=address(image,p,ip,ins,v[1]);
        else if (m==ZYDIS_MNEMONIC_MOV) values[0]=source(v[1]);
        else if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) &&
                 v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto n=v[1].imm.value.s;
            if (n<INT32_MIN || n>INT32_MAX) return false;
            values[0]=p.reg(v[0].reg.value).add(m==ZYDIS_MNEMONIC_SUB ? -n : n);
        } else if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
            const auto a=source(v[0]),b=source(v[1]);
            if (a.space==Stack || a.space==Global) {
                if (a.space==b.space && m==ZYDIS_MNEMONIC_CMP) p.zero=a==b;
                if (a==b && m==ZYDIS_MNEMONIC_TEST) p.zero=false;
            }
        }
    }
    for (unsigned n=0;n<2;++n)
        if (auto from=callback_lane(ins,n)) values[n]=source(lane_operand(v,*from),from->lane);
    if (resets_callback_lanes(m)) std::fill(p.regs.begin()+16,p.regs.end(),Pointer{});
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto &op=v[i];
        if (op.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto at=address(image,p,ip,ins,op);
        if (at.space!=Stack) p.forwarding=false;
        if (ins.attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE)) {
            p.invalidate({},0);
        } else if (!i && op.size==128) {
            p.store(slots,at,8,values[0]);
            p.store(slots,at.add(8),8,values[1]);
        } else p.store(slots,at,op.size/8,i ? Pointer{} : values[0]);
    }
    for (unsigned i=0;i<ins.operand_count;++i) {
        const auto &op=v[i];
        if (op.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(op.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto id=callback_register(op.reg.value);
        if (id==48) continue;
        p.regs[id]=i ? Pointer{} : values[0];
        if (id>=16) p.regs[id+1]=i ? Pointer{} : values[1];
    }
    if (p.regs[4].space!=Stack || p.regs[4].offset>0 || p.regs[4].offset<-(1<<20)) return false;
    if (sp.offset<p.regs[4].offset) p.invalidate(sp,static_cast<unsigned>(p.regs[4].offset-sp.offset));
    return true;
}

// Only witness a candidate on a single normal-return path, including
// paths which publish a new object and jump back to the common getter.
// A static slot's file contents never establish an object or a mapping.
void factory_tables(const Image &image,FilePointers &slots,std::uint32_t entry,std::int64_t displacement,
                    std::vector<std::uint32_t> &tables,unsigned &fuel,unsigned depth=0) {
    const auto range=image.function_range(entry);
    if (depth>=4 || !fuel || !range || range->first!=entry || range->second-entry>16384) return;
    std::vector<Path> work(1);
    work.front().ip=entry;
    work.front().regs[4]={Stack};
    std::uint32_t next=FirstResult;
    for (std::size_t n=0;n<work.size() && fuel;++n) {
        auto p=std::move(work[n]);
        while (fuel && p.ip>=entry && p.ip<range->second) {
            --fuel;
            const auto pc=p.ip;
            ZydisDecodedInstruction ins;
            ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
            if (!intel_decoder().read_data(image.at(pc,true),ins,v) || ins.length>range->second-pc) break;
            p.ip+=ins.length;
            const auto cat=ins.meta.category;
            if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
                const auto object=p.regs[0].add(displacement);
                if (p.regs[4].offset || object.space<Global || object.offset<0 || object.offset>UINT32_MAX) break;
                // A forwarding getter may return a subobject of a shared
                // instance. Carry the adjustment into the callee, and
                // require a store to that exact subobject on a return path.
                if (object.space>=FirstResult && p.forwarding && p.delegate) {
                    factory_tables(image,slots,p.delegate,object.offset,tables,fuel,depth+1);
                    break;
                }
                const auto table=p.load(object);
                if (table.space!=Global || table.offset<=0 || table.offset>UINT32_MAX || (table.offset&7)) break;
                const auto addr=static_cast<std::uint32_t>(table.offset);
                if (const auto first=slots.get(addr); first && !image.at(*first,true).empty()) tables.push_back(addr);
                break;
            }
            if (terminal_instruction(ins,image.pe.subsystem) || cat==ZYDIS_CATEGORY_INTERRUPT ||
                cat==ZYDIS_CATEGORY_SYSCALL || cat==ZYDIS_CATEGORY_SYSTEM) break;
            const auto dest=ins.raw.imm[0].is_relative ? std::int64_t(p.ip)+ins.raw.imm[0].value.s : -1;
            if (cat==ZYDIS_CATEGORY_CALL) {
                const bool known=dest>0 && dest<image.pe.image_size &&
                    !image.at(static_cast<std::uint32_t>(dest),true).empty();
                if (!known || p.delegate) p.forwarding=false;
                else p.delegate=static_cast<std::uint32_t>(dest);
                p.call(known || !import_target(image,pc,ins,v[0]).empty() ? next++ : 0u);
            } else if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                const bool z=ins.mnemonic==ZYDIS_MNEMONIC_JZ;
                const bool equality=z || ins.mnemonic==ZYDIS_MNEMONIC_JNZ;
                const bool forced=equality && p.zero.has_value();
                if ((!forced || *p.zero==z) && dest>=entry && dest<range->second && work.size()<96 &&
                    std::find(p.back_edges.begin(),p.back_edges.end(),pc)==p.back_edges.end()) {
                    auto &taken=work.emplace_back(p);
                    taken.ip=static_cast<std::uint32_t>(dest);
                    if (equality) taken.zero=z;
                    if (dest<=pc) taken.back_edges.push_back(pc);
                }
                if (cat==ZYDIS_CATEGORY_UNCOND_BR || (forced && *p.zero==z)) break;
                if (equality) p.zero=!z;
            } else if (!transfer(image,slots,p,pc,ins,v)) break;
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
            factory_tables(image,slots,getter,0,tables,budget);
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
