#include "native_dispatch_registers.hpp"
#include "native_dispatch_targets.hpp"
#include "native_transfer_walk.hpp"
#include <map>

namespace dfa::native {
struct Image::CallbackWrites {
    // (pointer variable, member offset). UINT32_MAX denotes a write to
    // the variable itself, as distinct from a write at object offset zero.
    struct Selector {
        ZydisRegister reg=ZYDIS_REGISTER_NONE;
        std::uint32_t value=0;
    };
    struct Group {
        DispatchMappings::Rows rows;
        std::uint32_t setter=0;
        ZydisRegister input=ZYDIS_REGISTER_NONE;
        Selector selector;
        std::uint32_t member=UINT32_MAX;
        bool abi=false;
    };
    std::map<std::pair<std::uint32_t,std::uint32_t>,Group> fields;
};

namespace xref {
namespace {
constexpr auto direct=UINT32_MAX;

bool data_slot(const Image &image,FilePointers &slots,std::uint32_t rva) {
    return rva && slots.writable(rva) && !image.guard_slots().overlaps(rva) && image.import_slot_name(rva).empty();
}

bool named_variable(const Image &image,FilePointers &slots,std::uint32_t rva) {
    return data_slot(image,slots,rva) && !image.export_aliases(rva).empty();
}

// Probe only bounded prefixes of public functions. A byte match selects
// work. Only a subsequent walk from the entry may produce evidence.
enum class Probe { Skip, Public, Store };
Probe candidate(const Image &image,FilePointers &slots,std::uint32_t entry,std::uint32_t end) {
    bool store=false;
    auto bytes=image.at(entry,true);
    bytes=bytes.first(std::min<std::size_t>({bytes.size(),end-entry,1024}));
    for (std::size_t i=0;i+7<=bytes.size();++i) {
        const auto *p=bytes.data()+i;
        if ((p[2]&0xc7)!=5) continue;
        const bool gpr=(p[0]&0xf8)==0x48 && (p[1]==0x8b || p[1]==0x89);
        const bool xmm=p[0]==0x0f && (p[1]==0x11 || p[1]==0x29 || p[1]==0x7f || p[1]==0xd6);
        if (!gpr && !xmm) continue;
        const auto addr=std::int64_t(entry)+static_cast<std::int64_t>(i)+7+load_word<std::int32_t>(p+3);
        if (addr<=0 || addr>=image.pe.image_size) continue;
        const auto slot=static_cast<std::uint32_t>(addr);
        if (gpr && named_variable(image,slots,slot)) return Probe::Public;
        if (!store && (xmm || p[1]==0x89) && data_slot(image,slots,slot)) store=true;
    }
    return store ? Probe::Store : Probe::Skip;
}

using Value=DispatchValue;
Value code(const Image &image,std::uint32_t rva) {
    if (!rva || !image.readonly_section(rva,1,true)) return {};
    const auto piece=image.runtime_piece(rva);
    if (piece && piece->entry!=rva) return {};
    ZydisDecodedInstruction first;
    if (!intel_decoder().read(image.at(rva,true),first,nullptr)) return {};
    return {rva,Value::Code};
}

struct Write {
    std::uint32_t variable=0,offset=0,bytes=0;
    DispatchPair lanes{};
};
struct Node {
    unsigned index=UINT32_MAX;
    Write write;
    std::uint32_t next=0,end=0,equal=0;
    bool inverted=false,returns=false;
    Image::CallbackWrites::Selector selector;
};

void transfer(DispatchStep op,FilePointers &slots,Write &write) {
    write={};
    auto &[image,ip,ins,operands,regs]=op;
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        for (unsigned i=0;i<regs.size();++i) if (regs[i].kind) {
            const bool kept=i<16 ? (win64_abi.preserved_gpr()>>i)&1 : (win64_abi.preserved_xmm()>>((i-16)/2))&1;
            if (kept) regs[i].abi=true;
            else regs[i]={};
        }
        return;
    }
    auto load=[&](const ZydisDecodedOperand &src,auto addr) {
        DispatchPair result{};
        if (addr) {
            if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) result[0]=code(image,*addr);
            else if (src.size==64 && named_variable(image,slots,*addr)) result[0]={*addr,Value::Object};
            else if (slots.fixed_word(*addr,src.size/8))
                for (unsigned i=0;i<src.size/64;++i)
                    if (const auto ptr=slots.get(*addr+8*i)) result[i]=code(image,*ptr);
        } else if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA) {
            const auto base=op.address(src);
            if (base.kind==Value::Pointer && base.off<=0xfff0)
                for (unsigned i=0;i<src.size/64;++i)
                    result[i]={base.id,Value::Member,base.abi,base.off+8*i};
        }
        return result;
    };
    op.apply(load,[&](unsigned j,const auto &dst,DispatchPair value) {
        if (j || !dst.size) return;
        const auto base=op.address(dst);
        if (base.kind==Value::Object) {
            for (auto &x:value) x.abi|=base.abi;
            write={base.id,base.off,dst.size/8u,value};
        } else if (const auto addr=static_address(image,ip,ins,dst))
            write={*addr,direct,dst.size/8u,value};
    });
}

struct CallbackFlow {
    const Image &image;
    FilePointers &slots;
    std::uint32_t entry,end;
    unsigned &budget;
    bool inferred,linear=true,returned=false;
    unsigned visits=0;
    std::map<std::uint32_t,Node> nodes;

    unsigned *slot(std::uint32_t ip,bool) {return &nodes[ip].index;}
    // At a join, a literal must agree across all ordinary incoming paths.
    // A conflicting definition, including a partial register write, kills it.
    bool merge(DispatchRegisters &dst,const DispatchRegisters &src) {
        bool changed=false;
        for (unsigned i=0;i<dst.size();++i) {
            auto &v=dst[i];
            if (!v.kind) continue;
            if (v.kind!=src[i].kind || v.id!=src[i].id || v.off!=src[i].off) {v={};changed=true;}
            else if (!v.abi && src[i].abi) {v.abi=true;changed=true;}
        }
        return changed;
    }
    bool visit(std::uint32_t) {
        if (!budget || ++visits>4096) return false;
        --budget;
        return true;
    }
    bool step(std::uint32_t ip,const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v,DispatchRegisters &regs) {
        auto &n=nodes.at(ip);
        n.end=ip+ins.length;
        // Recompute the candidate on every changed arrival. An earlier
        // comparison may have observed a register a later join killed.
        n.selector={};
        const auto m=ins.mnemonic;
        if (ins.operand_count_visible==2 && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].size==32) {
            const auto reg=v[0].reg.value;
            const auto id=callback_register(reg);
            if (id<16 && regs[id].kind==Value::Pointer && regs[id].id==id) {
                if (m==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    n.selector={reg,static_cast<std::uint32_t>(v[1].imm.value.u)};
                if (m==ZYDIS_MNEMONIC_TEST && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==reg)
                    n.selector={reg,0};
            }
        }
        transfer({image,ip,ins,v,regs},slots,n.write);
        if (terminal_instruction(ins,image.pe.subsystem)) {
            n.returns=returned=m==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
            return true;
        }
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
            cat==ZYDIS_CATEGORY_SYSRET) return false;
        if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
            if (inferred) return false;
            linear=false;
            if (ins.raw.imm[0].is_relative) {
                const auto to=std::int64_t(n.end)+ins.raw.imm[0].value.s;
                if (cat==ZYDIS_CATEGORY_CALL && to>=entry && to<end) return false;
                if (m==ZYDIS_MNEMONIC_JZ && to>=n.end && to<=UINT32_MAX) n.equal=static_cast<std::uint32_t>(to);
                if (m==ZYDIS_MNEMONIC_JNZ) {n.equal=n.end;n.inverted=true;}
            }
        } else n.next=n.end;
        return true;
    }

    // An equality arm must follow a comparison on an unchanged
    // input and reach a near return without another transfer.
    void selector_arms() {
        ZydisRegister reg=ZYDIS_REGISTER_NONE;
        std::array<std::uint32_t,16> seen{};
        auto ip=entry;
        for (unsigned i=0;i<seen.size();++i) {
            const auto c=nodes.find(ip);
            if (c==nodes.end() || !c->second.next) break;
            const auto [input,key]=c->second.selector;
            if (!i) reg=input;
            if (reg==ZYDIS_REGISTER_NONE || reg!=input || std::find(seen.begin(),seen.begin()+i,key)!=seen.begin()+i) break;
            seen[i]=key;
            const auto &branch=nodes.at(c->second.next);
            if (!branch.equal) break;
            ip=branch.end;
            const auto first=nodes.find(branch.equal);
            auto last=first;
            while (last!=nodes.end() && last->second.next) last=nodes.find(last->second.next);
            if (last!=nodes.end() && last->second.returns)
                for (auto it=first;it!=last;++it)
                    if (it->second.write.variable) it->second.selector={reg,key};
            if (branch.inverted) break;
        }
    }
};

// Never infer that the object still exists or that a later invocation
// must use its initial callback.
void collect_writes(const Image &image,FilePointers &slots,std::uint32_t entry,std::uint32_t end,
                    unsigned &budget,Image::CallbackWrites &out,bool inferred) {
    CallbackFlow flow{image,slots,entry,end,budget,inferred};
    if (!transfer_walk(image,entry,end,dispatch_inputs(),flow) || (inferred && !flow.returned)) return;
    auto &nodes=flow.nodes;
    // Reject overlapping decodes and writes immediately superseded in
    // the same block. An overwritten qword must not erase its sibling.
    for (auto it=nodes.begin();it!=nodes.end();++it) {
        const auto &[ip,n]=*it;
        if (std::next(it)!=nodes.end() && std::next(it)->first<n.end) return;
    }
    if (!flow.linear) flow.selector_arms();
    for (const auto &[ip,n]:nodes) {
        const auto &w=n.write;
        if (!w.variable) continue;
        for (unsigned lane=0;lane<2 && lane*8+8<=w.bytes;++lane) {
            const auto value=w.lanes[lane];
            // A literal is a conditional target. A caller-supplied value
            // explains why this list is open, but is never itself an edge.
            // Do not advertise an unguarded setter if an input was checked.
            const bool path=(flow.linear && flow.returned) || (n.selector.reg!=ZYDIS_REGISTER_NONE &&
                            value.id!=callback_register(n.selector.reg));
            const bool setter=(value.kind==Value::Pointer || value.kind==Value::Member) && path;
            if (!setter && value.kind!=Value::Code) continue;
            const auto absolute=w.offset==direct;
            const auto variable=absolute ? w.variable+lane*8 : w.variable;
            if (absolute && (variable<w.variable || !data_slot(image,slots,variable))) continue;
            const auto field=absolute ? direct : w.offset+lane*8;
            auto next=n.next;
            while (next) {
                const auto &after=nodes.at(next);
                const auto &later=after.write;
                // A byte within an exported pointer generally has no symbol.
                // Compare every recorded absolute store, including unaligned ones.
                if (absolute ? (later.offset==direct && later.variable<std::uint64_t(variable)+8 &&
                                std::uint64_t(later.variable)+later.bytes>variable)
                             : (later.variable==variable && later.offset!=direct &&
                                later.offset<field+8 && later.offset+later.bytes>field)) break;
                next=after.next;
            }
            if (next) continue;
            auto &group=out.fields[{variable,field}];
            if (setter) {
                if (!group.setter) {
                    group.setter=entry;
                    group.input=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+value.id);
                    group.selector=n.selector;
                    if (value.kind==Value::Member) group.member=value.off;
                }
                continue;
            }
            group.rows.emplace_back(ip,value.id);
            group.abi|=value.abi;
        }
    }
}

void collect(const Image &image,FilePointers &slots) {
    auto result=std::make_shared<Image::CallbackWrites>();
    // Keep stores to private slots from exhausting the object analysis budget.
    unsigned budget=128*1024,private_budget=64*1024,probes=0;
    for (const auto entry:image.executable_exports()) {
        if ((!budget && !private_budget) || ++probes>8192) break;
        const auto range=image.function_range(entry);
        if (entry>=image.pe.image_size || (range && range->first!=entry)) continue;
        const auto length=range ? range->second-entry :
            image.inferred_length(entry,std::min<std::size_t>(image.at(entry,true).size(),128));
        if (!length || length>image.pe.image_size-entry) continue;
        const auto end=entry+static_cast<std::uint32_t>(length);
        const auto probe=candidate(image,slots,entry,end);
        if (probe==Probe::Skip) continue;
        auto &left=range && probe==Probe::Public ? budget : private_budget;
        if (left) collect_writes(image,slots,entry,end,left,*result,!range);
    }
    for (auto &[key,group]:result->fields) {
        auto &rows=group.rows;
        std::sort(rows.begin(),rows.end());
        rows.erase(std::unique(rows.begin(),rows.end()),rows.end());
    }
    image.callback_writes=std::move(result);
}
} // namespace

std::string callback_writes(const Image &image,FilePointers &slots,const DispatchInput &info,DispatchPreview *preview) {
    if (info.compared && !info.excluded) return {};
    const auto variable=info.instance ? info.instance : info.global;
    if (image.symbols || !image.xref_dirs.exports.present || !data_slot(image,slots,variable)) return {};
    if (info.instance && image.export_aliases(variable).empty()) return {};
    std::call_once(image.callback_writes_once,[&]{collect(image,slots);});
    const auto &fields=image.callback_writes->fields;
    const auto found=fields.find({variable,info.instance ? static_cast<std::uint32_t>(info.slot) : direct});
    if (found==fields.end()) return {};
    const auto &group=found->second;
    std::string external;
    if (group.setter) {
        std::string arg=ZydisRegisterGetString(group.input);
        if (group.member!=direct) arg="["+arg+(group.member ? "+0x"+hex_rva(group.member) : std::string{})+"]";
        external=" ; setter +0x"+hex_rva(group.setter)+"("+arg+")";
        if (group.selector.reg!=ZYDIS_REGISTER_NONE)
            external+=std::string(" if ")+ZydisRegisterGetString(group.selector.reg)+"=0x"+hex_rva(group.selector.value);
    }
    if (group.rows.empty()) return external;
    DispatchMappings selected{group.rows,false,group.abi,false,true};
    if (info.excluded) {
        DispatchMappings::Rows keep;
        for (auto row:group.rows) if (row.second!=info.excluded) keep.push_back(row);
        if (keep.empty()) return external;
        selected.own(std::move(keep));
    }
    if (preview) preview->mappings=selected;
    const auto rows=selected.rows;
    std::string note;
    if (rows.size()==1)
        note=" ; if write +0x"+hex_rva(rows.front().first)+" retained => +0x"+hex_rva(rows.front().second);
    else note=" ; "+std::to_string(rows.size())+" callback writes [*] if retained";
    note+=external;
    if (group.abi) note+=" (Win64 ABI)";
    return note;
}
} // namespace xref
} // namespace dfa::native
