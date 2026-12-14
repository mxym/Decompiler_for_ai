#include "native_callback_lanes.hpp"
#include "native_dispatch_targets.hpp"
#include "native_xref_decode.hpp"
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

struct Value {
    enum Kind : std::uint8_t { Unknown, Object, Code, Input, Member };
    std::uint32_t rva=0;
    Kind kind=Unknown;
    bool abi=false;
    std::uint16_t offset=0;
};
using Pair=std::array<Value,2>;
// GPRs occupy 0..15. Keep the low and high qwords of each XMM separately.
using Registers=std::array<Value,48>;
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
    Pair lanes{};
};
struct Node {
    Registers in{};
    Write write;
    std::uint32_t next=0,end=0;
    bool queued=false,returns=false;
    Image::CallbackWrites::Selector selector;
};

// At a join, a literal must agree across all ordinary incoming paths.
// A conflicting definition, including a partial register write, kills it.
bool intersect(Registers &dst,const Registers &src) {
    bool changed=false;
    for (unsigned i=0;i<dst.size();++i) {
        auto &v=dst[i];
        if (!v.kind) continue;
        if (v.kind!=src[i].kind || v.rva!=src[i].rva || v.offset!=src[i].offset) {v={};changed=true;}
        else if (!v.abi && src[i].abi) {v.abi=true;changed=true;}
    }
    return changed;
}

Pair read(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedInstruction &ins,
          const ZydisDecodedOperand &src,const Registers &regs) {
    Pair result{};
    if (src.size!=64 && src.size!=128) return result;
    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
        const auto id=callback_register(src.reg.value);
        if (id<48) result[0]=regs[id];
        if (id>=16 && id<48 && src.size==128) result[1]=regs[id+1];
    } else if (const auto addr=static_address(image,ip,ins,src)) {
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) result[0]=code(image,*addr);
        else if (src.size==64 && named_variable(image,slots,*addr)) result[0]={*addr,Value::Object};
        else if (slots.fixed_word(*addr,src.size/8)) {
            for (unsigned i=0;i<src.size/64;++i)
                if (const auto ptr=slots.get(*addr+8*i)) result[i]=code(image,*ptr);
        }
    } else if (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
               ins.address_width==64 && src.mem.index==ZYDIS_REGISTER_NONE &&
               src.mem.segment!=ZYDIS_REGISTER_FS && src.mem.segment!=ZYDIS_REGISTER_GS &&
               src.mem.disp.value>=0 && src.mem.disp.value<=0xfff0) {
        const auto id=callback_register(src.mem.base);
        if (id<16 && regs[id].kind==Value::Input) {
            for (unsigned i=0;i<src.size/64;++i)
                result[i]={regs[id].rva,Value::Member,regs[id].abi,static_cast<std::uint16_t>(src.mem.disp.value+8*i)};
        }
    }
    return result;
}

void transfer(const Image &image,FilePointers &slots,std::uint32_t ip,const ZydisDecodedInstruction &ins,
              const ZydisDecodedOperand *v,Registers &regs,Write &write) {
    write={};
    if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
        for (unsigned i=0;i<regs.size();++i) if (regs[i].kind) {
            if (i<16 ? win64_nonvolatile_gpr(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+i)) : i>=28)
                regs[i].abi=true;
            else regs[i]={};
        }
        return;
    }
    if (resets_callback_lanes(ins.mnemonic)) std::fill(regs.begin()+16,regs.end(),Value{});
    Pair value{};
    if (ins.operand_count_visible==2 && (ins.mnemonic==ZYDIS_MNEMONIC_LEA || ins.mnemonic==ZYDIS_MNEMONIC_MOV)) {
        value[0]=read(image,slots,ip,ins,v[1],regs)[0];
    } else if (ins.operand_count_visible && v[0].size<=128) {
        for (unsigned i=0;i<2;++i) {
            const auto from=callback_lane(ins,i);
            if (from) value[i]=read(image,slots,ip,ins,lane_operand(v,*from),regs)[from->lane];
        }
    }
    if (ins.operand_count_visible && v[0].type==ZYDIS_OPERAND_TYPE_MEMORY &&
        (v[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && ins.address_width==64 && v[0].size &&
        v[0].mem.segment!=ZYDIS_REGISTER_FS && v[0].mem.segment!=ZYDIS_REGISTER_GS &&
        v[0].mem.index==ZYDIS_REGISTER_NONE) {
        const auto base=callback_register(v[0].mem.base);
        const auto off=v[0].mem.disp.value;
        if (base<16 && regs[base].kind==Value::Object && off>=0 && off<=(1<<20)) {
            for (auto &x:value) x.abi|=regs[base].abi;
            write={regs[base].rva,static_cast<std::uint32_t>(off),v[0].size/8u,value};
        } else if (const auto addr=static_address(image,ip,ins,v[0]);addr)
            write={*addr,direct,v[0].size/8u,value};
    }
    for (unsigned j=0;j<ins.operand_count;++j) {
        if (v[j].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[j].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
        const auto dst=callback_register(v[j].reg.value);
        if (dst>=48) continue;
        regs[dst]=!j && v[j].size>=64 ? value[0] : Value{};
        if (dst>=16) regs[dst+1]=!j && v[j].size==128 ? value[1] : Value{};
    }
}

// A public setter may select a destination by an integer argument before
// copying an array of callbacks. Only accept an equality arm reached from
// an unmodified argument, followed by straight-line code ending in a RET.
void selector_arms(const Image &image,std::uint32_t entry,std::map<std::uint32_t,Node> &nodes) {
    ZydisRegister reg=ZYDIS_REGISTER_NONE;
    std::array<std::uint32_t,16> seen{};
    auto ip=entry;
    for (unsigned i=0;i<seen.size();++i) {
        ZydisDecodedInstruction cmp,branch;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        const auto c=nodes.find(ip);
        if (c==nodes.end() || !c->second.next || !intel_decoder().read_data(image.at(ip,true),cmp,v) ||
            cmp.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size!=32) break;
        if (!i) reg=v[0].reg.value;
        const auto id=callback_register(reg);
        if (v[0].reg.value!=reg || id>=16 || c->second.in[id].kind!=Value::Input || c->second.in[id].rva!=id) break;
        std::uint32_t key=0;
        if (cmp.mnemonic==ZYDIS_MNEMONIC_CMP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            key=static_cast<std::uint32_t>(v[1].imm.value.u);
        else if (cmp.mnemonic!=ZYDIS_MNEMONIC_TEST || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].reg.value!=reg) break;
        if (std::find(seen.begin(),seen.begin()+i,key)!=seen.begin()+i) break;
        seen[i]=key;
        const auto j=nodes.find(c->second.next);
        if (j==nodes.end() || !intel_decoder().read(image.at(j->first,true),branch,nullptr) ||
            !branch.raw.imm[0].is_relative ||
            (branch.mnemonic!=ZYDIS_MNEMONIC_JZ && branch.mnemonic!=ZYDIS_MNEMONIC_JNZ)) break;
        ip=j->second.end;
        const auto arm=std::int64_t(ip)+(branch.mnemonic==ZYDIS_MNEMONIC_JZ ? branch.raw.imm[0].value.s : 0);
        if (arm<ip || arm>UINT32_MAX) break;
        const auto first=nodes.find(static_cast<std::uint32_t>(arm));
        auto last=first;
        while (last!=nodes.end() && last->second.next) last=nodes.find(last->second.next);
        if (last!=nodes.end() && last->second.returns) {
            for (auto it=first;it!=last;++it)
                if (it->second.write.variable) it->second.selector={reg,key};
        }
        if (branch.mnemonic==ZYDIS_MNEMONIC_JNZ) break;
    }
}

// Never infer that the object still exists or that a later invocation
// must use its initial callback.
void walk(const Image &image,FilePointers &slots,std::uint32_t entry,std::uint32_t end,
          unsigned &budget,Image::CallbackWrites &out,bool inferred) {
    std::map<std::uint32_t,Node> nodes;
    std::vector<std::uint32_t> pending;
    auto push=[&](std::uint32_t ip,const Registers &regs) {
        auto [it,fresh]=nodes.try_emplace(ip);
        auto &node=it->second;
        if (fresh) node.in=regs;
        else if (!intersect(node.in,regs) || node.queued) return;
        node.queued=true;
        pending.push_back(ip);
    };
    Registers inputs{};
    for (unsigned i:{1u,2u,8u,9u}) inputs[i]={i,Value::Input};
    push(entry,inputs);
    unsigned visits=0;
    bool linear=true,returned=false;
    while (!pending.empty()) {
        if (!budget || ++visits>4096) return;
        --budget;
        const auto ip=pending.back();
        pending.pop_back();
        auto &n=nodes.at(ip);
        n.queued=false;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length>end-ip) return;
        const auto next=ip+ins.length;
        n.end=next;
        auto regs=n.in;
        transfer(image,slots,ip,ins,v,regs,n.write);
        if (terminal_instruction(ins,image.pe.subsystem)) {
            n.returns=returned=ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
            continue;
        }
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
            cat==ZYDIS_CATEGORY_SYSRET) return;
        const bool branch=cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR;
        if (branch || cat==ZYDIS_CATEGORY_CALL) {
            if (inferred) return;
            linear=false;
        }
        if (branch || (cat==ZYDIS_CATEGORY_CALL && ins.raw.imm[0].is_relative)) {
            if (!ins.raw.imm[0].is_relative) return;
            const auto dest=std::int64_t(next)+ins.raw.imm[0].value.s;
            if (dest>=entry && dest<end) {
                if (!branch) return;
                push(static_cast<std::uint32_t>(dest),regs);
            }
            if (cat==ZYDIS_CATEGORY_UNCOND_BR) continue;
        }
        if (next>=end) return;
        if (!branch && cat!=ZYDIS_CATEGORY_CALL) n.next=next;
        push(next,regs);
    }
    if (inferred && !returned) return;
    // Reject overlapping decodes and writes immediately superseded in
    // the same block. An overwritten qword must not erase its sibling.
    for (auto it=nodes.begin();it!=nodes.end();++it) {
        const auto &[ip,n]=*it;
        if (std::next(it)!=nodes.end() && std::next(it)->first<n.end) return;
    }
    if (!linear) selector_arms(image,entry,nodes);
    for (const auto &[ip,n]:nodes) {
        const auto &w=n.write;
        if (!w.variable) continue;
        for (unsigned lane=0;lane<2 && lane*8+8<=w.bytes;++lane) {
            const auto value=w.lanes[lane];
            // A literal is a conditional target. A caller-supplied value
            // explains why this list is open, but is never itself an edge.
            // Do not advertise an unguarded setter if an input was checked.
            const bool path=(linear && returned) || (n.selector.reg!=ZYDIS_REGISTER_NONE &&
                            value.rva!=callback_register(n.selector.reg));
            const bool setter=(value.kind==Value::Input || value.kind==Value::Member) && path;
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
                    group.input=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+value.rva);
                    group.selector=n.selector;
                    if (value.kind==Value::Member) group.member=value.offset;
                }
                continue;
            }
            group.rows.emplace_back(ip,value.rva);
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
        if (left) walk(image,slots,entry,end,left,*result,!range);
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
