#include "native_project.hpp"
#include "native_callsite.hpp"
#include "native_function.hpp"
#include "native_noreturn.hpp"
#include "native_decode.hpp"
#include "native_bit_writes.hpp"
#include "native_field_index.hpp"
#include "native_field_listing.hpp"
#include "native_field_writes.hpp"
#include "native_slot_writes.hpp"
#include "native_stride.hpp"
#include "native_use.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"
#include "native_xref_decode.hpp"
#include <algorithm>
#include <array>
#include <tuple>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
using View=std::string_view;
constexpr U32 Missing=UINT32_MAX;

unsigned slot(Reg r) {
    const auto id=gpr_number(r);
    return id>=0 ? unsigned(id) : 16;
}

// Group-1 immediates and TEST use the width of the compared value,
// including sign extension of imm8 and r/m64,imm32 encodings.
std::optional<std::uint64_t> integer_literal(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (ins.operand_count_visible!=2 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    for (unsigned i=0;i<ins.raw.prefix_count;++i) {
        const auto p=ins.raw.prefixes[i].value;
        if (p!=0x66 && (p<0x40 || p>0x4f)) return {}; // e.g. LOCK, segment overrides
    }
    const auto &imm=ins.raw.imm[0];
    const unsigned bits=op.ops[0].size,from=imm.size;
    if ((bits!=8 && bits!=16 && bits!=32 && bits!=64) ||
        (from!=(bits==64 ? 32 : bits) && (ins.mnemonic==ZYDIS_MNEMONIC_TEST || from!=8))) return {};
    const auto encoded=UINT64_MAX>>(64-from);
    auto value=(imm.is_signed ? static_cast<std::uint64_t>(imm.value.s) : imm.value.u) & encoded;
    if (from<bits && value>>(from-1)) value|=~encoded;
    return value & (UINT64_MAX>>(64-bits));
}

// Only a direct memory operation witnesses a mask on this storage.
// Do not follow a register value, infer a bit-field or widen a partial access.
std::optional<std::uint64_t> memory_mask(const FunctionOp &op) {
    const auto m=op.ins.mnemonic;
    const bool test=m==ZYDIS_MNEMONIC_TEST;
    if (!test && m!=ZYDIS_MNEMONIC_AND && m!=ZYDIS_MNEMONIC_OR && m!=ZYDIS_MNEMONIC_XOR) return {};
    const auto &dst=op.ops[0];
    if (op.ins.operand_count_visible!=2 || dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        dst.mem.index!=ZYDIS_REGISTER_NONE ||
        dst.actions!=(test ? ZYDIS_OPERAND_ACTION_READ : ZYDIS_OPERAND_ACTION_READWRITE)) return {};
    return integer_literal(op);
}

// Only C6/C7 MOV memory destinations. Report the actual written bits,
// including the sign extension of imm32 on a 64-bit destination.
std::optional<std::uint64_t> immediate_store(const FunctionOp &op) {
    const auto &ins=op.ins;
    if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        ins.operand_count_visible!=2 || ins.opcode_map!=ZYDIS_OPCODE_MAP_DEFAULT ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto &dst=op.ops[0];
    const unsigned bits=dst.size;
    if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        dst.mem.index!=ZYDIS_REGISTER_NONE || dst.actions!=ZYDIS_OPERAND_ACTION_WRITE ||
        (bits!=8 && bits!=16 && bits!=32 && bits!=64) || ins.opcode!=(bits==8 ? 0xc6 : 0xc7)) return {};
    for (unsigned i=0;i<ins.raw.prefix_count;++i) {
        const auto p=ins.raw.prefixes[i].value;
        if ((p!=0x66 || bits!=16) && (p<0x40 || p>0x4f)) return {};
    }
    const auto &imm=ins.raw.imm[0];
    if (imm.size!=(bits==64 ? 32 : bits)) return {};
    auto value=imm.is_signed ? static_cast<std::uint64_t>(imm.value.s) : imm.value.u;
    value&=UINT64_MAX>>(64-imm.size);
    if (bits==64 && (value>>31)) value|=UINT64_MAX<<32;
    return value;
}

// Record uses of a value, not the signedness of its storage. In particular,
// MOVSX into EAX extends to 32 bits, not to the width of the enclosing RAX.
struct ReadUses {
    std::array<U32,3> sign{Missing,Missing,Missing},zero{Missing,Missing,Missing};
    U32 other=Missing,floating=Missing,scalar_load=Missing;
    ZydisMnemonic operation=ZYDIS_MNEMONIC_INVALID;
    bool packed=false;
    struct Mask { std::uint64_t value; U32 ip; ZydisMnemonic op; unsigned sites=1; };
    unsigned omitted_masks=0;
    std::unique_ptr<std::vector<Mask>> masks;

    void numeric(U32 load,U32 use,ZydisMnemonic op,bool low_lane=false) {
        // Keep a direct memory operand when one exists. A preceding
        // register copy should not displace that original witness.
        if (floating!=Missing && (scalar_load==floating)!=(load==use)) {
            other=std::min(other,load==use ? scalar_load : load);
            if (load!=use) return;
            floating=Missing;
        }
        if (use<floating) {
            floating=use;
            scalar_load=load;
            operation=op;
            packed=low_lane;
        }
    }
    void observe(U32 ip,const FunctionOp &op,unsigned operand) {
        const auto m=op.ins.mnemonic;
        const auto &dst=op.ops[0];
        if (operand==1 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>op.ops[1].size &&
            (m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVZX) &&
            (dst.size==16 || dst.size==32 || dst.size==64)) {
            auto &sites=m==ZYDIS_MNEMONIC_MOVZX ? zero : sign;
            auto &first=sites[dst.size==16 ? 0 : dst.size==32 ? 1 : 2];
            first=std::min(first,ip);
        } else if (const auto value=operand==0 ? memory_mask(op) : std::nullopt) {
            if (!masks) masks=std::make_unique<std::vector<Mask>>();
            // The page limit counts fields, not sites. Keep one address
            // per operation/value pair and count repeated static uses.
            // After eight pairs still admit the first of each remaining
            // operation, so a later write cannot disappear behind tests.
            bool seen=false;
            for (auto &mask:*masks) {
                if (mask.op!=m) continue;
                seen=true;
                if (mask.value==*value) {
                    mask.ip=std::min(mask.ip,ip);
                    ++mask.sites;
                    return;
                }
            }
            if (seen && masks->size()>=8) ++omitted_masks;
            else masks->push_back({*value,ip,m});
        } else other=std::min(other,ip);
    }

    void append(std::string &text,U32 first,unsigned width) const {
        bool annotated=false;
        auto use=[&](U32 site,View label,unsigned bits) {
            if (site==Missing) return;
            text+=annotated ? "; " : " ";
            text+=label;
            if (bits) text+=std::to_string(bits);
            if (site!=first) text+=" @+"+hex_rva(site);
            annotated=true;
        };
        for (unsigned i=0;i<sign.size();++i) {
            use(sign[i],"sign-extended to ",16u<<i);
            use(zero[i],"zero-extended to ",16u<<i);
        }
        if (floating!=Missing) {
            use(floating,"f"+std::to_string(width)+" input to "+ZydisMnemonicGetString(operation),0);
            if (scalar_load!=floating && scalar_load!=first) text+=" load@+"+hex_rva(scalar_load);
            if (packed) text+=" (low lane)";
        }
        if (masks) for (const auto &[value,ip,m,sites]:*masks) {
            const std::string prefix=m==ZYDIS_MNEMONIC_TEST ? "" : "rmw ";
            use(ip,prefix+ZydisMnemonicGetString(m)+" mask 0x"+hex_rva(value),0);
            if (sites>1) text+=" x"+std::to_string(sites);
        }
        if (omitted_masks) text+="; "+std::to_string(omitted_masks)+" more mask sites";
        if (annotated) use(other,"other read",0);
    }
};

struct Field {
    U32 ip;
    unsigned path,bits;
    std::int64_t delta;
    std::string label;
    unsigned read=0,write=0;
    bool pointer=false,overlap=false,storage=false,project_store=false;
    U32 first_read=Missing,first_write=Missing;
    Reg compress_mask=ZYDIS_REGISTER_NONE;
    View choices{};
    ReadUses uses{};
    unsigned stored_input=0;
};
// Keys are existing fields (root, displacement and width), not printed
// register names. Keep one physical example per distinct immediate. These
// are observed sites, not the possible or final values of a field.
struct Stores {
    using Site=std::pair<U32,std::uint64_t>;
    std::map<unsigned,std::vector<Site>> observations;
    static constexpr unsigned limit=12;
    void add(unsigned id,U32 ip,const FunctionOp &op) {
        if (const auto v=immediate_store(op)) {
            auto &sites=observations[id];
            if (sites.size()<limit) sites.emplace_back(ip,*v);
        }
    }
    void append(std::string &text,unsigned id,const Field &f) {
        if (f.write<2 || f.write>limit || f.pointer || f.overlap || f.storage || !f.label.empty()) return;
        auto it=observations.find(id);
        if (it==observations.end() || it->second.size()!=f.write) return;
        auto &sites=it->second;
        std::sort(sites.begin(),sites.end());
        if (std::all_of(sites.begin(),sites.end(),[&](auto p){return p.second==sites.front().second;})) return;
        std::string evidence;
        for (auto s=sites.begin();s!=sites.end();++s) {
            if (std::any_of(sites.begin(),s,[&](auto p){return p.second==s->second;})) continue;
            evidence+=" 0x"+hex_rva(s->second)+"@+"+hex_rva(s->first);
            if (evidence.size()>160) return;
        }
        text+="; static imm-store sites"+evidence;
    }
};

// A masked VMOVDQU has a nominal memory width, not a known count of
// accessed bytes. Keep its K register and lane size tied to a single
// instruction. Merge/zero describes the load destination, not a store.
struct MaskedMoves {
    struct Site { U32 ip; unsigned bits; Reg mask; bool write,zero; };
    struct Group {
        std::array<Site,6> sites{};
        unsigned used=0,merge=0,zero=0,writes=0;
    };
    std::map<unsigned,Group> observations;

    void add(unsigned id,U32 ip,const FunctionOp &op,unsigned operand) {
        const auto &ins=op.ins;
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_EVEX || ins.operand_count_visible!=3) return;
        const auto mask=ins.avx.mask;
        if (mask.reg<ZYDIS_REGISTER_K1 || mask.reg>ZYDIS_REGISTER_K7 ||
            (mask.mode!=ZYDIS_MASK_MODE_MERGING && mask.mode!=ZYDIS_MASK_MODE_ZEROING)) return;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_VMOVDQU8: case ZYDIS_MNEMONIC_VMOVDQU16:
        case ZYDIS_MNEMONIC_VMOVDQU32: case ZYDIS_MNEMONIC_VMOVDQU64: break;
        default: return;
        }
        const auto &mem=op.ops[operand];
        const bool write=operand==0,zero=mask.mode==ZYDIS_MASK_MODE_ZEROING;
        if ((!write && operand!=2) || (write && zero) ||
            !(mem.actions&(write ? ZYDIS_OPERAND_ACTION_MASK_WRITE : ZYDIS_OPERAND_ACTION_MASK_READ)) ||
            mem.size!=ins.avx.vector_length || !mem.element_size ||
            mem.element_size*mem.element_count!=mem.size) return;
        auto &group=observations[id];
        // Bound each mode separately so repeated merge loads cannot hide
        // a zeroing load or a store in the same (path, offset, width) row.
        auto &count=write ? group.writes : zero ? group.zero : group.merge;
        if (++count<=2) group.sites[group.used++]={ip,mem.element_size,mask.reg,write,zero};
    }

    void append(std::string &text,unsigned id,const Field &f) const {
        const auto it=observations.find(id);
        if (it==observations.end()) return;
        const auto &g=it->second;
        text+=f.overlap ? "; nominal width/overlap" : "; nominal width";
        for (unsigned i=0;i<g.used;++i) {
            const auto &s=g.sites[i];
            text+=s.write ? "; masked write " : "; masked read ";
            text+=std::to_string(f.bits/s.bits)+"x"+std::to_string(s.bits)+" {";
            text+=ZydisRegisterGetString(s.mask);
            text+="}";
            if (!s.write) text+=s.zero ? " dst-zero" : " dst-merge";
            text+=" @+"+hex_rva(s.ip);
        }
        if (g.merge+g.zero+g.writes>g.used) text+="; more masked sites";
        if (g.merge+g.zero<f.read) text+="; other read";
        if (g.writes<f.write) text+="; other write";
    }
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
    unsigned entry_slot=0;
    struct Return {
        U32 site=0,pointer=0,base=0;
        explicit operator bool() const { return site!=0; }
    } result{};
    static Path stack_input(unsigned id) {
        return {"*[entry_rsp+0x"+hex_rva(8*id)+"]",{},Missing,0,true,false,0,nullptr,id};
    }
    bool addressable() const {return !input_bits || input_bits==64;}
    std::string address() const {return reference ? "(&"+text+")" : text;}
    void witness(std::string &text,U32 load=0) const {
        if (result) {
            text+=" rax@+0x"+hex_rva(result.site);
            if (result.pointer) text+=" ptr@+0x"+hex_rva(result.pointer);
            if (result.base) text+=" base@+0x"+hex_rva(result.base);
        }
        if (load && load!=result.site) text+=" load@+0x"+hex_rva(load);
    }
    std::string select(const std::string &field) const {return text+(reference ? "." : "->")+field;}
};
bool pointer_name(View name,View fn) {
    if (auto at=fn.rfind("::");at!=fn.npos) fn.remove_prefix(at+2);
    if (name==fn || name.size()>32 || name=="image" || name=="entry" || register_name(name)) return false;
    for (View prefix:{"arg","v"})
        if (name.starts_with(prefix) && name.size()>prefix.size() &&
            name.find_first_not_of("0123456789",prefix.size())==name.npos) return false;
    return true;
}
bool pointer_use(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_INC:
    case ZYDIS_MNEMONIC_DEC:
        return true;
    default: return false;
    }
}
struct Pointer {
    unsigned path=0;
    std::int64_t offset=0;
    U32 load=0;
    // A join is never a definite path. Only the fields view consumes
    // this index, never names, stack slots or call arguments.
    unsigned joined=0;
    bool tracked() const { return path || joined; }
    bool operator==(const Pointer &) const =default;
};
bool pointer_select(const FunctionOp &op) {
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (op.ins.meta.category!=ZYDIS_CATEGORY_CMOV || op.ins.opcode_map!=ZYDIS_OPCODE_MAP_0F ||
        op.ins.operand_count_visible!=2 || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.size!=64 || src.size!=64 ||
        slot(dst.reg.value)>=16 || dst.reg.value==ZYDIS_REGISTER_RSP) return false;
    if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) return slot(src.reg.value)<16 && src.reg.value!=ZYDIS_REGISTER_RSP;
    return src.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins.address_width==64 && src.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           (src.mem.segment==ZYDIS_REGISTER_DS || src.mem.segment==ZYDIS_REGISTER_SS);
}
using State=std::array<Pointer,16>;
struct Edge { State state{}; unsigned arrivals=0,expected=0,changed=0; };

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
    if (!f.choices.empty()) text.append("? ").append(f.choices);
    if (f.overlap) text+=" overlap";
    if (!f.pointer && !f.overlap && !f.storage && f.label.empty()) f.uses.append(text,f.first_read,f.bits);
    p.witness(text);
    if (f.compress_mask!=ZYDIS_REGISTER_NONE && f.write==1 && !f.read && !f.overlap && f.first_write==f.ip) {
        // Selected source lanes pack into a contiguous destination prefix.
        // The K register is a site witness, not a known value or lane count.
        text+="; nominal width; compress-store prefix 0..8x64 {";
        text+=ZydisRegisterGetString(f.compress_mask);
        text+="} @+"+hex_rva(f.ip);
    }
    return text;
}

// Keep exact alternatives only when every incoming pointer has a source.
// An unknown predecessor, a fifth value or an exhausted budget discards
// the whole set. Distinct loads of one path keep their physical sites.
struct JoinedBases {
    struct Set {
        std::array<Pointer,4> items;
        unsigned used=0;
        U32 selected=Missing;
        ZydisMnemonic condition=ZYDIS_MNEMONIC_INVALID;
        bool add(Pointer p) {
            if (!p.path || p.offset<INT32_MIN || p.offset>INT32_MAX) return false;
            for (unsigned i=0;i<used;++i) if (items[i]==p) return true;
            if (used==items.size()) return false;
            items[used++]=p;
            return true;
        }
    };
    std::vector<Set> sets;

    Pointer combine(Pointer a,Pointer b,U32 selected=Missing,ZydisMnemonic condition=ZYDIS_MNEMONIC_INVALID) {
        if (sets.size()>=256 || !a.tracked() || !b.tracked()) return {};
        Set result;
        const auto include=[&](Pointer p) {
            if (!p.joined) return result.add(p);
            const auto &group=sets[p.joined-1];
            for (unsigned i=0;i<group.used;++i) {
                auto item=group.items[i];
                item.offset+=p.offset;
                if (!result.add(item)) return false;
            }
            return true;
        };
        if (!include(a) || !include(b)) return {};
        // Keep the yes/no order for two exact inputs to a CMOV. Other
        // joins have no single predicate. Sort those by access path.
        result.selected=selected;
        if (selected!=Missing && a.path && b.path) result.condition=condition;
        else for (unsigned i=1;i<result.used;++i) for (unsigned j=i;j;--j) {
            auto &x=result.items[j-1],&y=result.items[j];
            if (std::tie(x.path,x.offset,x.load)<=std::tie(y.path,y.offset,y.load)) break;
            std::swap(x,y);
        }
        sets.push_back(result);
        return {0,0,0,static_cast<unsigned>(sets.size())};
    }

    // A CMOV has a more precise row of its own. Keep the alternatives
    // for another join or select, without emitting a second access.
    std::string address(Pointer base,std::int64_t delta,View index,
                        std::span<const Path> paths,bool arm=false) const {
        const auto &set=sets[base.joined-1];
        if (set.selected!=Missing && !arm) return {};
        const bool conditional=set.condition!=ZYDIS_MNEMONIC_INVALID;
        const auto items=std::span(set.items).first(set.used);
        const auto &first=items.front();
        const bool common=!conditional && std::ranges::all_of(items,[&](auto p){return p.offset==first.offset;});
        const bool loads=common && first.load &&
            std::ranges::all_of(items,[&](auto p){return p.path==first.path && p.load;});
        const auto suffix=[&](Pointer p){return std::string(index)+displacement(p.offset+delta);};
        std::string text=conditional ? "("+std::string(ZydisMnemonicGetString(set.condition))+"@+0x"+
                                      hex_rva(set.selected)+" ? " : "one of {";
        for (const auto &p:items) {
            const auto &path=paths[p.path];
            if (!path.addressable() || (!path.root && !p.load) ||
                p.offset+delta<INT32_MIN || p.offset+delta>INT32_MAX) return {};
            if (&p!=&first) text+=conditional ? " : " : ", ";
            if (loads) text+="load@+0x"+hex_rva(p.load);
            else {
                text+=path.address();
                if (!common) text+=suffix(p);
                path.witness(text,p.load);
            }
        }
        text+=conditional ? ')' : '}';
        if (loads) {
            text+=" "+paths[first.path].address();
            paths[first.path].witness(text);
        }
        if (common) text+=suffix(first);
        return text;
    }
};

void merge(State &a,const State &b,JoinedBases *bases) {
    for (unsigned i=0;i<a.size();++i)
        if (a[i]!=b[i]) a[i]=bases ? bases->combine(a[i],b[i]) : Pointer{};
}

void arrive(Edge &e,const State &state,JoinedBases *bases=nullptr) {
    if (!e.arrivals++) e.state=state;
    else merge(e.state,state,bases);
}

using Iter=decltype(FunctionCode::ops)::iterator;
// Cost filter only. Provenance still comes from the ordinary dataflow,
// including every intervening clobber, call and branch join.
bool return_use(Iter next,Iter end) {
    for (unsigned n=0;n<12 && next!=end;++n,++next) {
        const auto &op=next->second;
        const auto &ins=op.ins;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_RET ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
        bool killed=false;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.base==ZYDIS_REGISTER_RAX &&
                v.mem.index==ZYDIS_REGISTER_NONE) return true;
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
            if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && i==1 && v.reg.value==ZYDIS_REGISTER_RAX) return true;
            if ((v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && slot(v.reg.value)==0) killed=true;
        }
        if (killed) break;
    }
    return false;
}

bool falls(const Image &image,const FunctionOp &op) {
    return !op.no_return && op.ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR &&
           !terminal_instruction(op.ins,image.pe.subsystem);
}

// Count, schedule and merge exactly the same local transfers. A provisional
// table still blocks an unproven join, but cannot supply an argument origin.
template<class Visit>
bool indirect_edges(const FunctionCode &code,U32 ip,Visit visit,bool count_only=false) {
    const auto local=[&](U32 dest) { if (code.ops.contains(dest)) visit(dest); };
    if (const auto it=code.switches.find(ip);it!=code.switches.end()) {
        if (!count_only && it->second.possible() && !code.switch_edges_closed) return false;
        it->second.each_transfer([&](U32 target,unsigned){local(target);});
        for (auto target:it->second.other_local) local(target);
        return true;
    }
    if (const auto it=code.jumps.find(ip);it!=code.jumps.end() &&
        (count_only || code.partial.empty() || code.switch_edges_closed)) {
        for (auto target:it->second) local(target);
        return true;
    }
    return false;
}

// Optimizers move cold arms past the return instruction and jump backwards
// to a shared continuation. Such a join is not necessarily a loop header.
// Schedule it after all predecessors. True cycles retain the loop analysis.
std::vector<Iter> forward_order(const Image &image,FunctionCode &code,U32 start,
                                const std::map<U32,Edge> &branches) {
    if (!code.back_edge || (!code.partial.empty() && !code.switch_edges_closed) || branches.contains(start)) return {};
    const auto entry=code.ops.begin()->first==start ? code.ops.begin() : code.ops.find(start);
    if (entry==code.ops.end()) return {};
    const auto from_previous=[&](Iter it) {
        if (it==code.ops.begin()) return false;
        const auto &[prev,op]=*std::prev(it);
        return std::uint64_t(prev)+op.ins.length==it->first && falls(image,op);
    };
    // A chained piece may sort first. The implicit input enters the
    // primary piece. A physical fall-through back to it is a real cycle.
    if (from_previous(entry)) return {};
    std::map<U32,unsigned> blocked;
    for (const auto &[ip,edge]:branches) {
        auto it=code.ops.find(ip);
        if (it==code.ops.end()) return {};
        blocked.emplace(ip,edge.expected+from_previous(it));
    }
    std::vector<Iter> order,ready{entry};
    order.reserve(code.ops.size());
    while (!ready.empty()) {
        auto it=ready.back();
        ready.pop_back();
        for (;;) {
            if (order.size()>=code.ops.size()) return {};
            const auto &[ip,op]=*it;
            order.push_back(it);
            bool valid=true;
            const auto release=[&](U32 dest) {
                auto b=blocked.find(dest);
                if (b==blocked.end() || !b->second) { valid=false; return; }
                if (!--b->second) ready.push_back(code.ops.find(dest));
            };
            if (op.destination && op.direct) {
                if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return {};
                release(*op.direct);
            } else if (!op.direct && op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                indirect_edges(code,ip,release);
            }
            if (!valid) return {};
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

bool unknown_effect(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_SYSCALL: case ZYDIS_CATEGORY_SYSRET: case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSTEM: case ZYDIS_CATEGORY_UINTR: case ZYDIS_CATEGORY_VTX:
    case ZYDIS_CATEGORY_SGX: return true;
    default: return false;
    }
}

// Follow one register's bit positions through a contiguous extraction.
// Each lane still names a bit of the measured load, or a known zero.
// An unrelated instruction is harmless for a field-use observation,
// but rules out replacing the entire routine by a getter expression.
struct ExtractedBits {
    U32 ip;
    unsigned first,width,bits;
    bool sign,returned;
};
std::optional<ExtractedBits> bit_projection(const Image &image,FunctionCode &code,const Field &field,unsigned &work) {
    auto it=code.ops.find(field.first_read);
    if (it==code.ops.end() || field.read!=1 || field.write || field.pointer || field.overlap ||
        !field.bits || field.bits>64 || !work) return {};
    const auto &load=it->second;
    const auto m=load.ins.mnemonic;
    if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
         m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD) ||
        load.ins.operand_count_visible!=2 || load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        load.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || load.ops[1].size!=field.bits ||
        load.ops[1].mem.index!=ZYDIS_REGISTER_NONE || load.ins.address_width!=64) return {};
    const auto dst=slot(load.ops[0].reg.value);
    const unsigned bits=load.ops[0].size;
    if (dst>=16 || dst==4 || (bits!=32 && bits!=64) || field.bits>bits) return {};
    std::array<int,64> source{};
    source.fill(-1);
    for (unsigned i=0;i<field.bits;++i) source[i]=static_cast<int>(i);
    if (m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD)
        std::fill(source.begin()+field.bits,source.begin()+bits,source[field.bits-1]);
    bool standalone=dst==0 && !load.non_branch_entry && !load.remote_label && !load.incoming &&
        (it==code.ops.begin() || (std::prev(it)==code.ops.begin() &&
         code.ops.begin()->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 &&
         code.ops.begin()->first+code.ops.begin()->second.ins.length==it->first));
    std::optional<ExtractedBits> result;
    auto next=it->first+load.ins.length;
    for (++it;it!=code.ops.end() && work;++it) {
        --work;
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.remote_label || op.non_branch_entry || unknown_effect(ins)) break;
        next=ip+ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (result && standalone && std::next(it)==code.ops.end() &&
                !ins.operand_count_visible && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                result->returned=true;
            break;
        }
        if (!falls(image,op) || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) break;
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP) continue;
        const auto &out=op.ops[0];
        if (!ins.operand_count_visible || out.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(out.reg.value)!=dst) {
            standalone=false;
            ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,operands);
            if (!all.data() || std::ranges::any_of(all,[&](const auto &v) {
                return (v.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(v.reg.value)==dst) ||
                    (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (slot(v.mem.base)==dst || slot(v.mem.index)==dst));
            })) break;
            continue;
        }
        const auto kind=ins.mnemonic;
        const unsigned n=out.size;
        if (ins.operand_count_visible!=2 || op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || fixed_width::byte_shift(out.reg.value) ||
            n>bits || (n!=8 && n!=16 && n!=32 && n!=64)) break;
        if (kind==ZYDIS_MNEMONIC_AND) {
            const auto mask=integer_literal(op);
            if (!mask) break;
            for (unsigned i=0;i<n;++i)
                if (!((*mask>>i)&1)) source[i]=-1;
        } else if (kind==ZYDIS_MNEMONIC_SHL || kind==ZYDIS_MNEMONIC_SHR || kind==ZYDIS_MNEMONIC_SAR) {
            const auto count=static_cast<unsigned>(op.ops[1].imm.value.u)&(n==64 ? 63u : 31u);
            if (!count || count>=n) break;
            const auto prior=source;
            for (unsigned i=0;i<n;++i) {
                if (kind==ZYDIS_MNEMONIC_SHL) source[i]=i<count ? -1 : prior[i-count];
                else source[i]=i+count<n ? prior[i+count] : kind==ZYDIS_MNEMONIC_SAR ? prior[n-1] : -1;
            }
        } else break;
        if (n==32) std::fill(source.begin()+32,source.end(),-1);
        result.reset();
        if (source[0]<0) continue;
        unsigned length=1;
        while (length<bits && source[length]==source[length-1]+1) ++length;
        if (length>=field.bits) continue;
        const auto ext=source[length];
        if (ext!=-1 && ext!=source[length-1]) continue;
        if (std::all_of(source.begin()+length,source.begin()+bits,[&](int bit){return bit==ext;}))
            result=ExtractedBits{ip,static_cast<unsigned>(source[0]),length,bits,ext!=-1,false};
    }
    return result;
}

// Start from actual comparison or mask operands. Keep the full
// compared value. A register mask may also use a named low part.
class IntegerFieldUses {
    enum class Extend { None, Zero, Sign, Masked };
    struct Source {
        enum Kind { Unknown, Memory, Literal } kind=Unknown;
        U32 ip=0;
        std::uint64_t value=0;
        Extend extension=Extend::None;
    };
    struct Check {
        U32 load,site,definition;
        std::uint64_t value;
        unsigned bits;
        Extend extension;
        bool left;
        ZydisMnemonic operation=ZYDIS_MNEMONIC_CMP;
        Reg reg=ZYDIS_REGISTER_NONE;
    };
    std::multimap<U32,Check> loads;
    std::map<unsigned,std::vector<Check>> fields,masks;
    unsigned comparisons=4096,operations=4096;

    static unsigned low(const ZydisDecodedOperand &v) {
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (v.reg.value>=ZYDIS_REGISTER_AH && v.reg.value<=ZYDIS_REGISTER_BH)) return 16;
        return slot(v.reg.value);
    }
    Source origin(const Image &image,const FunctionCode &code,U32 site,unsigned bits,
                  const ZydisDecodedOperand &arg,bool use_mask=false,std::uint64_t live=UINT64_MAX) {
        if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY && arg.mem.index==ZYDIS_REGISTER_NONE)
            return {Source::Memory,site};
        auto reg=low(arg);
        if (reg>=16 || reg==slot(ZYDIS_REGISTER_RSP)) return {};
        unsigned width=bits;
        auto extension=Extend::None;
        // A narrow definition must account for every remaining bit.
        // Keep only one kind of extension across the whole copy chain.
        const auto extend=[&](unsigned from,Extend how) {
            if (from>=width) return true;
            if (extension!=Extend::None && extension!=how) return false;
            extension=how;
            width=from;
            return true;
        };
        auto it=code.ops.find(site);
        auto &budget=use_mask ? operations : comparisons;
        for (unsigned n=0;n<12 && budget && it!=code.ops.begin();++n) {
            --budget;
            if (it->second.incoming || it->second.non_branch_entry || it->second.remote_label) return {};
            const auto next=it->first;
            const auto &[ip,op]=*--it;
            const auto &ins=op.ins;
            // Consecutive enum checks often branch to an early return.
            // The fall-through retains this definition up to the first
            // join. Implicit writes, including LOOP's counter, still kill it.
            if (ip+ins.length!=next || !falls(image,op) || unknown_effect(ins) ||
                ins.meta.category==ZYDIS_CATEGORY_CALL ||
                (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE && ins.meta.category!=ZYDIS_CATEGORY_COND_BR) ||
                op.non_branch_entry || op.remote_label) return {};
            ZydisDecodedOperand tmp[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,tmp);
            if (!all.data()) return {};
            for (unsigned i=0;i<all.size();++i) {
                const auto &v=all[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                    slot(v.reg.value)!=reg) continue;
                if (i || low(v)!=reg || ins.operand_count_visible!=2) return {};
                const auto m=ins.mnemonic;
                const auto &src=op.ops[1];
                // A short MOV does not zero the rest of EAX. A later
                // AND or TEST may nevertheless ignore every old bit.
                if (use_mask && v.size<width && v.size<32 && !(live>>v.size) && extension==Extend::None &&
                    m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    src.size==v.size && src.mem.index==ZYDIS_REGISTER_NONE)
                    return {Source::Memory,ip,0,Extend::Masked};
                if (v.size<width && (v.size!=32 || !extend(32,Extend::Zero))) return {};
                auto literal=direct_gpr_literal(ins,op.ops);
                if (!literal && m==ZYDIS_MNEMONIC_MOV && v.size<32 && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                    literal=src.imm.value.u;
                if (literal) {
                    const auto mask=UINT64_MAX>>(64-width);
                    auto value=*literal&mask;
                    if (extension==Extend::Sign && (value>>(width-1))) value|=~mask;
                    return {Source::Literal,ip,value&(UINT64_MAX>>(64-bits))};
                }
                if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
                    m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD) return {};
                if (src.size<width && (m==ZYDIS_MNEMONIC_MOV ||
                    !extend(src.size,m==ZYDIS_MNEMONIC_MOVZX ? Extend::Zero : Extend::Sign))) return {};
                if (src.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (src.mem.index!=ZYDIS_REGISTER_NONE || (src.size!=width &&
                        !(use_mask && src.size>width && extension==Extend::None))) return {};
                    return {Source::Memory,ip,0,extension};
                }
                reg=low(src);
                if (reg>=16 || reg==slot(ZYDIS_REGISTER_RSP)) return {};
                break;
            }
        }
        return {};
    }
    void add(unsigned id,Check check) {
        auto &out=(check.operation==ZYDIS_MNEMONIC_CMP ? fields : masks)[id];
        if (out.size()<=4 && std::ranges::none_of(out,[&](const Check &seen) {
            return seen.operation==check.operation && seen.value==check.value && seen.bits==check.bits &&
                   seen.extension==check.extension && seen.left==check.left;
        })) out.push_back(check);
    }
public:
    void observe(const Image &image,const FunctionCode &code,U32 site,const FunctionOp &op) {
        const auto &a=op.ops[0],&b=op.ops[1];
        if (op.ins.operand_count_visible!=2 ||
            (a.type!=ZYDIS_OPERAND_TYPE_REGISTER && b.type!=ZYDIS_OPERAND_TYPE_REGISTER)) return;
        const auto bits=a.size;
        if (bits!=8 && bits!=16 && bits!=32 && bits!=64) return;
        const auto m=op.ins.mnemonic;
        if (m!=ZYDIS_MNEMONIC_CMP) {
            if (!operations || a.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                (m!=ZYDIS_MNEMONIC_TEST && m!=ZYDIS_MNEMONIC_AND &&
                 m!=ZYDIS_MNEMONIC_OR && m!=ZYDIS_MNEMONIC_XOR)) return;
            const auto value=integer_literal(op);
            if (!value) return;
            const auto live=m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_AND ? *value : UINT64_MAX;
            const auto from=origin(image,code,site,bits,a,true,live);
            if (from.kind==Source::Memory)
                loads.emplace(from.ip,Check{from.ip,site,site,*value,bits,from.extension,false,m,a.reg.value});
            return;
        }
        if (!comparisons) return;
        const auto first=origin(image,code,site,bits,a);
        if (first.kind==Source::Unknown) return;
        Source second;
        if (b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if (first.kind!=Source::Memory) return;
            const auto value=integer_literal(op);
            if (!value) return;
            second={Source::Literal,site,*value};
        } else second=origin(image,code,site,bits,b);
        if (second.kind==Source::Unknown || first.kind==second.kind) return;
        const bool left=first.kind==Source::Literal;
        const auto &load=left ? second : first;
        const auto &constant=left ? first : second;
        loads.emplace(load.ip,Check{load.ip,site,constant.ip,constant.value,bits,load.extension,left});
    }
    void record(unsigned id,U32 ip,const FunctionOp &op,unsigned operand) {
        if (!operand && op.ins.mnemonic==ZYDIS_MNEMONIC_CMP && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            if (const auto value=integer_literal(op)) add(id,{ip,ip,ip,*value,op.ops[0].size,Extend::None,false});
        } else if (!loads.empty()) {
            const auto [first,last]=loads.equal_range(ip);
            for (auto it=first;it!=last;++it) add(id,it->second);
        }
    }
    void append(std::string &text,unsigned id,const Field &field) const {
        if ((fields.empty() && masks.empty()) || field.pointer || field.overlap || field.storage || !field.label.empty())
            return;
        if (const auto hit=masks.find(id);hit!=masks.end()) {
            unsigned shown=0;
            for (const auto &use:hit->second) {
                if (shown++==4) { text+=" ..."; break; }
                text.append("; ").append(ZydisMnemonicGetString(use.operation)).append(" ")
                    .append(ZydisRegisterGetString(use.reg)).append(",0x").append(hex_rva(use.value))
                    .append("@+").append(hex_rva(use.site));
                if (use.extension==Extend::Masked) text+=" (upper bits masked)";
                else if (use.extension!=Extend::None) text+=use.extension==Extend::Zero ? " (zext)" : " (sext)";
                else if (use.bits<field.bits) text+=" (low)";
                if (use.load!=field.first_read) text+=" load@+"+hex_rva(use.load);
            }
        }
        const auto hit=fields.find(id);
        if (hit==fields.end()) return;
        text+="; cmp";
        unsigned shown=0;
        for (const auto &[load,site,definition,value,bits,extension,left,op,reg]:hit->second) {
            if (shown++==4) { text+=" ..."; break; }
            text+=" 0x"+hex_rva(value);
            if (site!=field.first_read) text+="@+"+hex_rva(site);
            if (left) text+=" (left)";
            if (extension!=Extend::None) {
                text+=extension==Extend::Zero ? " (zext" : " (sext";
                text+=std::to_string(bits)+")";
            }
            if (load!=site && load!=field.first_read) text+=" load@+"+hex_rva(load);
            if (definition!=site) text+=" value@+"+hex_rva(definition);
        }
    }
};

// MOVSS, MOVSD, MOVD and MOVQ can all be plain bit copies. Look for an
// actual numeric consumer of precisely the loaded low lanes. Stop at a
// join, call or unverified vector write. A preserved upper lane is not
// evidence of scalar use (e.g. the first source of VSQRTSS).
bool scalar_read(const Image &image,U32 ip,const FunctionOp &load,Iter at,Iter end,
                 bool follow,unsigned bits,ReadUses &uses) {
    const auto supported=[](const ZydisDecodedInstruction &ins) {
        return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX;
    };
    if (!supported(load.ins)) return false;
    if (xmm_numeric_source_bits(load.ins)==bits) {
        uses.numeric(ip,ip,load.ins.mnemonic);
        return true;
    }
    if (!follow || at==end || !xmm_load_copy(load.ins,load.ops)) return false;
    const unsigned lanes=bits==32 ? 1u : 3u;
    unsigned live=1u<<xmm_id(load.ops[0].reg.value);
    U32 next=ip+load.ins.length;
    ++at;
    for (unsigned n=0;n<16 && live && at!=end;++n,++at) {
        const auto &[pc,op]=*at;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (pc!=next || op.incoming || op.non_branch_entry || op.remote_label || unknown_effect(ins) ||
            !falls(image,op) || ins.meta.category==ZYDIS_CATEGORY_CALL ||
            restores_vector_state(m) || m==ZYDIS_MNEMONIC_VZEROALL) break;
        next=pc+ins.length;
        if (supported(ins)) {
            const bool scalar=xmm_numeric_source_bits(ins)==bits;
            // Some compilers lower a scalar cast to a packed conversion.
            // Ask which exact source lanes supply its lowest result.
            const bool packed=xmm_packed_float_bits(ins)==bits ||
                (bits==32 && (m==ZYDIS_MNEMONIC_CVTPS2PD || m==ZYDIS_MNEMONIC_VCVTPS2PD)) ||
                (bits==64 && (m==ZYDIS_MNEMONIC_CVTPD2PS || m==ZYDIS_MNEMONIC_VCVTPD2PS));
            const auto low=packed ? xmm_write(ins,op.ops,1) : XmmWrite{};
            if (scalar || (low.known && !low.masked)) {
                for (unsigned i=0;i<ins.operand_count_visible;++i) {
                    const auto &v=op.ops[i];
                    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
                    const auto id=xmm_id(v.reg.value);
                    if (id>=0 && (live&(1u<<id)) &&
                        (packed ? low.inputs[i] : xmm_use_lanes(ins,op.ops,id))==lanes) {
                        uses.numeric(ip,pc,m,packed);
                        return true;
                    }
                }
            }
        }
        ZydisDecodedOperand tmp[ZYDIS_MAX_OPERAND_COUNT];
        const auto all=data_operands(image,pc,op,tmp);
        if (!all.data()) break;
        const auto before=live;
        for (const auto &v:all) if (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
            const auto id=xmm_id(v.reg.value);
            if (id>=0) live&=~(1u<<id);
        }
        if (!supported(ins) || ins.operand_count_visible<2) continue;
        const auto &dst=op.ops[0],&src=op.ops[ins.operand_count_visible-1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.type!=ZYDIS_OPERAND_TYPE_REGISTER) continue;
        const auto from=xmm_id(src.reg.value),to=xmm_id(dst.reg.value);
        if (from<0 || to<0 || !(before&(1u<<from))) continue;
        if (xmm_full_copy(ins) || m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD ||
            m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ ||
            (bits==32 && (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS)))
            live|=1u<<to;
    }
    return false;
}

// In the absence of unwind metadata, check the instructions actually
// reachable from the export. A case graph must already have been closed.
bool closed_leaf(const Image &image,const FunctionCode &code,bool allow_tail=false) {
    bool returns=false;
    unsigned tails=0;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto cat=ins.meta.category;
        if (op.non_branch_entry || op.remote_label || unknown_effect(ins) || cat==ZYDIS_CATEGORY_CALL) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_width==64) {
            returns=true;
            continue;
        }
        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            if (op.direct) {
                if (!code.ops.contains(*op.direct)) {
                    // A conditional return may jump to a separate leaf.
                    // Its verified graph starts at the target. For an
                    // earlier target inferred_length stops at our export.
                    const auto &[last,tail]=*code.ops.rbegin();
                    if (!allow_tail || ++tails>4 || !ins.raw.imm[0].is_relative ||
                        (*op.direct>=code.ops.begin()->first && *op.direct<std::uint64_t(last)+tail.ins.length) ||
                        !win64_leaf_exit(image,*op.direct)) return false;
                }
            } else if (!code.switch_edges_closed || !code.switches.contains(ip)) return false;
        } else if (!falls(image,op)) return false;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        const auto all=data_operands(image,ip,op,args);
        if (!all.data()) return false;
        for (const auto &v:all)
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                slot(v.reg.value)==slot(ZYDIS_REGISTER_RSP)) return false;
    }
    return returns;
}

// A generic pointer read is common even in loops that never walk
// an object. Only replay straight comparisons if the loop can advance
// a cursor, either in the register itself or through its stack slot.
bool advances_pointer(const FunctionCode &code) {
    bool advances=false;
    for (auto it=code.ops.begin();it!=code.ops.end();++it) {
        const auto &op=it->second;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
        if (advances || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=64 ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ops[1].mem.index!=ZYDIS_REGISTER_NONE) continue;
        const auto base=op.ops[1].mem.base;
        if (base==ZYDIS_REGISTER_RSP || base==ZYDIS_REGISTER_RBP || slot(base)>=16) continue;
        if (op.ops[0].reg.value==base) advances=true;
        else if (const auto next=std::next(it);next!=code.ops.end() && it->first+op.ins.length==next->first) {
            const auto &store=next->second;
            advances=store.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                store.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY && store.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                store.ops[1].reg.value==op.ops[0].reg.value &&
                (store.ops[0].mem.base==ZYDIS_REGISTER_RSP || store.ops[0].mem.base==ZYDIS_REGISTER_RBP);
        }
    }
    return advances;
}

} // namespace

bool exported_loop(const Image &image,std::uint32_t entry,const FunctionCode &code) {
    if (!code.partial.empty() || !code.jumps.empty() || code.ops.empty() || code.ops.begin()->first!=entry ||
        (!code.switches.empty() && !code.switch_edges_closed)) return false;
    const auto window=image.export_window(entry);
    if (!window || entry!=window->first) return false;
    const auto &[ip,op]=*code.ops.rbegin();
    return std::uint64_t(ip)+op.ins.length<=window->second && closed_leaf(image,code);
}

namespace {
// One side of an entry test can pass an input to a helper while the
// other reads the object locally. Keep explicit argument copies in the
// two straight-line arms separate from registers just left live at CALL.
struct InputArms {
    struct Arm { U32 site=Missing; unsigned copied=0; };
    Arm taken,fallthrough;

    void find(const Image &image,const FunctionCode &code,U32 entry) {
        auto scan=[&](U32 at,unsigned incoming) -> Arm {
            unsigned copies=0;
            auto it=code.ops.find(at);
            // Incoming counts exclude ordinary fall-through. The branch
            // target can be a common suffix after an optional operation.
            if (incoming && it!=code.ops.begin()) {
                const auto &[ip,prev]=*std::prev(it);
                if (std::uint64_t(ip)+prev.ins.length==at && falls(image,prev)) return {};
            }
            for (unsigned n=0;n<24 && it!=code.ops.end();++n,++it) {
                const auto &[ip,op]=*it;
                const auto &ins=op.ins;
                if (ip!=at || op.incoming!=incoming || op.non_branch_entry || op.no_return) break;
                if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    if (copies && op.direct && !op.destination && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR)
                        return {ip,copies};
                    break;
                }
                if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                    unknown_effect(ins)) break;
                if (copies) {
                    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
                    const auto all=data_operands(image,ip,op,args);
                    if (!all.data()) return {};
                    for (const auto &v:all)
                        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                            copies&=~(1u<<slot(v.reg.value));
                }
                if (ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                    op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    slot(op.ops[0].reg.value)<16 && op.ops[0].reg.value!=op.ops[1].reg.value)
                    copies|=1u<<slot(op.ops[0].reg.value);
                incoming=0;
                at+=ins.length;
            }
            return {};
        };
        auto it=code.ops.find(entry);
        for (unsigned n=0;n<48 && it!=code.ops.end();++n,++it) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (ip!=entry || (n && (op.incoming || op.non_branch_entry)) || op.no_return ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR ||
                unknown_effect(ins)) return;
            entry+=ins.length;
            if (ins.meta.category!=ZYDIS_CATEGORY_COND_BR) continue;
            if (op.direct && op.destination && *op.direct!=entry) {
                taken=scan(*op.direct,1);
                fallthrough=scan(entry,0);
            }
            return;
        }
    }
    unsigned copies(U32 ip) const {
        return ip==taken.site ? taken.copied : ip==fallthrough.site ? fallthrough.copied : 0;
    }
};

// A later opaque instruction may disqualify the whole-function loop proof.
// Recover only a static access within the first closed retry, never a
// register state at the latch or at any following instruction.
struct RetryWrite {
    U32 head,ip;
    unsigned path,bits;
    std::int64_t delta;
};
std::optional<RetryWrite> retry_write(const Image &image,const FunctionCode &code,U32 head,const State &entry) {
    if (!code.back_edge || !code.transfers.empty() || code.ops.size()>128) return {};
    const auto first=code.ops.find(head),end=code.ops.end();
    const auto latch=std::find_if(first,end,[head](const auto &row) {return row.second.direct==head;});
    if (latch==end || latch==first || latch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ ||
        latch->second.incoming || !latch->second.destination) return {};
    const auto &[ip,op]=*std::prev(latch);
    const auto &ins=op.ins;
    if (ip+ins.length!=latch->first || ins.mnemonic!=ZYDIS_MNEMONIC_CMPXCHG ||
        !(ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) || ins.address_width!=64 || ins.operand_count_visible!=2) return {};
    const auto &v=op.ops[0];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        v.mem.index!=ZYDIS_REGISTER_NONE || v.actions!=ZYDIS_OPERAND_ACTION_READ_CONDWRITE ||
        v.mem.segment!=ZYDIS_REGISTER_DS || slot(v.mem.base)>=16 ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[1].size!=v.size) return {};
    for (unsigned i=0;i<ins.raw.prefix_count;++i) {
        const auto p=ins.raw.prefixes[i].value;
        if (p!=0xf0 && p!=0x66 && (p<0x40 || p>0x4f)) return {};
    }
    const auto base=slot(v.mem.base);
    const auto ptr=entry[base];
    if (!ptr.path || ptr.load) return {};
    // No alternate entry into the prefix/body, including paths returning
    // from an opaque suffix. Internal forward paths may join only because
    // even a partial or implicit write to this base anywhere rejects it.
    for (auto it=code.ops.begin();it!=end;++it) {
        const auto &[at,q]=*it;
        const auto kind=q.ins.meta.category;
        const bool branch=kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR;
        if (kind==ZYDIS_CATEGORY_CALL && (at<=ip || !q.direct || q.destination)) return {};
        if (branch && it!=latch && (!q.direct || !q.destination ||
            (*q.direct<=latch->first && (at<head || *q.direct<=at)))) return {};
        if (at>ip) continue;
        if (q.non_branch_entry || unknown_effect(q.ins) ||
            (falls(image,q) ? at+q.ins.length!=std::next(it)->first : kind!=ZYDIS_CATEGORY_UNCOND_BR))
            return {};
        if (at<head) {
            const auto m=q.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
            if (m==ZYDIS_MNEMONIC_PUSH && q.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                q.ops[0].size==64 && slot(q.ops[0].reg.value)<16) continue;
            if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_LEA) ||
                q.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(q.ops[0].reg.value)>=16) return {};
            continue;
        }
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,at,q,args);
        if (!operands.data()) return {};
        for (const auto &arg:operands) if (arg.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) {
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(arg.reg.value)==base) return {};
            if (arg.type==ZYDIS_OPERAND_TYPE_MEMORY && at!=ip) return {};
        }
    }
    return RetryWrite{head,ip,ptr.path,v.size,ptr.offset+v.mem.disp.value};
}

// A depth-first operand cache can end in the middle of one arm, before
// another predecessor close to the entry. Reuse its decoded operands,
// and borrow a single instruction slot for the rest of a closed listing.
// A borrowed instruction never supplies operand names to other queries.
struct FieldListing {
    const Image &image;
    const FlowListing &source;
    Iter missing;
    std::span<const std::uint8_t> bytes;
    std::vector<Iter> cached;
    std::vector<unsigned> order;
    std::optional<FunctionOp> scratch;
    bool complete=false,may_loop=false;

    FieldListing(const Image &image,const FlowListing &source,Iter end)
        : image(image),source(source),missing(end) {}

    bool index(FunctionCode &code,U32 entry) {
        const auto &ops=source.ops;
        if (source.resume || source.overlapping || !source.partial.empty() || !source.call_entries.empty() ||
            ops.size()<=code.ops.size() || ops.size()>field_listing_limit || ops.front().ip!=entry ||
            ops.back().ip>=*code.bound || !std::ranges::binary_search(ops,*code.resume_rva,{},&FlowInstruction::ip))
            return false;
        bytes=image.at(entry,true);
        const auto length=*code.bound-entry;
        if (bytes.size()<length || !image.contiguous_code(entry,length)) return false;
        bytes=bytes.first(length);
        cached.reserve(ops.size());
        order.reserve(ops.size());
        auto it=code.ops.begin();
        for (const auto &item:ops) {
            if (it!=missing && it->first<item.ip) return false;
            if (item.flow==Flow::Call && item.target>=entry && item.target<*code.bound) return false;
            if ((item.flow==Flow::Jump || item.flow==Flow::Conditional) && item.target==Missing) return false;
            may_loop|=item.flow==Flow::IndirectJump || (item.target>=entry && item.target<=item.ip);
            const auto saved=it!=missing && it->first==item.ip ? it++ : missing;
            if (saved!=missing && !matches_listing(image,item,saved->second)) return false;
            cached.push_back(saved);
        }
        return it==missing;
    }

    struct Site { U32 ip; FunctionOp *op; };
    Site at(unsigned n) {
        const auto &item=source.ops[n];
        const auto ip=item.ip;
        const auto saved=cached[n];
        if (saved!=missing) return {ip,&saved->second};
        auto &op=scratch.emplace();
        const auto window=bytes.subspan(ip-source.ops.front().ip);
        return {ip,decode_listed(image,item,window,op,intel_decoder()) ? &op : nullptr};
    }

    template<class Visit>
    bool indirect(U32 ip,Visit visit) const {
        if (const auto it=source.switches.find(ip);it!=source.switches.end()) {
            if (it->second.possible()) return false;
            it->second.each_transfer([&](U32 target,unsigned){visit(target);});
            for (auto target:it->second.other_local) visit(target);
            return true;
        }
        if (const auto it=source.jumps.find(ip);it!=source.jumps.end()) {
            for (auto target:it->second) visit(target);
            return true;
        }
        return false;
    }
};

// When an earlier cold piece can jump back into a loop, address order
// gives neither the incoming arguments nor the definitions at its joins.
// Solve reaching definitions on basic blocks before assigning field names.
// 1..16 are input registers, larger IDs are individual instruction results.
// A full register copy retains its source ID. A join retains only identical
// IDs on all edges. In particular a second load at the same displacement
// does not imply the same pointer.
class LoopInputs {
    using Ids=std::array<unsigned,16>;
    struct Block {
        Iter begin;
        unsigned count=0;
        Ids effect{},input{};
        std::vector<unsigned> out,in;
        bool reached=false,queued=false,branch_target=false,finished=false,cut=false;
        unsigned offset=0;
    };
    std::vector<Block> blocks;
    std::vector<unsigned> schedule;
    std::vector<std::pair<U32,U32>> repeats;
    std::vector<Pointer> values;
    std::size_t block=0,after=0;
    FieldListing *listing=nullptr;
    bool cyclic=false;

    FieldListing::Site last(const Block &b) {
        if (listing) return listing->at(b.offset+b.count-1);
        const auto it=std::next(b.begin,b.count-1);
        return {it->first,&it->second};
    }

    // An edge to a dominator necessarily returns to a block already
    // visited in this invocation. Omit just those edges for initial
    // evidence. Irreducible cycles retain all of their competing inputs
    // and cannot hide an independent natural loop elsewhere.
    bool before_repeats(bool record) {
        const auto count=static_cast<unsigned>(blocks.size());
        std::vector<unsigned> rank(count),dom(count,count);
        for (unsigned i=0;i<count;++i) rank[schedule[i]]=i;
        dom[0]=0;
        unsigned fuel=524288;
        bool changed;
        do {
            changed=false;
            for (unsigned i=1;i<count;++i) {
                unsigned parent=count;
                for (auto src:blocks[schedule[i]].in) {
                    if (!fuel--) return false;
                    auto pred=rank[src];
                    if (dom[pred]==count) continue;
                    if (parent==count) parent=pred;
                    while (parent!=pred) {
                        if (!fuel--) return false;
                        if (parent>pred) parent=dom[parent];
                        else pred=dom[pred];
                    }
                }
                if (parent>=i) return false;
                if (dom[i]!=parent) {
                    dom[i]=parent;
                    changed=true;
                }
            }
        } while (changed);
        bool removed=false;
        for (unsigned i=0;i<count;++i) {
            auto &b=blocks[schedule[i]];
            auto &edges=b.out;
            U32 tail=Missing;
            auto keep=edges.begin();
            for (auto to:edges) {
                const auto dst=rank[to];
                auto p=i;
                while (p>dst) {
                    if (!fuel--) return false;
                    p=dom[p];
                }
                if (p!=dst) { *keep++=to; continue; }
                removed=true;
                // The Win64 spill solver walks individual instructions.
                // Include fall-through edges: a loop test may follow its
                // body in memory but execute before the first load.
                if (record) {
                    if (tail==Missing) tail=last(b).ip;
                    repeats.emplace_back(tail,blocks[to].begin->first);
                }
            }
            edges.erase(keep,edges.end());
        }
        if (record) std::ranges::sort(repeats);
        return removed;
    }

    // Compute strongly connected components in reverse postorder on
    // the transposed graph. A call that can carry a pointer into the next
    // iteration needs the same preservation check as stable_inputs().
    bool check_loop_calls(const Image &image,bool dispatch) {
        std::vector<bool> marked(blocks.size());
        std::vector<unsigned> group;
        std::map<U32,unsigned> preserved;
        unsigned mask=0,probes=384;
        for (unsigned r=0;r<16;++r) {
            const auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+r);
            if (reg!=ZYDIS_REGISTER_RSP && nonvolatile_gpr(reg,image.sysv_abi())) mask|=1u<<r;
        }
        for (auto first:schedule) {
            if (marked[first]) continue;
            marked[first]=true;
            group.assign(1,first);
            for (std::size_t i=0;i<group.size();++i) {
                for (auto pred:blocks[group[i]].in) if (!marked[pred]) {
                    marked[pred]=true;
                    group.push_back(pred);
                }
            }
            // Each call ends its block, so a one-block loop has no call.
            if (group.size()==1) continue;
            for (auto id:group) {
                auto &b=blocks[id];
                if (listing && listing->source.ops[b.offset+b.count-1].flow!=Flow::Call) continue;
                const auto [ip,at]=last(b);
                if (!at) return false;
                const auto &op=*at;
                if (op.ins.meta.category!=ZYDIS_CATEGORY_CALL) continue;
                unsigned keep=0;
                if (!op.destination && op.ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                    op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && op.ins.operand_width==64) {
                    // Only a verified import slot or its exact thunk
                    // supplies a Win64 boundary without a function body.
                    const bool win=dispatch && windows_user_subsystem(image.pe.subsystem);
                    if (op.direct) {
                        auto [it,fresh]=preserved.try_emplace(*op.direct);
                        if (fresh) it->second=win && ordinary_import_thunk(image,*op.direct) ?
                            mask : preserved_call_registers(image,ip,op,mask,probes);
                        keep=it->second;
                    } else if (win && ordinary_import_transfer(image,ip,op.ins,op.ops[0])) keep=mask;
                }
                for (unsigned r=0;r<16;++r)
                    if ((mask&~keep)&(1u<<r)) b.effect[r]=0;
            }
        }
        return true;
    }

public:
    bool active() const { return !values.empty(); }
    bool repeats_edge(U32 src,U32 dst) const {
        return std::ranges::binary_search(repeats,std::pair{src,dst});
    }
    std::size_t next_block() const { return after; }

    void prepare(const Image &image,FunctionCode &code,U32 entry,std::span<const U32> labels,
                 const State &inputs,std::vector<Iter> &order,bool initial=false,FieldListing *full=nullptr) {
        // A Win64 dispatch can expose a loop back to its own selector.
        // For first-pass evidence, stop at every provisional transfer.
        const bool win=initial && !full && !image.sysv_abi();
        const bool dispatch=win && !code.switches.empty();
        bool slots=win && !code.inferred && code.partial.empty();
        if (!full && (!code.back_edge || code.ops.size()>12288 || code.overlap || code.fragment ||
            (!dispatch && !code.partial.empty() && !code.switch_edges_closed) || !order.empty())) return;
        listing=full;
        const auto count=listing ? listing->cached.size() : code.ops.size();
        if (!listing) order.reserve(count);
        if (initial && active()) {
            // Reuse the split function's ordered blocks and effects. Their
            // pointer values and joins belong only to the previous pass.
            auto fresh=static_cast<unsigned>(values.size());
            values.clear();
            block=after=0;
            for (auto &b:blocks) {
                b.input={};
                b.reached=false;
                b.queued=true;
            }
            solve(inputs,order,fresh,true);
            return;
        }
        std::vector<U32> index;
        const auto estimate=std::min(count,labels.size()*2+8);
        index.reserve(estimate);
        blocks.reserve(estimate);
        Ids identity;
        for (unsigned r=0;r<identity.size();++r) identity[r]=r+1;
        unsigned fresh=17;
        bool head=true;
        auto cursor=code.ops.begin();
        for (unsigned n=0;n<count;++n) {
            const auto it=listing ? listing->cached[n] : cursor++;
            const auto [ip,at]=listing ? listing->at(n) : FieldListing::Site{it->first,&it->second};
            if (!at) return;
            const auto &op=*at;
            const auto &ins=op.ins;
            const auto kind=ins.meta.category;
            const bool target=!labels.empty() && ip==labels.front();
            if (target) labels=labels.subspan(1);
            if (head || ip==entry || target) {
                index.push_back(ip);
                blocks.push_back({it,0,identity});
                blocks.back().branch_target=target;
                blocks.back().offset=n;
            }
            auto &b=blocks.back();
            ++b.count;
            head=!falls(image,op) || kind==ZYDIS_CATEGORY_COND_BR;
            if (unknown_effect(ins)) {
                if (dispatch && ins.mnemonic==ZYDIS_MNEMONIC_INT3 && ins.length==1 && !falls(image,op)) continue;
                return;
            }
            if (kind==ZYDIS_CATEGORY_CALL) {
                if (op.destination && op.direct!=entry) return;
                slots=false;
                head=true;
                // Each volatile result belongs to this call. The ordinary
                // argument pass decides if the result has a known origin.
                for (unsigned r=0;r<16;++r)
                    if (!nonvolatile_gpr(static_cast<Reg>(ZYDIS_REGISTER_RAX+r),image.sysv_abi()))
                        b.effect[r]=fresh++;
                continue;
            }
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,args);
            if (!all.data()) return;
            const bool copy=ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && slot(op.ops[0].reg.value)<16 &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && slot(op.ops[1].reg.value)<16;
            const auto from=copy ? b.effect[slot(op.ops[1].reg.value)] : 0;
            for (const auto &v:all) {
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto r=slot(v.reg.value);
                if (r<16) b.effect[r]=fresh++;
            }
            if (copy) b.effect[slot(op.ops[0].reg.value)]=from;
        }
        if (!labels.empty()) return;
        const auto first=std::lower_bound(index.begin(),index.end(),entry);
        if (first==index.end() || *first!=entry) return;
        for (auto &b:blocks) {
            bool valid=true;
            const auto add=[&](U32 dest) {
                const auto found=std::lower_bound(index.begin(),index.end(),dest);
                if (found==index.end() || *found!=dest) valid=false;
                else {
                    const auto to=static_cast<unsigned>(found-index.begin());
                    b.out.push_back(to);
                    blocks[to].in.push_back(static_cast<unsigned>(&b-blocks.data()));
                }
            };
            if (listing) {
                const auto &item=listing->source.ops[b.offset+b.count-1];
                if (item.target>=entry && item.target<*code.bound) add(item.target);
                else if (item.flow==Flow::IndirectJump && !listing->indirect(item.ip,add)) return;
                if (!item.stops()) add(item.ip+item.length);
            } else {
                const auto &[ip,op]=*std::next(b.begin,b.count-1);
                const auto kind=op.ins.meta.category;
                if (op.direct && op.destination && kind!=ZYDIS_CATEGORY_CALL) add(*op.direct);
                else if (!op.direct && kind==ZYDIS_CATEGORY_UNCOND_BR && !indirect_edges(code,ip,add)) {
                    // Candidate successors may veto a dominator. They may
                    // never supply an argument or make an access reachable.
                    if (!dispatch || !indirect_edges(code,ip,add,true)) return;
                    b.cut=true;
                }
                if (falls(image,op)) add(ip+op.ins.length);
            }
            if (!valid) return;
        }

        // Reverse postorder puts a dominating definition before its uses,
        // independent of which segment has the lower virtual address.
        const auto root=static_cast<unsigned>(first-index.begin());
        std::vector<std::pair<unsigned,std::size_t>> stack{{root,0}};
        blocks[root].queued=true;
        while (!stack.empty()) {
            auto &[id,pos]=stack.back();
            auto &b=blocks[id];
            if (pos==b.out.size()) {
                b.finished=true;
                schedule.push_back(id);
                stack.pop_back();
                continue;
            }
            const auto dest=b.out[pos++];
            if (!blocks[dest].queued) {
                blocks[dest].queued=true;
                stack.emplace_back(dest,0);
            } else if (!blocks[dest].finished) cyclic=true;
        }
        if (schedule.size()!=blocks.size()) return;
        std::reverse(schedule.begin(),schedule.end());
        if (!check_loop_calls(image,dispatch)) return;
        solve(inputs,order,fresh,initial,slots);
    }

private:
    void solve(const State &inputs,std::vector<Iter> &order,unsigned fresh,bool initial,bool slots=false) {
        if (initial && !before_repeats(slots)) return;
        auto &root=blocks[schedule.front()];
        root.reached=true;
        for (unsigned i=0;i<16;++i) if (inputs[i].path) root.input[i]=i+1;
        auto work=schedule;
        unsigned fuel=262144;
        for (std::size_t pos=0;pos<work.size();++pos) {
            const auto id=work[pos];
            auto &b=blocks[id];
            b.queued=false;
            if (initial && (!b.reached || b.cut)) continue;
            if (!b.reached || b.out.size()>fuel) return;
            fuel-=static_cast<unsigned>(b.out.size());
            auto out=b.effect;
            for (auto &v:out) if (v && v<=16) v=b.input[v-1];
            for (auto dest:b.out) {
                auto &next=blocks[dest];
                bool changed=!next.reached;
                if (next.reached) {
                    for (unsigned i=0;i<16;++i) if (next.input[i] && next.input[i]!=out[i]) {
                        next.input[i]=0;
                        changed=true;
                    }
                } else {
                    next.reached=true;
                    next.input=out;
                }
                if (changed && !next.queued) {
                    next.queued=true;
                    work.push_back(dest);
                }
            }
        }
        if (initial) std::erase_if(schedule,[&](unsigned id){return !blocks[id].reached;});
        values.resize(fresh);
        std::copy(inputs.begin(),inputs.end(),values.begin()+1);
        for (auto id:schedule) {
            const auto &b=blocks[id];
            if (listing) {
                for (unsigned i=0;i<b.count;++i) listing->order.push_back(b.offset+i);
            } else {
                auto it=b.begin;
                for (unsigned i=0;i<b.count;++i) order.push_back(it++);
            }
        }
    }

public:
    bool enter(std::size_t n,State &state,JoinedBases *bases) {
        if (n!=after) return false;
        if (block) {
            const auto &effect=blocks[schedule[block-1]].effect;
            // The definition table carries only exact values. This also
            // prevents a conditional base from outliving a later call.
            for (unsigned i=0;i<16;++i)
                if (effect[i]>16) values[effect[i]]=state[i].joined ? Pointer{} : state[i];
        }
        const auto &b=blocks[schedule[block++]];
        after+=b.count;
        for (unsigned i=0;i<16;++i) state[i]=values[b.input[i]];
        // Only an acyclic listing has every predecessor available in
        // this pass. Never use a first-iteration value as a loop invariant.
        if (bases && !cyclic && b.in.size()>1) for (unsigned i=0;i<16;++i) {
            if (b.input[i]) continue;
            Pointer value{};
            for (auto src:b.in) {
                const auto &pred=blocks[src];
                auto id=pred.effect[i];
                if (id && id<=16) id=pred.input[id-1];
                const auto p=values[id];
                if (!p.path) {value={}; break;}
                if (!value.tracked()) value=p;
                else if (value!=p) {
                    value=bases->combine(value,p);
                    if (!value.joined) break;
                }
            }
            if (value.joined) state[i]=value;
        }
        return b.branch_target;
    }
};

// At the first unresolved back edge all transfers from the earlier
// prefix are known. Keep a pointer at each later join only if every
// path starts with the same origin and leaves the register untouched.
State stable_inputs(const Image &image,const FunctionCode &code,U32 root,U32 head,const State *entry,
                    std::map<U32,Edge> &forward,std::span<const Path> paths) {
    if (!code.back_edge || code.ops.size()>8192 || (!code.partial.empty() && !code.switch_edges_closed)) return {};
    const auto first=code.ops.find(head);
    for (auto it=code.ops.begin();it!=first;++it)
        if (it->second.ins.meta.category==ZYDIS_CATEGORY_CALL && it->second.destination &&
            it->second.direct!=root) return {};
    State seed{};
    unsigned active=0,stack_inputs=0;
    auto propose=[&](const State &s) {
        for (unsigned n=0;n<s.size();++n) if (s[n].path && n!=slot(ZYDIS_REGISTER_RSP)) {
            const auto &path=paths[s[n].path];
            // A register can carry an unrelated stack value on an earlier
            // exit. Keep the original register-derived candidate first.
            if (seed[n].path && (path.entry_slot || !(stack_inputs&(1u<<n)))) continue;
            if ((!path.root && path.parent==Missing) || !path.addressable()) continue;
            seed[n]=s[n];
            active|=1u<<n;
            if (path.entry_slot) stack_inputs|=1u<<n;
            else stack_inputs&=~(1u<<n);
        }
    };
    if (entry) propose(*entry);
    for (const auto &[ip,e]:forward) if (e.arrivals) propose(e.state);
    if (!active) return {};
    // Pointer equality includes the load site and the byte offset. Two
    // independent loads through the same field need not contain one value.
    auto changed=[&](const State &s) {
        unsigned bits=1u<<16; // reachable, including paths with no writes
        for (unsigned n=0;n<s.size();++n) if (seed[n].path && seed[n]!=s[n]) bits|=1u<<n;
        return bits;
    };
    for (auto &[ip,e]:forward) if (e.arrivals) e.changed=changed(e.state);

    // Keep one mask per basic block. Decode hidden writes only if needed.
    struct Block {
        Edge *start=nullptr,*jump=nullptr;
        unsigned kill=0;
        bool falls=false;
        std::size_t begin=0,count=0;
    };
    std::vector<Block> blocks;
    std::vector<Edge *> arms;
    blocks.reserve(std::min(code.ops.size(),forward.size()*2+1));
    std::map<U32,unsigned> calls;
    auto target=forward.begin();
    unsigned probes=64,stack_probes=16;
    for (auto it=first;it!=code.ops.end();++it) {
        const auto &[ip,op]=*it;
        const auto kind=op.ins.meta.category;
        if (unknown_effect(op.ins)) return {};
        if (target!=forward.end() && target->first==ip) {
            blocks.push_back({&target->second});
            ++target;
        } else if (blocks.empty() || !blocks.back().falls || blocks.back().jump) blocks.emplace_back();
        auto &block=blocks.back();
        block.falls=falls(image,op);
        if (block.falls && (std::next(it)==code.ops.end() ||
            std::uint64_t(ip)+op.ins.length!=std::next(it)->first)) return {};
        if (kind==ZYDIS_CATEGORY_CALL) {
            // A recursive call has its own invocation. Kill the inputs on
            // return, without losing unrelated paths before the call.
            if (op.destination && op.direct!=root) return {};
            if (!op.direct || op.ins.operand_width!=64 || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL) block.kill=active;
            else {
                auto [callee,fresh]=calls.try_emplace(*op.direct);
                if (fresh) {
                    callee->second=preserved_call_registers(image,ip,op,active&~stack_inputs,probes);
                    if (stack_inputs) callee->second|=preserved_call_registers(image,ip,op,stack_inputs,stack_probes);
                }
                block.kill|=active&~callee->second;
            }
            continue;
        }
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
            if (!op.direct) {
                block.begin=arms.size();
                bool valid=true;
                const auto append=[&](U32 dest) {
                    auto dst=forward.find(dest);
                    if (dst==forward.end()) valid=false;
                    else arms.push_back(&dst->second);
                };
                if (!indirect_edges(code,ip,append) || !valid) return {};
                block.count=arms.size()-block.begin;
            } else if (op.destination) {
                auto dst=forward.find(*op.direct);
                if (dst==forward.end()) return {};
                block.jump=&dst->second;
            }
        }
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,ip,op,args);
        if (!operands.data()) return {};
        for (const auto &v:operands) {
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                block.kill|=active&(1u<<slot(v.reg.value));
        }
    }
    if (target!=forward.end()) return {};
    // Merge changes along taken and fall-through edges to a fixed point.
    // On a budget overrun the original single-loop analysis still runs.
    const unsigned initial=entry ? changed(*entry) : 0;
    for (unsigned pass=0;pass<16;++pass) {
        bool again=false;
        unsigned bits=initial;
        for (const auto &block:blocks) {
            if (block.start) {
                block.start->changed|=bits;
                bits=block.start->changed;
            }
            if (!bits) continue;
            bits|=block.kill;
            if (block.jump && (bits&~block.jump->changed)) {
                block.jump->changed|=bits;
                again=true;
            }
            for (auto *arm:std::span(arms).subspan(block.begin,block.count)) if (bits&~arm->changed) {
                arm->changed|=bits;
                again=true;
            }
            if (!block.falls) bits=0;
        }
        if (!again) return seed;
    }
    return {};
}

// Normalize stores of incoming Win64 arguments to the entry RSP.
// Four homes are available, but start uninitialized. Keep up to four
// additional, disjoint private copies in an actual fixed allocation.
// An address outside both areas (including a pushed register) is not
// evidence of a spill, even if a later load has the same displacement.
class WinInputSlots {
    using I64=std::int64_t;
    using Id=std::uint8_t;
    static constexpr I64 absent=INT64_MIN;
    static constexpr unsigned capacity=8;
    // 0 = unknown, 1..64 = an exact input, 65 = one of several inputs.
    // The latter is disjoint from a private frame but cannot name a load.
    // Higher IDs describe addresses of slots, never their contents.
    static constexpr Id mixed=65,address=66,entry_base=address+capacity;
    struct Values {
        std::array<Id,capacity> cells{};
        std::array<Id,16> regs{};
        // Each bit denotes the original eight bytes in ABI slots 5..64.
        // A replacement from a different input needs its own cell.
        std::uint64_t incoming=0;
        enum Phase : Id { Dead, Live, Preparing } phase=Dead;
        bool passed=false;
        unsigned replaced=0;

        bool meet(const Values &other) {
            if (phase==Dead) return false;
            const auto old=*this;
            if (phase!=other.phase) { *this={}; return true; }
            incoming&=other.incoming;
            passed|=other.passed;
            replaced|=other.replaced;
            const auto join=[](Id a,Id b)->Id {return a==b ? a : (a && b ? mixed : 0);};
            for (unsigned i=0;i<cells.size();++i) cells[i]=join(cells[i],other.cells[i]);
            for (unsigned i=0;i<regs.size();++i) {
                const auto a=regs[i],b=other.regs[i];
                // An address present on just one arm cannot be forgotten:
                // a later write through it could still hit the frame.
                if (a!=b && (a>=address || b>=address)) { *this={}; return true; }
                regs[i]=join(a,b);
            }
            return old.incoming!=incoming || old.regs!=regs || old.cells!=cells ||
                   old.passed!=passed || old.replaced!=replaced;
        }
    };
    std::array<Pointer,4> inputs{};
    std::vector<Pointer> origins;
    Values initial;
    std::array<I64,capacity> offsets{8,16,24,32};
    unsigned count=4;
    struct Leaf { U32 target; bool safe; };
    std::array<Leaf,16> leaves;
    unsigned leaf_count=0,preservation_budget=16;
    std::vector<std::pair<U32,WinSlotWrites>> writers;
    struct Site {
        const FunctionOp *op;
        Values in;
        U32 ip;
        bool seen=false;
    };
    std::vector<Site> sites;
    I64 sp=0,bp=absent;
    unsigned allocation=0;
    bool tried=false,used=false,with_unwind=false,can_retry=false,possible=false;
    unsigned aliased=0,candidates=0,copies=0;
    bool copied=false,copy_load=false;
    const bool assume_homes,entry_slots,allow_copy;
    I64 largest_sp=0,largest_bp=0;
    std::uint64_t observed=0,clobbered=0;

    bool copy_operand(const ZydisDecodedOperand &v) const {
        return copies && v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.index==ZYDIS_REGISTER_NONE &&
               (copies&(1u<<slot(v.mem.base)));
    }
    bool entry_load(const FunctionOp &op) const {
        return (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV || pointer_select(op)) &&
               op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].size==64 &&
               (frame_slot(op.ops[1],op.ins.address_width) || copy_operand(op.ops[1]));
    }
    static std::uint64_t slot_bit(I64 at) {
        return at>=40 && at<=512 && at%8==0 ? std::uint64_t(1)<<(at/8-5) : 0;
    }

    I64 base_of(Reg r,const Values &in) const {
        if (r==ZYDIS_REGISTER_RSP) return sp;
        if (r==ZYDIS_REGISTER_RBP) return bp;
        const auto i=slot(r);
        if (i<16 && in.regs[i]==entry_base) return 0;
        return i<16 && in.regs[i]>=address ? offsets[in.regs[i]-address] : absent;
    }
    I64 coordinate(const ZydisDecodedOperand &v,unsigned width,const Values &in,bool lea=false) const {
        if (width!=64 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.index!=ZYDIS_REGISTER_NONE ||
            v.mem.type!=(lea ? ZYDIS_MEMOP_TYPE_AGEN : ZYDIS_MEMOP_TYPE_MEM) ||
            (v.mem.segment!=ZYDIS_REGISTER_SS && v.mem.segment!=ZYDIS_REGISTER_DS)) return absent;
        const auto base=base_of(v.mem.base,in);
        return base==absent ? absent : base+v.mem.disp.value;
    }
    unsigned index(I64 at) const {
        if (at>0 && at<=32 && at%8==0) return static_cast<unsigned>(at/8-1);
        if (at<0 || observed || !origins.empty()) for (unsigned n=4;n<count;++n) if (offsets[n]==at) return n;
        return capacity;
    }
    bool argument_cell(I64 at) const {
        if (entry_slots) return (observed&slot_bit(at))!=0;
        return at>=40 && at%8==0 && static_cast<std::size_t>(at/8)<=origins.size() && origins[at/8-1].path;
    }
    Id read(const Values &in,I64 at) const {
        if (in.incoming && (in.incoming&slot_bit(at)))
            return static_cast<Id>(at/8);
        const auto n=index(at);
        return n<capacity ? in.cells[n] : 0;
    }
    unsigned reserve(I64 at) {
        auto n=index(at);
        if (n==capacity && count<capacity && at%8==0 && ((at>=sp && at+8<=sp+allocation) || argument_cell(at))) {
            n=count++;
            offsets[n]=at;
        }
        return n;
    }
    void write(Values &out,I64 at,unsigned bits,Id value=0) {
        for (unsigned i=0;i<count;++i)
            if (!bits || bits%8 || bits>512 || (at<offsets[i]+8 && at+bits/8>offsets[i])) out.cells[i]=0;
        if (out.incoming) {
            if (!bits || bits%8 || bits>512) out.incoming=0;
            else {
                const auto low=std::max<I64>(at,40),end=std::min<I64>(at+bits/8,520);
                if (low<end) {
                    const auto first=(low-40)/8,last=(end-1-40)/8;
                    out.incoming&=~(((std::uint64_t(1)<<(last-first+1))-1)<<first);
                }
            }
        }
        if (value && bits==64) {
            // A volatile local may reuse its own incoming slot. Only a
            // full store of that same known value restores its bit.
            if (value>4 && value<mixed && at==8*value) {
                out.incoming|=std::uint64_t(1)<<(value-5);
                return;
            }
            const auto n=reserve(at);
            if (n<capacity) {
                out.cells[n]=value;
                out.replaced|=1u<<n;
            }
        }
    }
    bool setup(const FunctionOp &op,bool &saved_bp) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto *v=op.ops;
        if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) return true;
        if (m==ZYDIS_MNEMONIC_PUSH && !allocation && ins.operand_width==64 &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && nonvolatile_gpr(v[0].reg.value,false) &&
            v[0].reg.value!=ZYDIS_REGISTER_RSP) {
            sp-=8;
            saved_bp|=v[0].reg.value==ZYDIS_REGISTER_RBP;
            return true;
        }
        if (ins.operand_count_visible!=2) return false;
        if (!allocation && m==ZYDIS_MNEMONIC_SUB && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            v[0].reg.value==ZYDIS_REGISTER_RSP && v[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            v[1].imm.value.s>0 && v[1].imm.value.s<0x100000 && v[1].imm.value.s%8==0) {
            allocation=static_cast<unsigned>(v[1].imm.value.s);
            sp-=allocation;
            return true;
        }
        if (saved_bp && bp==absent && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP) {
            if (m==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RSP) {
                bp=sp;
                return true;
            }
            if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 && v[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                v[1].mem.base==ZYDIS_REGISTER_RSP && v[1].mem.index==ZYDIS_REGISTER_NONE &&
                v[1].mem.disp.value>=0 && v[1].mem.disp.value<=allocation && v[1].mem.disp.value%16==0) {
                bp=sp+v[1].mem.disp.value;
                return true;
            }
        }
        if (m!=ZYDIS_MNEMONIC_MOV || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        // Optimized Win64 prologues often copy the entry RSP before
        // any pushes. The scratch register is an address, never the
        // input value stored at that address. Do not let it escape.
        if (copies && !sp && v[1].reg.value==ZYDIS_REGISTER_RSP &&
            v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && (copies&(1u<<slot(v[0].reg.value)))) {
            initial.regs[slot(v[0].reg.value)]=entry_base;
            copied=true;
            return true;
        }
        const auto src=slot(v[1].reg.value);
        if (src>=initial.regs.size() || src==slot(ZYDIS_REGISTER_RSP) ||
            initial.regs[src]==entry_base || (bp!=absent && src==slot(ZYDIS_REGISTER_RBP))) return false;
        // Argument setup can be interleaved with the saves. A narrow
        // move consumes the original destination, including high bytes.
        if (v[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto dst=slot(v[0].reg.value);
            if (dst>=initial.regs.size() || dst==slot(ZYDIS_REGISTER_RSP) || dst==slot(ZYDIS_REGISTER_RBP))
                return false;
            initial.regs[dst]=v[0].size==64 ? initial.regs[src] : 0;
            return true;
        }
        // Use the common graph for outgoing writes. A later call may
        // need the normalized RSP displacement of this instruction.
        if (copied && allocation && copy_operand(v[0]) && initial.regs[slot(v[0].mem.base)]==entry_base)
            return false;
        const auto at=coordinate(v[0],ins.address_width,initial);
        if (at==absent) return false;
        write(initial,at,v[0].size,initial.regs[src]);
        return true;
    }
    bool safe_leaf(const Image &image,const Site &site) {
        const auto target=site.op->direct;
        if (!target) return false;
        for (unsigned i=0;i<leaf_count;++i)
            if (leaves[i].target==*target) return leaves[i].safe;
        if (leaf_count==leaves.size()) return false;
        const bool safe=win64_private_inputs_safe(image,site.ip,site.op->ins);
        leaves[leaf_count++]={*target,safe};
        return safe;
    }
    const WinSlotWrites *writer(const Image &image,const FunctionOp &op) {
        if (!op.direct || !op.ins.raw.imm[0].is_relative) return nullptr;
        for (const auto &[target,summary]:writers) if (target==*op.direct) return &summary;
        if (writers.size()>=8) return nullptr;
        return &writers.emplace_back(*op.direct,WinSlotWrites::inspect(image,*op.direct)).second;
    }
    Values call(const Image &image,const Site &site) {
        const auto &op=*site.op;
        const auto &ins=op.ins;
        const auto &in=site.in;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
            allocation<32 || (-sp)%16!=8 || (op.direct && image.go_code(*op.direct))) return {};
        if (copied && std::ranges::find(in.regs,entry_base)!=in.regs.end()) return {};
        auto out=in;
        // The outgoing shadow area belongs to the callee, even if this
        // implementation happens not to write all four homes.
        write(out,sp,256);
        out.regs={};
        if (in.phase==Values::Preparing) {
            const auto *effect=writer(image,op);
            if (!effect || !effect->count) return {};
            const auto arg=[&](Id id)->Id {return id ? in.regs[slot(arguments[id-1])] : 0;};
            for (unsigned i=0;i<effect->count;++i) {
                const auto &store=effect->stores[i];
                const auto base=arg(store.base),value=arg(store.source);
                // Never publish an address into memory. Every output must
                // be disjoint from the helper frame, return addresses, the
                // outgoing homes and this function's pushed registers.
                if (base<address || value>=address) return {};
                const auto at=offsets[base-address]+store.offset;
                if (!((at>=sp+32 && at+store.bytes<=sp+allocation) ||
                      (at>=8 && at+store.bytes<=40) ||
                      (at>=40 && at%8+store.bytes<=8 && argument_cell(at-at%8)))) return {};
                write(out,at,8u*store.bytes,value);
            }
            // A verified helper never changes the nonvolatiles. Some small
            // functions reload through a preserved copy of the slot address.
            for (unsigned i=0;i<16;++i)
                if (win64_nonvolatile_gpr(static_cast<Reg>(ZYDIS_REGISTER_RAX+i))) out.regs[i]=in.regs[i];
            out.phase=Values::Live;
            out.passed=true;
        } else {
            // A helper can retain a stack address in its volatile registers
            // or its own shadow area. Do not carry that proof across another
            // opaque call. Later saves can also overlap real stack arguments.
            if (in.passed) return {};
            bool checked=out.incoming!=0,safe=checked && safe_leaf(image,site);
            if (!safe) out.incoming=0;
            bool live=out.incoming!=0;
            for (unsigned i=0;i<count;++i) if (out.cells[i]) {
                if (i>=4 || (out.replaced&(1u<<i))) {
                    if (!checked) {safe=safe_leaf(image,site); checked=true;}
                    if (!safe) out.cells[i]=0;
                }
                live|=out.cells[i]!=0;
            }
            if (!live) return {};
            // A later store through a preserved input can alias entry
            // slots. Keep its identity only if this particular leaf also
            // leaves the full register intact. A saved address of a stack
            // slot is deliberately excluded.
            if (observed && out.incoming) for (unsigned n=0;n<16 && preservation_budget;++n) {
                const auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+n);
                if (!in.regs[n] || in.regs[n]>=mixed || !win64_nonvolatile_gpr(reg)) continue;
                --preservation_budget;
                if (direct_call_preserves(image,site.ip,ins,reg)) out.regs[n]=in.regs[n];
            }
        }
        return out;
    }
    Values after(const Image &image,FunctionCode &code,const Site &site) {
        const auto &op=*site.op;
        const auto &ins=op.ins;
        const auto &in=site.in;
        if (in.phase==Values::Dead || op.non_branch_entry || unknown_effect(ins)) return {};
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) return call(image,site);
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP) return in;
        // Stack-address formation opens a short argument setup sequence.
        // No load from that sequence is evidence until the call matches.
        if (in.phase==Values::Preparing && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST &&
            ins.meta.category!=ZYDIS_CATEGORY_COND_BR && ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR) return {};
        const auto stack=[&](Reg r) {
            const auto n=slot(r);
            return n<16 && (n==slot(ZYDIS_REGISTER_RSP) || (n==slot(ZYDIS_REGISTER_RBP) && bp!=absent) ||
                            in.regs[n]>=address);
        };
        const bool mov=m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 && op.ops[0].size==64;
        const bool lea=m==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 && op.ops[0].size==64;
        const auto &dst=op.ops[0],&src=op.ops[1];
        auto out=in;
        Id value=0;
        if (pointer_select(op)) {
            const auto yes=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? in.regs[slot(src.reg.value)] :
                           read(in,coordinate(src,ins.address_width,in));
            const auto no=in.regs[slot(dst.reg.value)];
            if (yes && no && yes<address && no<address) value=yes==no ? yes : mixed;
        } else if (mov || lea) {
            const auto base=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? base_of(src.reg.value,in) :
                            coordinate(src,ins.address_width,in,lea);
            if (base!=absent && (lea || src.type==ZYDIS_OPERAND_TYPE_REGISTER)) {
                if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(dst.reg.value)>=16 ||
                    dst.reg.value==ZYDIS_REGISTER_RBP) return {};
                const auto n=reserve(base);
                if (n==capacity || base<sp+32) return {};
                value=static_cast<Id>(address+n);
                if (lea || src.reg.value==ZYDIS_REGISTER_RSP || src.reg.value==ZYDIS_REGISTER_RBP)
                    out.phase=Values::Preparing;
            } else if (mov) {
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(src.reg.value)<16)
                    value=in.regs[slot(src.reg.value)];
                else value=read(in,base);
            }
        }
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        const auto operands=data_operands(image,site.ip,op,args);
        if (!operands.data()) return {};
        for (unsigned i=0;i<operands.size();++i) {
            const auto &v=operands[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto r=slot(v.reg.value);
                if (r>=16) continue;
                const bool replaced=in.regs[r]==entry_base && v.size>=32 &&
                                    v.actions==ZYDIS_OPERAND_ACTION_WRITE;
                if (stack(v.reg.value) && !replaced && !(i==1 && mov && value>=address)) return {};
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) out.regs[r]=0;
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            auto at=coordinate(v,ins.address_width,in,lea);
            if (at==absent && (stack(v.mem.base) || stack(v.mem.index))) {
                // A constant-indexed private temporary need not invalidate
                // every saved input. Check the whole access, not merely
                // the encoded displacement before applying the index.
                if (!with_unwind || !allocation || lea || i>=ins.operand_count_visible ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.mem.segment!=ZYDIS_REGISTER_SS ||
                    (v.mem.base!=ZYDIS_REGISTER_RSP && v.mem.base!=ZYDIS_REGISTER_RBP) ||
                    v.mem.index==ZYDIS_REGISTER_NONE || stack(v.mem.index) || !v.size || v.size%8) return {};
                if (!op.index_checked) resolve_index(image,code,code.ops.find(site.ip));
                const auto base=base_of(v.mem.base,in);
                if (!op.fixed_index || base==absent) return {};
                at=base+op.index_displacement;
                if (at<sp || at+v.size/8>sp+allocation) return {};
            }
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (bit_string_index(ins,op.ops)) return {};
            if (at!=absent) write(out,at,v.size,i==0 && mov ? value : 0);
            else {
                // Incoming objects may alias the caller's homes. Unknown
                // destinations and indexed writes without a proven offset
                // invalidate both the ordinary and conditional analyses.
                const auto r=slot(v.mem.base);
                if (r>=16 || !in.regs[r] || in.regs[r]>=address || ins.address_width!=64 ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return {};
                if (v.mem.index!=ZYDIS_REGISTER_NONE) {
                    if (!op.index_checked) resolve_index(image,code,code.ops.find(site.ip));
                    if (!op.fixed_index || op.index_displacement<0) return {};
                } else if (v.mem.disp.value<0 || v.mem.disp.value>INT32_MAX) return {};
                clobbered|=out.incoming;
                if (!entry_slots || !assume_homes) out.incoming=0;
                if (!assume_homes) for (unsigned j=0;j<count;++j) if (offsets[j]>0 && out.cells[j]) {
                    aliased|=1u<<j;
                    out.cells[j]=0;
                }
            }
        }
        if (value && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(dst.reg.value)<16)
            out.regs[slot(dst.reg.value)]=value;
        return out;
    }
    // A Win64 leaf without an unwind row can still have a real exported
    // entry. Require a declared or observed input and a closed set of
    // direct edges, ordinary returns and an unchanged stack coordinate.
    bool exported_leaf(const Image &image,U32 entry,const FunctionCode &code) const {
        if ((origins.empty() && !(entry_slots && largest_sp>=8)) || !leaf_candidate(image,entry,code)) return false;
        return closed_leaf(image,code,entry_slots);
    }
    bool analyze(const Image &image,U32 entry,FunctionCode &code,const LoopInputs *first) {
        if (code.ops.size()>8192 || !code.partial.empty() ||
            code.windowed || code.resume_rva || code.ops.begin()->first!=entry ||
            (image.has_entry() && image.pe.entry_rva==entry) ||
            !windows_user_subsystem(image.pe.subsystem)) return false;
        const auto &[last,tail]=*code.ops.rbegin();
        const auto bound=code.bound.value_or(last+tail.ins.length);
        if (bound<=last || ((!code.bound || code.inferred) && !exported_leaf(image,entry,code))) return false;
        // Seed bytes before the prologue. A partial store in the prologue
        // must kill an incoming slot just as it does later in the body.
        if (entry_slots && (largest_sp>=40 || largest_bp>=40 || copy_load))
            initial.incoming=(std::uint64_t(1)<<60)-1;
        auto it=code.ops.begin();
        bool saved_bp=false;
        auto next=entry;
        for (unsigned n=0;n<32 && it!=code.ops.end();++n,++it) {
            const auto &[ip,op]=*it;
            if (ip!=next || !setup(op,saved_bp)) break;
            if (op.incoming || op.non_branch_entry) return false;
            next=ip+op.ins.length;
        }
        if (it==code.ops.end() || it->first!=next) return false;
        if (entry_slots && !copy_load && largest_sp+sp<40 && (bp==absent || largest_bp+bp<40))
            initial.incoming=0;
        if (!initial.incoming && !initial.replaced && !candidates && std::none_of(it,code.ops.end(),[](const auto &item) {
            const auto &op=item.second;
            return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                   frame_slot(op.ops[0],op.ins.address_width) && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        })) return false;
        if (!code.inferred) {
            const auto owner=image.runtime_piece(entry);
            if (!owner || owner->entry!=entry || owner->begin!=entry || owner->end!=bound) return false;
            with_unwind=owner->win64_unwind;
            if (entry_slots && !with_unwind) initial.incoming=0;
        }
        // The stack-neutral export check above also proves a fixed
        // coordinate for a replay. Never infer unsaved home contents.
        can_retry=with_unwind || (entry_slots && code.inferred);
        if ((copied && !with_unwind) || (assume_homes && !can_retry)) return false;
        if (!with_unwind || assume_homes) first=nullptr;
        // A stack read can also be a saved register or an incoming scalar.
        // With no initial spill, skip building a graph if the first run
        // already loses all origins. Until the first save there is no
        // pointer reload to answer. Preserve incoming labels for the solver.
        const bool saved=initial.replaced || initial.incoming || copied;
        initial.replaced=0;
        initial.phase=Values::Live;
        if (!saved) while (!initial.replaced && initial.phase==Values::Live) {
            const auto &[ip,op]=*it;
            if (op.incoming || op.non_branch_entry || op.remote_label ||
                op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL || !falls(image,op)) return false;
            initial=after(image,code,Site{&op,initial,ip});
            if (initial.phase==Values::Dead || ++it==code.ops.end() || it->first!=ip+op.ins.length) return false;
        }
        sites.reserve(code.ops.size());
        for (;it!=code.ops.end();++it) {
            if (it->second.remote_label) return false;
            if (entry_slots && initial.incoming && entry_load(it->second))
                observed|=slot_bit(coordinate(it->second.ops[1],it->second.ins.address_width,initial));
            sites.push_back({&it->second,{},it->first});
        }
        if (entry_slots) initial.incoming&=observed;

        // Ordinary values must agree even on loop back edges. Only the
        // separate first-pass query can omit a proved return to a
        // dominator. Never seed slot contents from the register walk.
        std::vector<std::size_t> pending{0};
        sites.front().in=initial;
        sites.front().seen=true;
        bool closed=true;
        unsigned budget=131072;
        while (!pending.empty() && closed) {
            if (!budget--) return false;
            const auto n=pending.back();
            pending.pop_back();
            const auto &site=sites[n];
            const auto &op=*site.op;
            const auto kind=op.ins.meta.category;
            const auto out=after(image,code,site);
            const auto arrive=[&](std::size_t i) {
                auto &to=sites[i];
                if (first && first->repeats_edge(site.ip,to.ip)) return;
                if (to.seen) {
                    if (!to.in.meet(out)) return;
                } else {
                    to.in=out;
                    to.seen=true;
                }
                pending.push_back(i);
            };
            const auto jump=[&](U32 dest) {
                if (dest<entry || dest>=bound) return;
                const auto found=std::ranges::lower_bound(sites,dest,{},&Site::ip);
                if (found==sites.end() || found->ip!=dest) { closed=false; return; }
                arrive(static_cast<std::size_t>(found-sites.begin()));
            };
            if (kind==ZYDIS_CATEGORY_CALL && op.direct && *op.direct>entry && *op.direct<bound)
                return false;
            if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) {
                if (op.direct) jump(*op.direct);
                else if (!indirect_edges(code,site.ip,jump)) return false;
            }
            if (falls(image,op)) {
                if (n+1==sites.size() || site.ip+op.ins.length!=sites[n+1].ip) return false;
                arrive(n+1);
            }
        }
        return closed;
    }
public:
    static constexpr auto &arguments=WinSlotWrites::arguments;
    static bool leaf_candidate(const Image &image,U32 entry,const FunctionCode &code) {
        return code.inferred && !code.bound && code.ops.size()<=64 &&
               code.jumps.empty() && code.local_dispatch_closed() &&
               std::ranges::binary_search(image.executable_exports(),entry);
    }
    WinInputSlots(const State &entry,bool assume,bool physical,bool transferred) :
        assume_homes(assume),entry_slots(physical),allow_copy(physical || transferred) {
        for (unsigned i=0;i<4;++i) {
            const auto reg=slot(arguments[i]);
            inputs[i]=entry[reg];
            if (inputs[i].path) initial.regs[reg]=static_cast<Id>(i+1);
        }
    }
    void declare(unsigned position,Pointer value) {
        // position is zero-based and includes floating argument slots.
        if (origins.size()<=position) origins.resize(position+1);
        origins[position]=value;
        initial.incoming|=std::uint64_t(1)<<(position-4);
    }
    // Cheap trigger for loads via a potential frame-address copy. An
    // actual address must still be proved independently on every edge.
    void observe(const FunctionOp &op) {
        const auto m=op.ins.mnemonic;
        if (entry_slots && entry_load(op)) {
            const auto &mem=op.ops[1].mem;
            if (mem.base!=ZYDIS_REGISTER_RSP && mem.base!=ZYDIS_REGISTER_RBP)
                copy_load|=slot_bit(mem.disp.value)!=0;
            else {
                auto &last=mem.base==ZYDIS_REGISTER_RSP ? largest_sp : largest_bp;
                if (mem.disp.value%8==0 && mem.disp.value>last) last=mem.disp.value;
            }
        }
        if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA) || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=64 ||
            op.ops[0].reg.value==ZYDIS_REGISTER_RBP || op.ops[0].reg.value==ZYDIS_REGISTER_RSP) return;
        const auto &src=op.ops[1];
        const auto base=m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY ? src.mem.base :
                        src.type==ZYDIS_OPERAND_TYPE_REGISTER ? src.reg.value : ZYDIS_REGISTER_NONE;
        if (base==ZYDIS_REGISTER_RSP || base==ZYDIS_REGISTER_RBP || (candidates&(1u<<slot(base))))
            candidates|=1u<<slot(op.ops[0].reg.value);
        if (allow_copy && m==ZYDIS_MNEMONIC_MOV && base==ZYDIS_REGISTER_RSP) {
            const auto r=op.ops[0].reg.value;
            if (r==ZYDIS_REGISTER_RAX || r==ZYDIS_REGISTER_R10 || r==ZYDIS_REGISTER_R11) copies|=1u<<slot(r);
        }
    }
    bool candidate(const ZydisDecodedOperand &v) const {
        return candidates && v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.index==ZYDIS_REGISTER_NONE &&
               (candidates&(1u<<slot(v.mem.base)));
    }
    const Site *before(const Image &image,U32 entry,FunctionCode &code,U32 ip,const LoopInputs *first) {
        if (!tried) {
            tried=true;
            if (!analyze(image,entry,code,first)) sites.clear();
        }
        if (sites.empty()) return {};
        const auto it=std::ranges::lower_bound(sites,ip,{},&Site::ip);
        if (it==sites.end() || it->ip!=ip || it->op->non_branch_entry || !it->seen) return {};
        return &*it;
    }
    std::optional<I64> local_write(const Image &image,U32 entry,FunctionCode &code,U32 ip,
                                   const ZydisDecodedOperand &v) {
        if (!copy_operand(v) || !v.size || v.size%8) return {};
        const auto it=before(image,entry,code,ip,nullptr);
        if (!it || it->in.phase!=Values::Live || it->in.regs[slot(v.mem.base)]!=entry_base) return {};
        const auto at=coordinate(v,it->op->ins.address_width,it->in);
        if (at<sp || at+v.size/8>sp+allocation) return {};
        return at-sp;
    }
    Pointer reload(const Image &image,U32 entry,FunctionCode &code,U32 ip,const ZydisDecodedOperand &v,
                   const LoopInputs *first,std::vector<Path> &paths) {
        if (v.mem.disp.value%8) return {};
        const auto it=before(image,entry,code,ip,first);
        if (!it) return {};
        const auto at=coordinate(v,it->op->ins.address_width,it->in);
        const auto id=read(it->in,at);
        if (it->in.phase!=Values::Live || !id || id>=mixed) {
            // This is only a cost filter. The replay checks every path
            // again, including actual overwrites and address escapes. A
            // loop may have lost all its inputs on the ordinary pass.
            if (can_retry && ((aliased&(1u<<index(at))) || (entry_slots && (clobbered&slot_bit(at)))))
                possible=true;
            return {};
        }
        if (code.inferred && !entry_slots && id<=4) return {};
        // No declaration is needed to identify a physical entry-RSP
        // value. Make a root lazily. Only an actual dereference will
        // produce a row. This does not imply a source parameter number.
        if (entry_slots && id>4) {
            if (origins.size()<id) origins.resize(id);
            auto &path=origins[id-1].path;
            if (!path) {
                path=static_cast<unsigned>(paths.size());
                paths.push_back(Path::stack_input(id));
            }
        }
        // A conditional read by itself cannot justify expanding callees.
        if (it->op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && (!entry_slots || (id<=4 && !code.inferred))) used=true;
        return id<=4 ? inputs[id-1] : origins[id-1];
    }
    bool recovered() const { return used; }
    bool may_use_home() const { return possible; }
};

// A nested argument must follow actual, unambiguous pointer loads. For
// nontrivial callers require the entire chain to have been sampled in
// order after the last possible object write in the argument setup.
bool loaded_object(unsigned path,std::size_t roots,std::span<const Path> paths,std::span<const Field> fields,
                   const std::map<unsigned,unsigned> &children,U32 first=0,U32 before=Missing) {
    while (path>roots) {
        if (paths[path].root && paths[path].entry_slot) return true;
        const auto id=paths[path].parent;
        const auto child=children.find(id);
        if (child==children.end() || child->second!=path) return false;
        const auto &f=fields[id];
        if (f.read!=1 || f.write || f.storage || f.overlap ||
            (!f.label.empty() && paths[path].record.empty())) return false;
        if (before!=Missing) {
            if (f.first_read<first || f.first_read>=before) return false;
            before=f.first_read;
        }
        path=f.path;
    }
    return true;
}

bool win_transfer_caller(const Image &image,U32 entry,const FunctionCode &code) {
    if (!code.bound || (image.has_entry() && entry==image.pe.entry_rva) ||
        !windows_user_subsystem(image.pe.subsystem)) return false;
    const auto owner=image.runtime_piece(entry);
    return owner && owner->win64_unwind && owner->entry==entry && owner->begin==entry &&
           owner->entry_end==*code.bound;
}

class FieldAssignments {
    std::optional<bool> eligible;
    std::map<U32,const Field *> reads;
    bool indexed=false;
    unsigned budget=4096,data_budget=32;

    // WinFieldWrite already verified a same-width copy. Resolve only
    // RIP-relative words that survive mapping and loader adjustments.
    void fixed_value(const Image &image,U32 ip,const FunctionOp &op,unsigned bits,std::string &text) {
        if (!data_budget || (bits!=32 && bits!=64) || op.ins.address_width!=64 || op.ops[1].size!=bits) return;
        const auto address=xref::static_address(image,ip,op.ins,op.ops[1]);
        if (!address) return;
        --data_budget;
        const auto word=image.fixed_word(*address,bits);
        if (!word) return;
        text+="; store 0x"+hex_rva(*word)+" load@+"+hex_rva(ip)+" data@+"+hex_rva(*address);
        // MOVSS and MOVSD are bit copies. Offer an interpretation,
        // without assigning a floating-point type to the destination.
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_VMOVSS ||
            m==ZYDIS_MNEMONIC_MOVSD || m==ZYDIS_MNEMONIC_VMOVSD) {
            const auto value=Image::float_text(*word,bits);
            if (!value.empty()) text+=" (as f"+std::to_string(bits)+" "+value+")";
        }
    }
public:
    void append(const Image &image,U32 entry,const FunctionCode &code,const Field &field,
                std::string &text,std::span<const Path> paths,std::span<const Field> fields,bool via) {
        if (field.write!=1 || field.pointer || field.overlap || field.storage || !field.label.empty() ||
            (field.bits!=8 && field.bits!=16 && field.bits!=32 && field.bits!=64)) return;
        const auto &op=code.ops.at(field.first_write);
        const auto immediate=immediate_store(op);
        if (!immediate && !WinFieldWrite::supported(op)) return;
        if (!eligible) {
            eligible=win_transfer_caller(image,entry,code) ||
                (code.inferred && !code.bound && code.ops.size()<=64 && windows_user_subsystem(image.pe.subsystem) &&
                 (!image.has_entry() || entry!=image.pe.entry_rva) &&
                 std::ranges::binary_search(image.executable_exports(),entry) && closed_leaf(image,code));
        }
        if (!*eligible) return;
        if (immediate) text+="; store 0x"+hex_rva(*immediate);
        else if (field.stored_input) text+="; store "+paths[field.stored_input].address();
        else {
            const auto source=WinFieldWrite::source(image,code,field.first_write,field.bits,budget,
                [&](const FunctionOp &op){return falls(image,op) && !unknown_effect(op.ins);});
            // Entry registers here belong to the helper. Only the main
            // walk can supply an already translated caller input.
            if (via && source.kind!=WinFieldWrite::Literal && source.kind!=WinFieldWrite::Memory) return;
            switch (source.kind) {
            case WinFieldWrite::Gpr: text+="; store arg"+std::to_string(source.value); break;
            case WinFieldWrite::Vector: text+="; store entry.xmm"+std::to_string(source.value); break;
            case WinFieldWrite::Stack:
                text+="; store *[entry_rsp+0x"+hex_rva(source.value)+"] load@+"+hex_rva(source.site);
                break;
            case WinFieldWrite::Literal:
                text+="; store 0x"+hex_rva(source.value)+" value@+"+hex_rva(source.site);
                break;
            case WinFieldWrite::Memory: {
                const auto &load=code.ops.at(source.site);
                if (load.ins.operand_count_visible==2 && load.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    load.ops[1].mem.base==ZYDIS_REGISTER_RIP) {
                    fixed_value(image,source.site,load,field.bits,text);
                    break;
                }
                if (!indexed) {
                    for (const auto &f:fields)
                        if (f.read==1 && !f.storage && !f.overlap && f.label.empty())
                            reads.emplace(f.first_read,&f);
                    indexed=true;
                }
                const auto from=reads.find(source.site);
                if (from!=reads.end() && from->second!=&field && from->second->bits==field.bits)
                    text+="; copy@+"+hex_rva(source.site);
                break;
            }
            default: break;
            }
        }
    }
};
bool win_transfer_target(const Image &image,U32 target,U32 limit) {
    const auto piece=image.runtime_piece(target);
    return piece && piece->win64_unwind && piece->entry==target && piece->begin==target &&
           piece->entry_end>target && piece->entry_end-target<=limit &&
           image.contiguous_code(target,piece->entry_end-target) && !image.go_code(target) &&
           !image.vectorcall_entry(target);
}

// A PE caller can access local fields and still explicitly pass a whole
// object, the address of a member, or a freshly loaded child to a helper.
// Keep the register proof from the main walk. Defer all lookups until we
// know that the caller has no existing delegation and needs this evidence.
class WinObjectTransfers {
    static constexpr auto &args=WinInputSlots::arguments;
    struct Site {
        Iter op;
        std::array<FieldCall::Input,4> values{};
    };
    std::vector<Site> sites;
    bool overflow=false;
    struct Setup { unsigned assigned=0; U32 first=Missing; };
    static Setup setup(const Image &image,Iter begin,Iter it) {
        Setup out;
        unsigned written=0;
        bool clean=true;
        for (unsigned n=0;n<6 && it!=begin;++n) {
            if (it->second.incoming || it->second.non_branch_entry || it->second.remote_label) break;
            const auto next=it->first;
            const auto &[ip,op]=*--it;
            const auto &ins=op.ins;
            if (ip+ins.length!=next || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || op.non_branch_entry || op.remote_label ||
                unknown_effect(ins) || !falls(image,op)) break;
            ZydisDecodedOperand tmp[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,tmp);
            if (!all.data()) break;
            for (unsigned i=0;i<all.size();++i) {
                const auto &v=all[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) clean=false;
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(v.reg.value)>=16) continue;
                const auto bit=1u<<slot(v.reg.value);
                if (written&bit) continue;
                written|=bit;
                if (i || v.size!=64 || ins.operand_count_visible!=2) continue;
                const auto &src=op.ops[1];
                const auto m=ins.mnemonic;
                if ((m==ZYDIS_MNEMONIC_MOV && (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.reg.value!=v.reg.value)) ||
                    (m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                     (src.mem.base!=v.reg.value || src.mem.index!=ZYDIS_REGISTER_NONE || src.mem.disp.value)) ||
                    ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                     src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u))
                    out.assigned|=bit;
            }
            if (clean) out.first=ip;
        }
        return out;
    }
public:
    void observe(Iter it,const State &state,std::span<const Path> paths) {
        Site site{it};
        bool any=false;
        for (unsigned i=0;i<site.values.size();++i) {
            const auto value=state[slot(args[i])];
            if (!value.path || paths[value.path].entry_slot || paths[value.path].result ||
                (value.path>site.values.size() && !value.load)) continue;
            site.values[i]={value.path,static_cast<std::int32_t>(value.offset)};
            any=true;
        }
        if (!any) return;
        if (sites.size()==32) overflow=true;
        else sites.push_back(site);
    }
    void append(const Image &image,U32 entry,FunctionCode &code,std::span<const Path> paths,
                std::span<const Field> fields,const std::map<unsigned,unsigned> &children) const {
        if (sites.empty() || !code.field_calls.empty() || !win_transfer_caller(image,entry,code)) return;
        for (const auto &s:sites) {
            const auto ip=s.op->first,target=*s.op->second.direct;
            if ((target>=entry && target<*code.bound) || (image.has_entry() && target==image.pe.entry_rva)) continue;
            const auto def=setup(image,code.ops.begin(),s.op);
            if (!def.assigned) continue;
            FieldCall call{entry,ip,target};
            unsigned child=0;
            bool any=false;
            for (unsigned i=0;i<s.values.size();++i) {
                const auto input=s.values[i];
                if (!input.argument) continue;
                if (input.argument>s.values.size()) {
                    child=child ? Missing : i+1;
                } else if (def.assigned&(1u<<slot(args[i]))) {
                    call.inputs[i]=input;
                    any=true;
                }
            }
            // The child needs its own path, even when its register has the
            // same number as a caller input passed in a different register.
            if (child && child!=Missing && (def.assigned&(1u<<slot(args[child-1])))) {
                const auto input=s.values[child-1];
                if (loaded_object(input.argument,s.values.size(),paths,fields,children,def.first,ip)) {
                    const auto &path=paths[input.argument];
                    call.object=path.text;
                    call.depth=path.depth;
                    call.object_input=child;
                    call.inputs[child-1].offset=input.offset;
                }
            }
            if (!any && !call.object_input) continue;
            if (!win_transfer_target(image,target,384)) continue;
            const auto prior=std::ranges::find_if(code.field_calls,[&](const FieldCall &other) {
                return other.target==target && other.inputs==call.inputs &&
                       other.object_input==call.object_input && other.object==call.object;
            });
            if (prior!=code.field_calls.end()) {
                ++prior->sites;
                prior->ip=std::min(prior->ip,ip);
            } else if (code.field_calls.size()<8) code.field_calls.push_back(std::move(call));
            else { code.field_limit=true; break; }
        }
        if (overflow && !code.field_calls.empty()) code.field_limit=true;
    }
};

// An incoming pointer cannot refer to a private allocation in this
// activation. Require a fixed frame, no address escape and a normal ABI.
// The SysV red zone below RSP is private only for a call-free function.
struct LocalArea {
    // RBP relative to the high end of the allocation: positive for
    // registers pushed after MOV RBP,RSP, nonpositive for LEA after SUB.
    std::int64_t size=0,frame_bias=0;
    U32 anchor=Missing;
    bool frame=false,red_zone=false;
    bool contains(Reg base,std::int64_t at) const {
        if (base==ZYDIS_REGISTER_RSP)
            return red_zone ? at>=-size && at+8<=0 : at>=0 && at+8<=size;
        return frame && base==ZYDIS_REGISTER_RBP && at+frame_bias>=-size && at+frame_bias+8<=0;
    }
    static LocalArea find(const Image &image,const FunctionCode &code,U32 entry,U32 lea=Missing) {
        const auto f=image.function_home(entry);
        if (!f || f->first!=entry || (image.has_entry() && entry==image.pe.entry_rva) ||
            (!image.sysv_abi() && (!windows_user_subsystem(image.pe.subsystem) || image.vectorcall_entry(entry)))) return {};
        LocalArea out;
        bool setup=true,teardown=false;
        U32 after_sub=Missing;
        for (const auto &[ip,op]:code.ops) {
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            const auto *a=op.ops;
            if (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP) continue;
            if (setup && m==ZYDIS_MNEMONIC_PUSH && ins.operand_width==64 &&
                a[0].type==ZYDIS_OPERAND_TYPE_REGISTER && a[0].reg.value!=ZYDIS_REGISTER_RSP) {
                if (out.frame) {
                    if (a[0].reg.value==ZYDIS_REGISTER_RBP) return {};
                    out.frame_bias+=8;
                }
                continue;
            }
            if (setup && !out.frame && m==ZYDIS_MNEMONIC_MOV && a[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                a[0].reg.value==ZYDIS_REGISTER_RBP && a[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                a[1].reg.value==ZYDIS_REGISTER_RSP) {
                out.frame=true;
                continue;
            }
            if (setup && m==ZYDIS_MNEMONIC_SUB && a[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                a[0].reg.value==ZYDIS_REGISTER_RSP && a[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                a[1].imm.value.s>0 && a[1].imm.value.s<0x100000) {
                out.size=a[1].imm.value.s;
                after_sub=ip+ins.length;
                setup=false;
                continue;
            }
            if (lea!=Missing && ip==lea && ip==after_sub && !out.frame &&
                m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                a[0].type==ZYDIS_OPERAND_TYPE_REGISTER && a[0].reg.value==ZYDIS_REGISTER_RBP &&
                a[1].type==ZYDIS_OPERAND_TYPE_MEMORY && a[1].mem.base==ZYDIS_REGISTER_RSP &&
                a[1].mem.index==ZYDIS_REGISTER_NONE && a[1].mem.disp.value>=0 &&
                a[1].mem.disp.value<=out.size && a[1].mem.disp.value%16==0) {
                out.anchor=ip;
                out.frame=true;
                out.frame_bias=a[1].mem.disp.value-out.size;
                continue;
            }
            setup=false;
            if (lea!=Missing && (ins.meta.category==ZYDIS_CATEGORY_CALL ||
                ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                unknown_effect(ins))) return {};
            if (!out.size) {
                if (!image.is_elf() || (image.bytes[7]!=0 && image.bytes[7]!=3)) return {};
                out.red_zone=true;
                out.size=128;
            }
            if (out.red_zone && ins.meta.category==ZYDIS_CATEGORY_CALL) return {};
            if (m==ZYDIS_MNEMONIC_RET) {teardown=false; continue;}
            if ((m==ZYDIS_MNEMONIC_ADD && a[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                a[0].reg.value==ZYDIS_REGISTER_RSP && a[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) ||
                m==ZYDIS_MNEMONIC_POP || m==ZYDIS_MNEMONIC_LEAVE) {
                teardown=true;
                continue;
            }
            if (teardown || ins.meta.category==ZYDIS_CATEGORY_PUSH || ins.meta.category==ZYDIS_CATEGORY_POP ||
                m==ZYDIS_MNEMONIC_ENTER) return {};
            auto stack=[&](Reg r) {
                return slot(r)==slot(ZYDIS_REGISTER_RSP) || (out.frame && slot(r)==slot(ZYDIS_REGISTER_RBP));
            };
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=a[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && stack(v.reg.value)) return {};
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    (stack(v.mem.index) || (stack(v.mem.base) && !frame_slot(v,ins.address_width)))) return {};
            }
        }
        return out;
    }
};

using SavedPointers=std::map<std::pair<Reg,std::int64_t>,Pointer>;

// A stack store alone says nothing about a helper's arguments. Preserve
// the exact caller values, then require the helper to reload the same
// eight bytes before using them as an address. A register can also carry
// an object from the caller's incoming stack, including a subobject.
class WinStackTransfers {
    struct Value { unsigned position; Pointer pointer; };
    struct Site { U32 ip,target; std::vector<Value> values{}; };
    std::vector<Site> sites;
    bool overflow=false;
public:
    // A non-null check may separate the child load from the call. Use
    // the register and spill proofs for control flow. Also require every
    // link in the sampled chain to follow the last possible object store.
    static U32 clean_since(const Image &image,const FunctionCode &code,U32 ip,std::optional<LocalArea> &locals) {
        if (code.back_edge) return ip;
        auto it=code.ops.find(ip);
        for (unsigned n=0;n<48 && it!=code.ops.begin();++n) {
            const auto &[pc,op]=*--it;
            if (op.non_branch_entry || op.remote_label || unknown_effect(op.ins) ||
                op.ins.meta.category==ZYDIS_CATEGORY_CALL) break;
            ZydisDecodedOperand tmp[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,pc,op,tmp);
            if (!all.data()) break;
            for (const auto &v:all) {
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (!frame_slot(v,op.ins.address_width) || bit_string_index(op.ins,op.ops)) return ip;
                if (v.mem.base==ZYDIS_REGISTER_RBP) {
                    if (code.ops.size()>8192) return ip;
                    if (!locals) locals=LocalArea::find(image,code,code.ops.begin()->first);
                    if (!v.size || v.size>64 || !locals->contains(v.mem.base,v.mem.disp.value)) return ip;
                }
            }
            ip=pc;
        }
        return ip;
    }

    void observe(Iter it,const State &state,const SavedPointers &saved,std::span<const Path> paths) {
        const auto &[ip,op]=*it;
        Site site{ip,*op.direct};
        const auto add=[&](unsigned position,Pointer value) {
            if (!value.path || paths[value.path].result || (!paths[value.path].root && !value.load)) return;
            if (sites.size()>=32 || site.values.size()>=8) { overflow=true; return; }
            site.values.push_back({position,value});
        };
        for (unsigned i=0;i<4;++i) {
            const auto value=state[slot(WinInputSlots::arguments[i])];
            if (paths[value.path].entry_slot) add(i+1,value);
        }
        // The straight-line save map is cleared at a join, an RSP
        // adjustment, an opaque write, or a call. CALL pushes the return
        // address. A tail jump does not.
        for (const auto &[cell,value]:saved) {
            if (cell.first!=ZYDIS_REGISTER_RSP || cell.second%8) continue;
            const auto pos=cell.second/8+(op.ins.mnemonic==ZYDIS_MNEMONIC_CALL ? 1 : 0);
            if (pos>=5 && pos<=64) add(static_cast<unsigned>(pos),value);
        }
        if (!site.values.empty()) sites.push_back(std::move(site));
    }

    void append(const Image &image,U32 entry,FunctionCode &code,std::span<const Path> paths,
                std::span<const Field> fields,const std::map<unsigned,unsigned> &children) const {
        if (sites.empty() || !win_transfer_caller(image,entry,code)) return;
        const auto original=code.field_calls.size();
        std::optional<LocalArea> locals;
        for (const auto &site:sites) {
            const auto dst=site.target;
            if ((dst>=entry && dst<*code.bound) || (image.has_entry() && dst==image.pe.entry_rva)) continue;
            if (!win_transfer_target(image,dst,4096)) continue;
            FieldCall call{entry,site.ip,dst};
            U32 first=Missing;
            for (const auto &[position,value]:site.values) {
                const auto &path=paths[value.path];
                const auto offset=static_cast<std::int32_t>(value.offset);
                if (path.root) {
                    if (value.path>4 && !path.entry_slot) continue;
                    const auto source=path.entry_slot ? path.entry_slot : value.path;
                    call.stack.push_back({position,{source,offset}});
                } else if (!call.object_input && value.load) {
                    if (first==Missing) first=clean_since(image,code,site.ip,locals);
                    if (!loaded_object(value.path,4,paths,fields,children,first,site.ip)) continue;
                    call.object=path.text;
                    call.depth=path.depth;
                    call.object_input=position;
                    call.stack.push_back({position,{0,offset}});
                }
            }
            if (call.stack.empty()) continue;
            // Do not change the interpretation of a shared transfer.
            // An individual site's root mapping can join its existing
            // register walk. A child has its own type and depth checks.
            const auto split=code.field_calls.begin()+original;
            const auto existing=std::find_if(code.field_calls.begin(),split,[&](const FieldCall &c) {
                return c.ip==site.ip && c.sites==1 && c.target==dst;
            });
            if (existing!=split && !call.object_input) {
                existing->stack=std::move(call.stack);
                continue;
            }
            const auto prior=std::find_if(split,code.field_calls.end(),[&](const FieldCall &c) {
                return c.target==dst && c.stack==call.stack && c.object==call.object &&
                       c.object_input==call.object_input;
            });
            if (prior!=code.field_calls.end()) {
                ++prior->sites;
                prior->ip=std::min(prior->ip,site.ip);
            } else if (code.field_calls.size()-original<8) {
                call.additional=true;
                code.field_calls.push_back(std::move(call));
            } else { code.field_limit=true; break; }
        }
        if (overflow && !code.field_calls.empty()) code.field_limit=true;
    }
};

// An untyped leaf may return its argument, an interior address, or
// the pointer sampled from one field. A helper summary carries no
// caller state. Instantiate it with the exact pre-CALL values here.
class WinReturnedObjects {
    std::map<U32,WinSlotWrites::Address> helpers;
    std::optional<bool> caller;
    std::optional<LocalArea> locals;
    unsigned budget=16;
public:
    Pointer resolve(const Image &image,U32 entry,FunctionCode &code,Iter it,const State &state,
                    const SavedPointers &saved,std::vector<Path> &paths,
                    std::span<const Field> fields,const std::map<unsigned,unsigned> &children) {
        const auto &[ip,op]=*it;
        if (!budget || !op.direct || op.destination || op.no_return || op.ins.operand_width!=64 ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative ||
            !return_use(std::next(it),code.ops.end())) return {};
        --budget;
        if (!caller) caller=win_transfer_caller(image,entry,code);
        const auto target=*op.direct;
        if (!*caller || (target>=entry && target<*code.bound) ||
            (image.has_entry() && target==image.pe.entry_rva)) return {};
        auto [summary,fresh]=helpers.try_emplace(target);
        if (fresh) summary->second=WinSlotWrites::returned(image,target);
        const auto &result=summary->second;
        if (!result) return {};
        Pointer source;
        if (result.input<=4) source=state[slot(WinInputSlots::arguments[result.input-1])];
        else {
            const auto cell=saved.find({ZYDIS_REGISTER_RSP,8*(result.input-1)});
            if (cell==saved.end()) return {};
            source=cell->second;
        }
        const auto &root=paths[source.path];
        if (!source.path || root.result || !root.addressable() || (root.depth>=4 && result.load)) return {};
        if (!root.root) {
            if (!source.load || root.parent==Missing || fields[root.parent].first_read!=source.load) return {};
            const auto first=WinStackTransfers::clean_since(image,code,ip,locals);
            if (!loaded_object(source.path,4,paths,fields,children,first,ip)) return {};
        }
        const auto at=source.offset+(result.load ? result.member : result.offset);
        if (at<INT32_MIN || at>INT32_MAX) return {};
        auto text=root.address();
        if (result.load) text="*("+text+displacement(at)+")";
        const auto path=static_cast<unsigned>(paths.size());
        paths.push_back({std::move(text),{},Missing,root.depth+unsigned(result.load!=0),true,false,0,nullptr,
                         0,{ip,result.load,source.load}});
        return {path,result.load ? result.offset : at,ip};
    }
};

// A missed stack reload may cross joins and loops. Walk the incoming
// edges until each path reaches an exact spill of the same entry input.
// Never learn a spill from the reload that is being justified.
struct InputSpills {
    struct Store { U32 ip; Reg base; std::int64_t offset; Pointer value; };
    struct Branch { U32 target; Iter from; unsigned visited=0; };
    std::vector<Store> stores;
    std::vector<Branch> incoming;
    std::vector<Iter> pending;
    // One shared limit for all searches, including loop revisits.
    unsigned budget=8192;
    bool ready=false;
    std::optional<LocalArea> area;
    std::vector<U32> input_writes;

    Pointer reload(const Image &image,FunctionCode &code,U32 entry,U32 ip,Reg base,std::int64_t offset) {
        if (!budget || stores.empty() || code.ops.size()>8192 || code.ops.begin()->first!=entry ||
            !code.partial.empty() || !code.jumps.empty() || !code.local_dispatch_closed()) return {};
        if (std::none_of(stores.begin(),stores.end(),[&](const Store &s) {
            return s.base==base && s.offset==offset;
        })) return {};
        if (!ready) {
            for (auto it=code.ops.begin();it!=code.ops.end();++it) {
                const auto &op=it->second;
                const auto kind=op.ins.meta.category;
                const bool branch=kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR;
                if (branch && !op.direct && !code.switches.empty()) {
                    // Revisit the spill on every distinct table predecessor.
                    // A provisional slot cannot supply a stored identity.
                    const auto table=code.switches.find(it->first);
                    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP || table==code.switches.end() ||
                        table->second.possible() || table->second.targets.empty() ||
                        !table->second.other_local.empty()) { budget=0; return {}; }
                    table->second.each_transfer([&](U32 target,unsigned count) {
                        if (!budget) return;
                        --budget;
                        const auto dest=code.ops.find(target);
                        if (dest==code.ops.end() || dest->second.incoming<count) budget=0;
                        else incoming.push_back({target,it});
                    });
                    if (!budget) return {};
                    continue;
                }
                if (unknown_effect(op.ins) || (kind==ZYDIS_CATEGORY_CALL && op.destination) ||
                    (branch && (!op.direct || (!op.destination && code.ops.contains(*op.direct))))) {
                    budget=0;
                    return {};
                }
                if (op.destination && op.direct) incoming.push_back({*op.direct,it});
            }
            std::ranges::sort(incoming,{},&Branch::target);
            ready=true;
        }
        bool touched_input=false;
        Pointer match{};
        pending.clear();
        pending.push_back(code.ops.find(ip));
        const auto stamp=budget--;
        auto visit=[&](Iter it) {
            if (!budget) return false;
            --budget;
            const auto &[pos,op]=*it;
            const auto &ins=op.ins;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto operands=data_operands(image,pos,op,args);
            if (!operands.data()) return false;
            for (unsigned n=0;n<operands.size();++n) {
                const auto &v=operands[n];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    const auto r=slot(v.reg.value);
                    if (r==slot(ZYDIS_REGISTER_RSP) || r==slot(base)) return false;
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    if (!n && std::find(input_writes.begin(),input_writes.end(),pos)!=input_writes.end()) {
                        if (!area) area=LocalArea::find(image,code,entry);
                        if (area->contains(base,offset)) { touched_input=true; continue; }
                    }
                    if (!frame_slot(v,ins.address_width) || v.mem.base!=base || !v.size || v.size>512 ||
                        v.size%8 || bit_string_index(ins,operands.data())) return false;
                    const auto at=v.mem.disp.value;
                    if (at>=offset+8 || at+v.size/8<=offset) continue;
                    const auto saved=std::ranges::find(stores,pos,&Store::ip);
                    if (at!=offset || v.size!=64 || saved==stores.end() ||
                        (match.path && match!=saved->value)) return false;
                    match=saved->value;
                    return true;
                }
            }
            pending.push_back(it);
            return true;
        };
        while (!pending.empty()) {
            const auto it=pending.back();
            pending.pop_back();
            const auto here=it->first;
            if (here==entry) return {};
            const auto prev=std::prev(it);
            const bool adjacent=std::uint64_t(prev->first)+prev->second.ins.length==here && falls(image,prev->second);
            auto edge=std::ranges::lower_bound(incoming,here,{},&Branch::target);
            if (edge!=incoming.end() && edge->target==here) {
                // Every cycle has a jump target. Marking only those targets
                // also bounds walks through straight-line code without a set.
                if (edge->visited==stamp) continue;
                edge->visited=stamp;
                do {
                    if (!visit(edge->from)) return {};
                } while (++edge!=incoming.end() && edge->target==here);
            } else if (!adjacent) return {};
            if (adjacent && !visit(prev)) return {};
        }
        // An intervening input write can change the parent of a nested
        // pointer, even if it cannot alias the private spill itself.
        return touched_input && match.load ? Pointer{} : match;
    }
};

NativeLine access_line(U32 ip,std::string text,const ZydisDecodedOperand &v,U32 load=Missing) {
    const bool read=v.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
    const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
    text+=read && write ? " read/write" : read ? " read" : " write";
    text+=std::to_string(v.size);
    if (load!=Missing) text+=" load@+0x"+hex_rva(load);
    return {ip,std::move(text)};
}

void append_offsets(std::string &text,const FieldOffsets &bounds,std::int64_t adjustment=0) {
    if (!bounds.count) return;
    if (adjustment) for (unsigned n=0;n<bounds.count;++n) {
        const auto offset=bounds.offsets[n]+adjustment;
        if (offset<INT32_MIN || offset>INT32_MAX) return;
    }
    text+=" (offset in {";
    for (unsigned n=0;n<bounds.count;++n) {
        if (n) text+=", ";
        text+=displacement(bounds.offsets[n]+adjustment);
    }
    text+="})";
}

// The decoder can mark a masked load as READ even if the mask can
// disable every lane. These stand-alone rows have no mask annotation.
bool direct_access(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand &v) {
    if (ins.avx.mask.reg>=ZYDIS_REGISTER_K1 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7) return false;
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_VMASKMOVPS: case ZYDIS_MNEMONIC_VMASKMOVPD:
    case ZYDIS_MNEMONIC_VPMASKMOVD: case ZYDIS_MNEMONIC_VPMASKMOVQ: return false;
    default: break;
    }
    return v.actions==ZYDIS_OPERAND_ACTION_READ || v.actions==ZYDIS_OPERAND_ACTION_WRITE ||
           v.actions==ZYDIS_OPERAND_ACTION_READWRITE;
}

// A unit-scale SIB can put a pointer in the index position. Record the
// observed address only. Do not infer a pointer type, track the value
// loaded here, or change the inputs eligible for callee expansion.
std::optional<NativeLine> indexed_object(const Image &image,const FunctionCode &code,Iter it,
        const ZydisDecodedOperand &v,Pointer object,std::span<const Path> paths,std::span<const Field> fields) {
    if (!object.path || v.mem.scale!=1 || !v.size || v.size>512 || v.size%8 ||
        !direct_access(it->second.ins,v)) return {};
    const auto &path=paths[object.path];
    const auto delta=object.offset+v.mem.disp.value;
    if ((!path.root && !object.load) || path.layout || !path.addressable() ||
        delta<INT32_MIN || delta>INT32_MAX) return {};
    const bool pointer=path.parent!=Missing && fields[path.parent].pointer;
    const auto bounds=scalar_base_offsets(image,code,it,v,delta,pointer);
    if (!bounds) return {};
    // A register in the parent expression may have been redefined.
    // Keep the loading instruction as a witness to its earlier value.
    auto text=path.address()+"["+ZydisRegisterGetString(v.mem.base)+"]"+displacement(delta);
    auto line=access_line(it->first,std::move(text),v);
    path.witness(line.text,object.load);
    append_offsets(line.text,*bounds);
    return line;
}
} // namespace

// The same access paths drive both typed operands in the body and the
// independent fields view. A second load through the same slot is a new
// pointer value, even though it contributes to the same observed layout.
// Run once on the complete, ordered field list. A page or a repeated
// query then sees the same spelling at every position, including via rows.
void Project::compact_unions(std::span<NativeLine> fields) {
    constexpr View marker=" union? ";
    std::array<View,4> seen{};
    unsigned count=0,remaining=64;
    for (auto &row:fields) {
        const auto pos=row.text.find(marker);
        if (pos==row.text.npos) continue;
        const auto start=pos+marker.size();
        const auto value=View(row.text).substr(start,row.text.find(' ',start)-start);
        if (count==seen.size() || value.size()>remaining || std::find(seen.begin(),seen.end(),value)!=seen.end())
            row.text.erase(start-2,value.size()+2);
        else {
            seen[count++]=value;
            remaining-=static_cast<unsigned>(value.size());
        }
    }
}

// A later loop iteration can see another object. A Win64 object store
// can alias an incoming home. Keep these conditional rows out of operand
// names, forwarded calls and type inference. Compare semantic access keys.
struct Project::ConditionalFields {
    using Key=std::tuple<std::string,std::int64_t,unsigned>;
    std::map<Key,unsigned> known;
    std::vector<U32> labels;
    std::vector<ArrayWalk> walks;
    LoopInputs graph;
    std::vector<NativeLine> rows;
    FieldListing *listing=nullptr;
    const Project *debug=nullptr;
    enum class Probe { None, Initial, Home } probe=Probe::None;
    bool homes=false,dispatch=false,unresolved=false,retry_homes=false;
    unsigned select_budget=512,child_budget=256,address_budget=256;

    // Check only the location of an eight-byte read. The virtual range
    // may include zero-filled storage and need not have any file bytes.
    static bool mapped_slot(const Image &image,U32 at) {
        const auto end=std::uint64_t(at)+8;
        if (end>image.pe.image_size) return false;
        bool found=false;
        for (const auto &s:image.pe.sections) {
            const auto limit=std::uint64_t(s.rva)+(s.vsize ? s.vsize : s.raw_size);
            if (end<=s.rva || at>=limit) continue;
            if (found || at<s.rva || end>limit || !(s.characteristics&0x40000000u)) return false;
            found=true;
        }
        return found;
    }

    // Selected, loaded and computed addresses share register-copy rules.
    // Inspect only an uninterrupted local suffix. A captured index already
    // describes one register at an earlier instruction.
    template<bool CapturedIndex=false,class Visit>
    void follow(const Image &image,FunctionCode &code,Iter first,unsigned &budget,Visit visit) {
        const auto result=slot(first->second.ops[0].reg.value);
        unsigned active=1u<<result;
        std::array<std::int64_t,16> offsets{};
        auto next=first->first+first->second.ins.length;
        auto it=std::next(first);
        for (unsigned n=0;n<16 && active && budget && it!=code.ops.end();++n,++it) {
            --budget;
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if (ip!=next || op.incoming || op.non_branch_entry || op.remote_label || unknown_effect(ins) ||
                ins.meta.category==ZYDIS_CATEGORY_COND_BR || !falls(image,op)) break;
            next=ip+ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                // A secondary base address is often kept in RBX across
                // the first virtual call. Keep the captured pointer only,
                // not any value previously read through that pointer.
                if (!debug || CapturedIndex || op.linked() || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    (op.direct && (*op.direct==next || image.go_code(*op.direct))) ||
                    NoReturnCalls(image).returns_twice(ip,op.direct)) break;
                for (unsigned i=0;i<16;++i)
                    if (!nonvolatile_gpr(static_cast<Reg>(ZYDIS_REGISTER_RAX+i),image.sysv_abi()))
                        active&=~(1u<<i);
                continue;
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) break;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,args);
            if (!all.data()) break;
            unsigned clear=0;
            for (const auto &v:all)
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    clear|=1u<<slot(v.reg.value);
            const auto m=ins.mnemonic;
            const auto &dst=op.ops[0],&src=op.ops[1];
            if (!CapturedIndex && ins.operand_count_visible==2 && !op.index_checked) {
                const auto &mem=dst.type==ZYDIS_OPERAND_TYPE_MEMORY ? dst : src;
                if (mem.type==ZYDIS_OPERAND_TYPE_MEMORY && mem.mem.index!=ZYDIS_REGISTER_NONE &&
                    (active&(1u<<slot(mem.mem.base)))) resolve_index(image,code,it);
            }
            unsigned copy=16;
            std::int64_t add=0;
            if (ins.operand_count_visible==2 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.reg.value!=ZYDIS_REGISTER_RSP && dst.size==64 && slot(dst.reg.value)<16) {
                if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER)
                    copy=slot(src.reg.value);
                else if (m==ZYDIS_MNEMONIC_LEA && ins.address_width==64 &&
                         src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                         (src.mem.index==ZYDIS_REGISTER_NONE || (!CapturedIndex && op.fixed_index))) {
                    copy=slot(src.mem.base);
                    add=op.fixed_index ? op.index_displacement : src.mem.disp.value;
                } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                    copy=slot(dst.reg.value);
                    add=static_cast<std::int32_t>(src.imm.value.u);
                    if (m==ZYDIS_MNEMONIC_SUB) add=-add;
                }
            }
            if (ins.address_width==64 && !address_hint(ins) && !bit_string_index(ins,op.ops))
            for (unsigned i=0;i<ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS) ||
                    (CapturedIndex && v.mem.index!=ZYDIS_REGISTER_NONE) ||
                    !v.size || v.size>512 || v.size%8 || !(active&(1u<<slot(v.mem.base)))) continue;
                const bool read=v.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
                const bool write=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
                if (!read && !write) continue;
                std::string index;
                if (v.mem.index!=ZYDIS_REGISTER_NONE && !op.fixed_index) {
                    const auto r=slot(v.mem.index);
                    if (r>=16 || (active&(1u<<r))) continue;
                    index="["+std::string(ZydisRegisterGetString(v.mem.index));
                    if (v.mem.scale>1) index+="*"+std::to_string(v.mem.scale);
                    index+="]";
                }
                const auto delta=offsets[slot(v.mem.base)]+(op.fixed_index ? op.index_displacement : v.mem.disp.value);
                visit(it,v,index,delta);
            }
            const bool moved=active&(1u<<copy);
            active&=~clear;
            if (moved) {
                const auto value=offsets[copy]+add;
                if (value<INT32_MIN || value>INT32_MAX) continue;
                const auto r=slot(dst.reg.value);
                offsets[r]=value;
                active|=1u<<r;
            }
        }
    }

    // LEA samples the index without touching memory. Record later reads
    // and stores at their own addresses. Keep this local evidence out of
    // pointer state, call arguments, and array-stride inference.
    void indexed_address(const Image &image,FunctionCode &code,Iter first,Pointer object,
            const FieldOffsets &bounds,const std::map<U32,unsigned> &elements,
            std::span<const Path> paths,std::span<const Field> fields) {
        const auto &path=paths[object.path];
        if (path.layout || (!path.root && !object.load)) return;
        // A single direct parent already has an unambiguous field line.
        // For a repeated or nested load retain its instruction as well.
        auto load=object.load ? object.load : Missing;
        if (path.parent!=Missing) {
            const auto &parent=fields[path.parent];
            if (parent.read==1 && parent.first_read==load && paths[parent.path].root) load=Missing;
        }
        const auto &mem=first->second.ops[1].mem;
        const auto start=object.offset+mem.disp.value;
        std::string address;
        follow<true>(image,code,first,address_budget,[&](Iter it,const auto &v,const std::string &,std::int64_t d) {
            const auto at=start+d;
            if (at<INT32_MIN || at>INT32_MAX || elements.contains(it->first) ||
                !direct_access(it->second.ins,v)) return;
            if (address.empty()) {
                address=path.address()+"["+ZydisRegisterGetString(mem.index);
                if (mem.scale>1) address+="*"+std::to_string(mem.scale);
                address+="]";
            }
            auto line=access_line(it->first,address+displacement(at),v);
            path.witness(line.text,load==Missing ? 0 : load);
            line.text+=" lea@+0x"+hex_rva(first->first);
            append_offsets(line.text,bounds,d);
            code.observations->push_back(std::move(line));
        });
    }

    // A full MOV gives a second physical witness, distinct from all
    // possible sources. Never feed it back into definite pointer state.
    void child(const Image &image,FunctionCode &code,Iter load,View address) {
        const auto &op=load->second;
        if (!child_budget || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=64 ||
            slot(op.ops[0].reg.value)>=16 || op.ops[0].reg.value==ZYDIS_REGISTER_RSP ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ops[1].size!=64 ||
            op.non_branch_entry || op.remote_label) return;
        follow(image,code,load,child_budget,[&](Iter it,const auto &v,const std::string &index,std::int64_t delta) {
            const auto &ins=it->second.ins;
            if (delta<INT32_MIN || delta>INT32_MAX || (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX &&
                ins.avx.mask.reg>=ZYDIS_REGISTER_K1 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7)) return;
            std::string text=address.starts_with("(") ? "*"+std::string(address) : "*("+std::string(address)+")";
            rows.push_back(access_line(it->first,text+index+displacement(delta),v,load->first));
        });
    }

    void shared(const Image &image,FunctionCode &code,Iter it,U32 ip,const JoinedBases &bases,
                Pointer ptr,std::int64_t delta,const ZydisDecodedOperand &v,View index,std::span<const Path> paths) {
        if (!(v.actions&(ZYDIS_OPERAND_ACTION_MASK_READ|ZYDIS_OPERAND_ACTION_MASK_WRITE)) ||
            !v.size || v.size>512 || v.size%8 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return;
        auto address=bases.address(ptr,delta,index,paths);
        if (address.empty()) return;
        rows.push_back(access_line(ip,address,v));
        if (!listing) child(image,code,it,address);
    }

    // A CMOV samples its flags here, not at the later dereference. Keep
    // these alternatives separate from definite field and stack names.
    void selected(const Image &image,FunctionCode &code,Iter first,Pointer yes,Pointer no,
                  std::span<const Path> paths,const JoinedBases *bases) {
        const auto known=[&](const Pointer &p) {
            return p.joined || (p.path && paths[p.path].addressable() && (paths[p.path].root || p.load));
        };
        if (!select_budget || first->second.non_branch_entry || first->second.remote_label ||
            (!known(yes) && !known(no))) return;
        const auto &select=first->second;
        // Keep an image-relative fallback as a load at the CMOV, even if
        // it happens to point into writable or dynamically relocated data.
        std::optional<U32> fallback;
        const auto &from=select.ops[1];
        if (from.type==ZYDIS_OPERAND_TYPE_MEMORY && from.mem.base==ZYDIS_REGISTER_RIP)
            fallback=xref::static_address(image,first->first,select.ins,from);
        follow(image,code,first,select_budget,[&](Iter it,const auto &v,const std::string &index,std::int64_t delta) {
            const auto arm=[&](const Pointer &p)->std::string {
                const auto at=p.offset+delta;
                if (!known(p) || at<INT32_MIN || at>INT32_MAX) return {};
                if (p.joined) return bases->address(p,at,index,paths,true);
                auto text=paths[p.path].address()+index+displacement(at);
                if (debug && index.empty() && v.size==64) {
                    const auto owner=debug->vtable_owner(paths[p.path].record,at);
                    if (!owner.empty()) text+=" ("+std::string(owner)+" vptr)";
                }
                paths[p.path].witness(text,yes.path==no.path && yes.load!=no.load ? p.load : 0);
                return text;
            };
            auto a=arm(yes),b=arm(no);
            if (fallback && delta>=INT32_MIN && delta<=INT32_MAX && mapped_slot(image,*fallback))
                a="*(image+0x"+hex_rva(*fallback)+")"+index+displacement(delta);
            if (a.empty() && b.empty()) return;
            const bool complete=bases && !a.empty() && !b.empty() && known(yes) && known(no);
            if (a.empty()) a="unknown";
            if (b.empty()) b="unknown";
            auto text="("+std::string(ZydisMnemonicGetString(select.ins.mnemonic))+"@+0x"+
                      hex_rva(first->first)+" ? "+a+" : "+b+")";
            rows.push_back(access_line(it->first,text,v));
            if (complete) child(image,code,it,text);
        });
    }

    void collect(Field &f,const Path &path) {
        if (!f.label.empty() || f.storage || f.compress_mask!=ZYDIS_REGISTER_NONE) return;
        auto &seen=known[{path.address(),f.delta,f.bits}];
        const unsigned observed=unsigned(f.read!=0)+2u*unsigned(f.write!=0);
        const auto added=observed&~seen;
        seen|=observed;
        if (probe==Probe::None || !added) return;
        if (!(added&1)) {
            // A stable read can already have supplied the type and uses.
            // Do not attach its mask or extension to a conditional store.
            f.read=0;
            f.first_read=Missing;
            f.uses={};
            f.pointer=false;
        }
        if (!(added&2)) { f.write=0; f.first_write=Missing; }
        f.ip=std::min(f.first_read,f.first_write);
        rows.push_back({f.ip,note(f,path)+(probe==Probe::Initial ? " (first pass)" : " (if saved args intact)")});
    }

    // Definite observations retain their order and count. Each probe
    // starts from the original inputs and shares only the access keys.
    std::size_t append(const Project &project,const Image &image,U32 entry,FunctionCode &code,const FieldCall *via) {
        auto &all=*code.observations;
        const auto ordinary=all.size();
        const bool selected=!rows.empty();
        // Never combine a first iteration with an intact-home assumption.
        if (unresolved) {
            probe=Probe::Initial;
            project.bind_fields(image,entry,code,via,this);
        }
        if (retry_homes) {
            probe=Probe::Home;
            project.bind_fields(image,entry,code,via,this);
        }
        if (rows.empty()) return ordinary;
        if ((homes || dispatch || selected) && !via && !ordinary) code.field_scope="conditional field accesses";
        all.insert(all.end(),std::make_move_iterator(rows.begin()),std::make_move_iterator(rows.end()));
        return ordinary;
    }
};

std::size_t Project::query_fields(const Image &image,U32 entry,FunctionCode &code,const FlowListing *listing) const {
    // An incomplete operand walk is still useful for straight-line fields.
    // Replace it only after proving every edge of one bounded primary range.
    if (!code.resume_rva || code.ops.size()!=4096 || !code.bound || *code.resume_rva<entry ||
        *code.resume_rva>=*code.bound || *code.bound-entry>65536 || code.ops.begin()->first!=entry ||
        code.fragment || code.windowed || code.overlap || code.inferred || code.automatic_types ||
        image.project || image.go_code(entry)) return bind(image,entry,code);
    std::optional<FlowListing> local;
    if (!listing) listing=&local.emplace(field_listing(image,{entry,code.bound}));
    FieldListing full{image,*listing,code.ops.end()};
    if (!full.index(code,entry)) return bind(image,entry,code);

    ConditionalFields extra;
    extra.listing=&full;
    bind_fields(image,entry,code,nullptr,&extra);
    if (!full.complete) return bind(image,entry,code);
    return extra.append(*this,image,entry,code,nullptr);
}

std::size_t Project::bind(const Image &image,U32 entry,FunctionCode &code,const FieldCall *via) const {
    // An untyped project is only bound on an explicit fields query.
    // Keep ordinary bodies and typed rendering on the normal single pass.
    ConditionalFields extra;
    extra.homes=!image.sysv_abi() && code.partial.empty() &&
        (!code.inferred || (!via && WinInputSlots::leaf_candidate(image,entry,code)));
    // One-hop forwarding starts from the caller's proven inputs. The
    // first pass may describe their uses, never create another transfer.
    extra.dispatch=!image.sysv_abi() && (!via || !via->depth) && code.back_edge && code.ops.size()<=8192 &&
        (!code.switches.empty() || (code.partial.empty() && advances_pointer(code))) &&
        (!code.inferred || (!via && exported_loop(image,entry,code)));
    const bool roots=!via || !via->depth ||
        std::ranges::any_of(via->inputs,[](const FieldCall::Input &v) {return v.argument!=0;});
    const bool check=roots && !code.resume_rva && !code.overlap && !code.windowed && !code.fragment &&
        ((code.bound && !code.inferred) || (code.inferred && (extra.homes || extra.dispatch))) &&
        (!image.sysv_abi() ? code.ops.size()<=8192 && (extra.homes || extra.dispatch) :
                       image.is_elf() && code.ops.size()<=12288 &&
                       (code.partial.empty() || code.switch_edges_closed)) &&
        !image.project && !code.automatic_types && source.empty() && !find(entry) && !image.go_code(entry);
    // A debug declaration can name the original object, but must not
    // erase a conditional adjustment to another subobject. Preserve
    // the alternatives as field observations only. No propagation of
    // the selected value into a named operand or another call.
    if (!via && code.automatic_types.get()==this && !source.empty() && !image.project &&
        code.bound && !code.inferred && !code.resume_rva && !code.overlap && !code.windowed &&
        !code.fragment && !code.back_edge && code.partial.empty() && code.jumps.empty() &&
        code.local_dispatch_closed() && !code.ops.empty() && code.ops.begin()->first==entry) {
        extra.debug=this;
        extra.homes=extra.dispatch=false;
    }
    bind_fields(image,entry,code,via,check || extra.debug ? &extra : nullptr);
    return extra.append(*this,image,entry,code,via);
}

void Project::bind_fields(const Image &image,U32 entry,FunctionCode &code,const FieldCall *via,
                          ConditionalFields *extra) const {
    const bool replay=extra && extra->probe!=ConditionalFields::Probe::None;
    auto *listing=extra ? extra->listing : nullptr;
    const bool initial=extra && extra->probe==ConditionalFields::Probe::Initial;
    const bool cyclic=listing ? listing->may_loop : code.back_edge && (image.sysv_abi() || (extra && extra->dispatch));
    auto *loop=cyclic && (!replay || initial) ? extra : nullptr;
    auto &output=replay ? extra->rows : code.observations.emplace();
    if (code.fragment || code.overlap || code.ops.empty()) return;
    const bool go=image.go_code(entry);
    if (go && via) return;
    const auto *fn=find(via ? via->caller : entry);
    const bool sysv=image.sysv_abi();
    if (!go && ((!sysv && image.vectorcall_entry(entry)) ||
        (image.is_elf() && image.has_entry() && entry==image.pe.entry_rva && !fn))) return;
    // A wrapper may see only a forward declaration. An independently typed
    // callee can have the definition, and casts scoped to its own registers.
    auto child_types=via && !source.empty() ? Project::automatic(image,entry) : nullptr;
    const auto *target_fn=child_types ? child_types->find(entry) : nullptr;
    const auto *local=via ? child_types.get() : this;

    // Own the declaration until all paths have been rendered. Keep
    // failures as well, so a repeated call never repeats a debug lookup.
    std::map<U32,std::unique_ptr<Project>> results;
    const bool complete=!via && fn && code.bound && !code.inferred && code.partial.empty() &&
        code.jumps.empty() && code.local_dispatch_closed() && code.ops.begin()->first==entry;
    bool track_results=complete && !source.empty() && !image.project;
    bool project_bases=complete && !go && image.project.get()==this;
    const auto returned=[&](const Path &path) {return !via && path.layout && path.layout!=this;};
    unsigned input_fields=0;
    unsigned entry_slot_reg=16;
    U32 entry_slot_load=0;
    std::uint64_t entry_slot_disp=0;
    std::vector<NativeLine> slot_writes;
    std::vector<Field> fields;
    MaskedMoves masked;
    Stores stores;
    IntegerFieldUses integer_uses;
    FieldAssignments assignments;
    const bool show_checks=!go && !listing && !replay && !fn && !image.project &&
        !code.automatic_types && source.empty() && code.partial.empty();
    const bool untyped_body=!via && !go && !image.project && !fn && source.empty() && code.bound &&
        !code.inferred && !code.windowed && !code.resume_rva && code.partial.empty() &&
        code.jumps.empty() && code.switches.empty() && code.ops.begin()->first==entry;
    const bool show_values=show_checks && !sysv && !code.windowed && !code.resume_rva &&
        code.jumps.empty() && code.local_dispatch_closed() && code.ops.begin()->first==entry;
    const auto owner=untyped_body && sysv && image.is_elf() && !replay && !listing &&
        !code.back_edge && code.ops.size()<=128 ? image.function_home(entry) : std::nullopt;
    bool slot_prefix=owner && owner->first==entry && owner->second==*code.bound;
    std::map<std::tuple<std::uint64_t,unsigned,unsigned,unsigned>,std::string> alternatives;
    bool show_stores=untyped_body && !replay;
    std::optional<RetryWrite> cas;
    std::vector<Path> paths(1);
    std::map<std::tuple<unsigned,std::int64_t,unsigned>,unsigned> locations;
    std::map<unsigned,unsigned> children;
    std::map<unsigned,FieldOffsets> bounds;
    std::map<std::pair<unsigned,View>,unsigned> casts;
    State state{};
    constexpr auto &win=WinInputSlots::arguments;
    constexpr Reg unix_regs[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                              ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
    const auto inputs=go ? std::span<const Reg>{} :
                      sysv ? std::span<const Reg>(unix_regs) : std::span<const Reg>(win);
    // A Go pointer can arrive in a register that a C ABI reserves for
    // another purpose. Name observed origins, never parameter positions.
    const auto retry=go && code.ops.begin()->first==entry ? go_retry_inputs(image,code) : std::nullopt;
    if (go) for (unsigned i=0;i<state.size();++i) {
        if (retry && !(*retry & (1u<<i))) continue;
        const auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+i);
        if (reg==ZYDIS_REGISTER_RSP || reg==ZYDIS_REGISTER_RBP || reg==ZYDIS_REGISTER_R14) continue;
        state[i].path=static_cast<unsigned>(paths.size());
        paths.push_back({"entry."+std::string(ZydisRegisterGetString(reg)),{},Missing,0,true});
    }
    InputArms arms;
    std::optional<FieldCall> branch_call;
    bool ambiguous_call=false;
    if (!initial && !go && !via && !fn && !image.project && !code.automatic_types &&
        image.is_elf() && code.bound && !code.inferred && !code.resume_rva && !code.windowed &&
        code.partial.empty() && code.has_targets) arms.find(image,code,entry);
    struct BaseSite { Iter op; unsigned operand,field; };
    std::vector<BaseSite> updates;
    auto name_base=[&](Iter it,unsigned i,const Path &root,bool direct) {
        auto &names=code.operand_names[it->first];
        names.inputs[i]=root.reference && direct ? "&"+root.text : root.address();
        names.address_base=true;
        it->second.names=&names;
    };
    // Input roots retain their original indices. A loaded object is
    // distinct from all of them, including the root of its own chain.
    const auto forwarded=[&](unsigned i) {
        auto input=via->inputs[i];
        if (via->object_input==i+1) input.argument=static_cast<unsigned>(inputs.size()+1);
        return input;
    };
    unsigned pointer_bases=0;
    for (unsigned i=0;i<inputs.size();++i) {
        const auto *arg=fn ? fn->input(i) : nullptr;
        if ((track_results || project_bases) && arg && arg->bits==64 && !arg->record().empty() &&
            pointer_name(arg->name,fn->label)) pointer_bases|=1u<<(i+1);
        paths.push_back({arg ? arg->name : "arg"+std::to_string(i+1),arg ? arg->record() : View{},Missing,0,true,
                         arg && arg->reference(),arg ? arg->bits : 0u});
        if (via) {
            const auto src=forwarded(i);
            const auto *target=target_fn ? target_fn->input(i) : nullptr;
            if (target_fn && (!target || target->bits!=64)) continue;
            if (via->object_input==i+1) {
                // Use the single child expression captured in the caller.
                // An incompatible declaration defeats this optional expansion.
                const auto *decl=target_fn ? target_fn : find(entry);
                if (decl && !decl->result.type.empty()) {
                    const auto *input=decl->input(i);
                    if (!input) continue;
                    const auto type=input->record();
                    if (type.empty() || (!via->record.empty() && type!=via->record)) continue;
                }
            }
            state[slot(inputs[i])]={src.argument,src.offset};
        } else if (arg || !fn || fn->result.type.empty()) state[slot(inputs[i])].path=i+1;
    }
    if (via && via->object_input)
        paths.push_back({via->object,via->record,Missing,via->depth,true,false,64});
    if (target_fn) for (unsigned i=0;i<std::min(inputs.size(),target_fn->parameters.size());++i) {
        const auto arg=forwarded(i);
        if (!arg.argument || arg.offset) continue;
        auto &root=paths[arg.argument];
        const auto *input=target_fn->input(i);
        if (input && !root.record.empty() && root.record==input->record() &&
            !records.contains(root.record) && child_types->records.contains(root.record))
            root.layout=child_types.get();
    }

    // Stack transfers use the caller's physical positions. Allocate
    // distinct paths after all register roots and any loaded child.
    const bool transferred=via && !sysv && !via->stack.empty();
    const auto transferred_value=[&](const FieldCall::StackInput &arg) -> Pointer {
        const auto [source,offset]=arg.source;
        if (!source) return {static_cast<unsigned>(inputs.size()+1),offset};
        if (source<=inputs.size()) return {source,offset};
        auto p=std::ranges::find(paths,source,&Path::entry_slot);
        const auto id=static_cast<unsigned>(p-paths.begin());
        if (p==paths.end()) paths.push_back(Path::stack_input(source));
        return {id,offset};
    };
    if (transferred) for (const auto &arg:via->stack)
        if (arg.position<=inputs.size()) state[slot(inputs[arg.position-1])]=transferred_value(arg);
    const bool entry_slots=!via && !go && !sysv && !initial && !listing && !fn &&
        !image.project && !code.automatic_types && source.empty();
    WinInputSlots input_slots(state,extra && extra->probe==ConditionalFields::Probe::Home,entry_slots,transferred);
    if (fn && !go && !sysv && !via) {
        for (unsigned i=4;i<fn->parameters.size() && i<64;++i) {
            const auto *arg=fn->input(i);
            if (!arg || arg->bits!=64 || arg->record().empty()) continue;
            input_slots.declare(i,{static_cast<unsigned>(paths.size())});
            paths.push_back({arg->name,arg->record(),Missing,0,true,arg->reference(),64});
        }
    }
    if (transferred) for (const auto &arg:via->stack)
        if (arg.position>inputs.size()) input_slots.declare(arg.position-1,transferred_value(arg));
    // Count edges independently of any folded comparison labels in a cached
    // body. An unknown switch input or back-edge discards ambiguous values.
    std::map<U32,Edge> forward;
    bool choices=extra && !replay && (listing || (untyped_body && code.ops.rbegin()->first<*code.bound));
    U32 fallthrough=entry;
    if (!initial && !listing) for (const auto &[ip,op]:code.ops) {
        if (choices && (op.non_branch_entry || op.remote_label || unknown_effect(op.ins))) choices=false;
        if (!sysv && !go) input_slots.observe(op);
        if (show_checks && (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP ||
            (op.ins.operand_count_visible==2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)))
            integer_uses.observe(image,code,ip,op);
        if (show_stores) {
            const auto kind=op.ins.meta.category;
            const bool branch=kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR;
            if ((fallthrough!=Missing && fallthrough!=ip) || (branch && !op.destination))
                show_stores=false;
            fallthrough=falls(image,op) ? ip+op.ins.length : Missing;
        }
        // The stack check can only retry with the validated input spills.
        // All other backward edges still use the usual loop analysis.
        if (retry && ip==code.ops.rbegin()->first) continue;
        if (op.destination && op.direct && op.ins.meta.category!=ZYDIS_CATEGORY_CALL) ++forward[*op.direct].expected;
        else if (!op.direct && op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)
            indirect_edges(code,ip,[&](U32 dest){++forward[dest].expected;},true);
        if (track_results && (unknown_effect(op.ins) ||
            (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.destination))) track_results=false;
        if (project_bases && (unknown_effect(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
            op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR))
            project_bases=false;
    }
    if (fallthrough!=Missing) show_stores=false;
    auto order=initial || listing || retry ? std::vector<Iter>{} : forward_order(image,code,entry,forward);
    // An acyclic graph can still contain backwards jumps to shared code.
    if (!order.empty()) loop=nullptr;
    else if (!listing && code.back_edge) choices=false;
    JoinedBases joined;
    auto *bases=choices ? &joined : nullptr;
    const bool select_fields=extra && !replay && !listing &&
        (extra->debug || (!code.inferred && extra->homes) || choices);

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
    std::vector<ArrayWalk> local_walks;
    auto &walks=loop ? loop->walks : local_walks;
    if (!initial && !listing && !go && code.back_edge && order.empty()) walks=array_walks(image,code);
    for (const auto &walk:walks) {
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
    // Keep straight-line copies cheap. After a join, use a separate
    // bounded proof for exact input spills rather than trusting one arm.
    SavedPointers saved;
    InputSpills spills;
    // One loaded object can be delegated by an otherwise trivial wrapper.
    // Save register provenance only. Discovery runs for fields queries.
    struct Handoff { U32 ip,target; unsigned input,prior_fields; Pointer value; };
    Handoff child_call{};
    WinObjectTransfers objects;
    WinStackTransfers stack_transfers;
    WinReturnedObjects getters;
    unsigned getter_calls=16;
    bool wrapper=!go && !via && !code.inferred && code.ops.size()<=48 && !code.back_edge &&
                 code.partial.empty() && code.jumps.empty() && code.switches.empty();
    bool frame=false,tried_anchor=false;
    unsigned call_budget=64,stack_call_budget=16,transfer_limit=8;
    std::optional<State> fixed;
    const bool split=!go && image.is_elf() && (code.ops.begin()->first!=entry ||
        (code.bound && code.ops.rbegin()->first>=*code.bound));
    LoopInputs local_graph;
    auto &loops=loop ? loop->graph : local_graph;
    std::vector<U32> local_labels;
    auto &labels=loop ? loop->labels : local_labels;
    if (!initial && (loop || (split && code.back_edge && order.empty()))) {
        labels.reserve(forward.size());
        for (const auto &e:forward) labels.push_back(e.first);
    }
    if (listing) {
        listing->order.clear();
        loops.prepare(image,code,entry,listing->source.labels,state,order,initial,listing);
        if (!loops.active()) return;
    } else if (initial || split) {
        loops.prepare(image,code,entry,labels,state,order,initial);
        if (!loops.active()) {
            if (initial) return;
            loop=nullptr;
        }
    }
    if (order.empty() && code.ops.begin()->first!=entry && code.ops.contains(entry)) {
        // A split loop has no topological order. Seed the real entry with
        // the external input, then prove invariants over the entire graph.
        // Walking addresses from the first cold block with live arguments
        // would invent origins there and lose them at the actual entry.
        auto &root=forward[entry];
        ++root.expected;
        arrive(root,state);
        fixed.emplace(stable_inputs(image,code,entry,code.ops.begin()->first,nullptr,forward,paths));
        state={};
        next.reset();
    }
    auto cursor=code.ops.begin();
    const auto count=listing ? listing->order.size() : order.empty() ? code.ops.size() : order.size();
    for (std::size_t n=0;n<count;++n) {
        const auto current=listing ? listing->cached[listing->order[n]] : order.empty() ? cursor++ : order[n];
        const auto ip=listing ? listing->source.ops[listing->order[n]].ip : current->first;
        if (loops.active()) {
            const bool start=n==loops.next_block();
            const bool target=loops.enter(n,state,bases);
            if (next!=ip || target) {
                saved.clear();
                frame=false;
            }
            // No typed or cross-block spill recovery is available in this
            // view. Without a live input the rest of this block cannot
            // create one. A first pass may still supply a loop argument.
            if (listing && start && saved.empty() && std::ranges::none_of(state,&Pointer::tracked)) {
                if (loop && !initial) loop->unresolved=true;
                n=loops.next_block()-1;
                next.reset();
                continue;
            }
        } else if (!order.empty() && next && *next!=ip) {
            // A physical fall-through was deferred until its other input
            // arrived. Save it as one more predecessor of that join.
            if (auto dest=forward.find(*next);dest!=forward.end()) {
                ++dest->second.expected;
                arrive(dest->second,state,bases);
            }
            next.reset();
        }
        auto *at=listing ? listing->at(listing->order[n]).op : &current->second;
        if (!at) return;
        auto &op=*at;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (auto found=loops.active() ? forward.end() : forward.find(ip);found!=forward.end()) {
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
                    if (returned(path)) continue;
                    array.path=static_cast<unsigned>(paths.size());
                    paths.push_back({path.address()+"[i*"+std::to_string(array.stride)+"]",
                                     element_record(path,array.index,array.stride),path.parent,path.depth,
                                     false,false,0,path.layout,path.entry_slot,path.result});
                }
            }
            saved.clear();
            frame=false;
            if (edge.arrivals!=edge.expected) {
                if (!fixed && order.empty() && code.ops.begin()->first==entry) {
                    fixed.emplace(stable_inputs(image,code,entry,ip,next==ip ? &state : nullptr,forward,paths));
                    if (untyped_body && !edge.changed && next==ip && edge.expected==1 && !edge.arrivals)
                        cas=retry_write(image,code,ip,state);
                }
                unsigned candidates=0,stack_inputs=0;
                if (next==ip && !edge.arrivals)
                    for (unsigned i=0;i<state.size();++i) if (state[i].path)
                        (paths[state[i].path].entry_slot ? stack_inputs : candidates)|=1u<<i;
                auto live=candidates ? invariant_registers(image,code,ip,edge.expected,candidates) : 0;
                if (stack_inputs) live|=invariant_registers(image,code,ip,edge.expected,stack_inputs);
                for (unsigned i=0;i<state.size();++i) if (!(live&(1u<<i))) {
                    const bool intact=fixed && edge.changed && !(edge.changed&(1u<<i));
                    state[i]=intact ? (*fixed)[i] : Pointer{};
                }
            } else if (next==ip) merge(state,edge.state,bases);
            else state=edge.state;
            forward.erase(found);
        } else if (!loops.active() && next!=ip) {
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
        const bool select=pointer_select(op);
        const auto stack_slot=[&](const ZydisDecodedOperand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_MEMORY && ins.address_width==64 && v.mem.segment==ZYDIS_REGISTER_SS &&
                   v.mem.index==ZYDIS_REGISTER_NONE && (v.mem.base==ZYDIS_REGISTER_RSP ||
                   (frame && v.mem.base==ZYDIS_REGISTER_RBP));
        };
        if ((m==ZYDIS_MNEMONIC_MOV || select) && ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            slot(op.ops[0].reg.value)<16 && op.ops[1].size==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto &mem=op.ops[1].mem;
            const bool direct=frame_slot(op.ops[1],ins.address_width);
            const bool follow=!go && op.ops[0].reg.value!=ZYDIS_REGISTER_RSP;
            if (direct) {
                auto it=saved.find({mem.base,mem.disp.value});
                if (it!=saved.end()) loaded=it->second;
                else if (follow) loaded=spills.reload(image,code,entry,ip,mem.base,mem.disp.value);
            }
            if (follow && !loaded.path && !sysv && (direct || input_slots.candidate(op.ops[1])))
                loaded=input_slots.reload(image,entry,code,ip,op.ops[1],initial ? &loops : nullptr,paths);
        }
        if (entry_slot_reg<16 && (op.non_branch_entry || op.remote_label ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || unknown_effect(ins))) entry_slot_reg=16;
        if (slot_prefix && order.empty() && !loops.active()) {
            slot_prefix=ip==entry || (!op.incoming && !op.non_branch_entry && !op.remote_label);
            const bool move=slot_prefix && m==ZYDIS_MNEMONIC_MOV && ins.address_width==64 &&
                ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op.ops[0].size==64 && slot(op.ops[0].reg.value)<16 &&
                op.ops[0].reg.value!=ZYDIS_REGISTER_RSP;
            if (move && frame_slot(op.ops[1],64) && op.ops[1].size==64 &&
                op.ops[1].mem.base==ZYDIS_REGISTER_RSP && op.ops[1].mem.disp.value>=8 &&
                op.ops[1].mem.disp.value%8==0 && !loaded.path) {
                entry_slot_disp=op.ops[1].mem.disp.value;
                entry_slot_reg=slot(op.ops[0].reg.value);
                entry_slot_load=ip;
                slot_prefix=false;
            } else slot_prefix=slot_prefix && (m==ZYDIS_MNEMONIC_ENDBR64 || m==ZYDIS_MNEMONIC_NOP ||
                (move && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER));
        }
        if (ins.address_width==64 && !address_hint(ins) && !bit_string_index(ins,op.ops))
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || stack_slot(v) ||
                (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) continue;
            const auto base=slot(v.mem.base);
            if (base>=16) continue;
            auto ptr=state[base];
            if (base==entry_slot_reg && !ptr.tracked()) {
                // Only a write on an exclusively entered, non-null arm.
                if (!i && v.size==32 &&
                    v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.index==ZYDIS_REGISTER_NONE &&
                    !v.mem.disp.value && m==ZYDIS_MNEMONIC_MOV && v.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                    slot_writes.size()<4 && !loops.active()) {
                    auto step=current;
                    for (unsigned fuel=0;fuel<4 && step!=code.ops.begin();++fuel) {
                        if (step->second.incoming || step->second.non_branch_entry || step->second.remote_label) break;
                        const auto prior=std::prev(step);
                        const auto &branch=prior->second;
                        if (prior->first+branch.ins.length!=step->first) break;
                        if (branch.ins.mnemonic==ZYDIS_MNEMONIC_JZ && branch.direct &&
                            std::uint64_t(*branch.direct)>=std::uint64_t(ip)+ins.length &&
                            *branch.direct<*code.bound && prior!=code.ops.begin()) {
                            const auto test=std::prev(prior);
                            const auto &t=test->second;
                            if (!branch.incoming && !branch.non_branch_entry && !branch.remote_label &&
                                test->first+t.ins.length==prior->first &&
                                t.ins.operand_count_visible==2 && t.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                                t.ops[0].size==64 && t.ops[0].reg.value==v.mem.base &&
                                ((t.ins.mnemonic==ZYDIS_MNEMONIC_TEST &&
                                  t.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && t.ops[1].reg.value==v.mem.base) ||
                                 (t.ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
                                  t.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !t.ops[1].imm.value.u)))
                                slot_writes.push_back({ip,"*[entry_rsp+0x"+hex_rva(entry_slot_disp)+"]+0x0 write32 if non-null; load@+"+
                                    hex_rva(entry_slot_load)+"; guard@+"+hex_rva(prior->first)});
                            break;
                        }
                        if (branch.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || branch.ins.operand_count_visible!=2 ||
                            branch.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                            slot(branch.ops[0].reg.value)==base) break;
                        step=prior;
                    }
                }
            }
            if (ptr.path && !paths[ptr.path].addressable()) ptr={};
            // Only revisit functions with an unbound memory base.
            // A proven array already accounts for every iteration.
            if (loop && !initial && !ptr.path && !ptr.joined && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                !elements.contains(ip) && v.size && v.size<=512 && v.size%8==0)
                loop->unresolved=true;
            auto origin=ptr.path;
            auto displacement_bytes=v.mem.disp.value;
            if (ptr.joined && (v.mem.base==ZYDIS_REGISTER_RSP ||
                (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX && ins.avx.mask.reg>=ZYDIS_REGISTER_K1 &&
                 ins.avx.mask.reg<=ZYDIS_REGISTER_K7))) continue;
            if (auto a=elements.find(ip);a!=elements.end() && a->second!=Missing) {
                origin=0;
                const auto &array=arrays[a->second];
                if (array.base!=v.mem.base || array.index!=v.mem.index) continue;
                if (array.index==ZYDIS_REGISTER_NONE &&
                    (v.mem.disp.value<0 || v.mem.disp.value+std::int64_t(v.size/8)>array.stride)) continue;
                ptr={array.path};
            } else if (v.mem.index!=ZYDIS_REGISTER_NONE) {
                const auto index_slot=slot(v.mem.index);
                if (index_slot>=16 || v.mem.index==v.mem.base) continue;
                const bool local_index=extra && !listing && !replay && untyped_body && !ptr.joined && !op.fixed_index;
                const bool qualify=local_index && m!=ZYDIS_MNEMONIC_LEA && v.mem.type==ZYDIS_MEMOP_TYPE_MEM;
                if (!ptr.tracked()) {
                    if (!qualify || a!=elements.end()) continue;
                    if (auto line=indexed_object(image,code,current,v,state[index_slot],paths,fields))
                        output.push_back(std::move(*line));
                    continue;
                }
                const bool computed=local_index && m==ZYDIS_MNEMONIC_LEA && extra->address_budget && a==elements.end() &&
                    v.mem.type==ZYDIS_MEMOP_TYPE_AGEN && i==1 && !op.non_branch_entry && !op.remote_label &&
                    op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64 &&
                    slot(op.ops[0].reg.value)<16 && op.ops[0].reg.value!=ZYDIS_REGISTER_RSP;
                FieldOffsets options;
                // Explain can already have checked this index. Its cached
                // singleton flag does not carry an interval or bit mask.
                if (qualify || computed) options=resolve_field_index(image,code,current,ptr.offset);
                else if (!listing && !op.index_checked && code.ops.begin()->first==entry)
                    resolve_index(image,code,current);
                if (op.fixed_index) displacement_bytes=op.index_displacement;
                else {
                    if (computed) {
                        extra->indexed_address(image,code,current,ptr,options,elements,paths,fields);
                        continue;
                    }
                    // A dynamic scale is not a record size. Keep separate sites.
                    if (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || m==ZYDIS_MNEMONIC_LEA) continue;
                    const auto &path=paths[ptr.path];
                    if (returned(path)) continue;
                    std::string index=ZydisRegisterGetString(v.mem.index);
                    if (v.mem.scale>1) index+="*"+std::to_string(v.mem.scale);
                    if (ptr.joined) {
                        if (!state[slot(v.mem.index)].joined)
                            extra->shared(image,code,current,ip,joined,ptr,ptr.offset+displacement_bytes,
                                          v,"["+index+"]",paths);
                        continue;
                    }
                    ptr.path=static_cast<unsigned>(paths.size());
                    paths.push_back({path.address()+"["+index+"]",{},path.parent,path.depth,false,false,0,nullptr,
                                     path.entry_slot,path.result});
                    if (options.count) bounds.emplace(ptr.path,options);
                }
            }
            if (!ptr.tracked()) continue;
            const auto offset=ptr.offset+displacement_bytes;
            if (offset<INT32_MIN || offset>INT32_MAX) continue;
            if (ptr.joined) {
                if (m==ZYDIS_MNEMONIC_LEA && i==1 && op.ops[0].size==64)
                    loaded={0,offset,0,ptr.joined};
                else extra->shared(image,code,current,ip,joined,ptr,offset,v,{},paths);
                continue;
            }
            if (m==ZYDIS_MNEMONIC_LEA && i==1 && op.ops[0].size==64) {
                loaded={ptr.path,offset,ptr.load};
                // LEA names a location, never a load. Leave the propagated
                // pointer (including its byte displacement) untouched.
                const auto &path=paths[ptr.path];
                if (via || !fn || source.empty() || image.project || op.names || offset<=0 ||
                    ptr.offset || ptr.load || !path.root || path.input_bits!=64 || path.record.empty() ||
                    v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN) continue;
                const auto layout=records.find(path.record);
                if (layout==records.end()) continue;
                const auto at=layout->second.find(static_cast<U32>(offset));
                if (at==layout->second.end()) continue;
                const auto &field=at->second;
                // A dotted leaf alone is not evidence that its enclosing
                // object starts here. Use the exact debug layout instead.
                const auto n=field.address_length;
                if (!n || (n==field.name.size() && (field.reference() || field.array_count))) continue;
                auto &names=code.operand_names[ip];
                names.inputs[1]="&"+path.select(field.name.substr(0,n));
                op.names=&names;
                continue;
            }
            if (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || !v.size || v.size>512 || v.size%8) continue;
            const bool reads=v.actions&ZYDIS_OPERAND_ACTION_MASK_READ;
            const bool writes=v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
            if (!reads && !writes) continue;
            if (!i && writes && paths[ptr.path].root && !ptr.load && !ptr.offset && offset>=0 &&
                v.mem.base!=ZYDIS_REGISTER_RBP && v.mem.base!=ZYDIS_REGISTER_RSP &&
                v.mem.index==ZYDIS_REGISTER_NONE && !spills.stores.empty() && spills.input_writes.size()<256)
                spills.input_writes.push_back(ip);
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
                        const auto src=forwarded(alias.argument);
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
            const bool result=returned(path);
            if (result && (!named || ptr.offset)) continue;
            if (path.parent!=Missing) fields[path.parent].pointer=true;
            auto [pos,added]=locations.emplace(std::tuple{ptr.path,offset,unsigned(v.size)},static_cast<unsigned>(fields.size()));
            if (added) {
                fields.push_back({ip,ptr.path,v.size,offset,named ? named->name : ""});
                // Observing another physical stack input must neither
                // suppress old register transfers nor enable new ones.
                if (!result && !path.entry_slot && !path.result) ++input_fields;
            }
            auto &field=fields[pos->second];
            // Only the dedicated per-instruction live-index path above:
            // origin is cleared for recognized arrays. Do not qualify a
            // fixed-offset aggregate or identify two printed indices.
            if (added && !via && !go && !named && !i && m==ZYDIS_MNEMONIC_VPCOMPRESSQ &&
                origin && origin<=inputs.size() && paths[origin].root && !ptr.load &&
                v.mem.index!=ZYDIS_REGISTER_NONE && ptr.path>inputs.size() &&
                ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX && ins.operand_count_visible==3 &&
                ins.avx.vector_length==512 && v.size==512 && v.element_size==64 && v.element_count==8 &&
                v.actions==ZYDIS_OPERAND_ACTION_CONDWRITE && ins.avx.mask.mode==ZYDIS_MASK_MODE_MERGING &&
                ins.avx.mask.reg>=ZYDIS_REGISTER_K1 && ins.avx.mask.reg<=ZYDIS_REGISTER_K7 &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==ins.avx.mask.reg &&
                op.ops[2].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[2].size==512)
                field.compress_mask=ins.avx.mask.reg;
            field.storage=named && named->storage();
            // This label belongs only to the explicit fields view. Keep
            // expression, pointer, and operand naming tied to storage.
            if (added && field.storage && named->union_id && v.size<=64) {
                const auto id=named->union_id;
                const auto key=std::tuple{id,named->bits,within,unsigned(v.size)};
                auto it=alternatives.find(key);
                if (it==alternatives.end() && alternatives.size()<16) {
                    std::string names;
                    if ((id&PdbTypes::union_tag) && image.pdb)
                        names=image.pdb->alternatives(static_cast<U32>(id),named->bits/8,within,v.size);
                    else if (image.debug)
                        names=image.debug->alternatives(id,within,v.size);
                    it=alternatives.emplace(key,std::move(names)).first;
                }
                if (it!=alternatives.end()) field.choices=it->second;
            }
            if (added && named && named->array_count) field.label+=named->subscript(within);
            else if (added && within) field.label+="["+displacement(within)+"]";
            const bool direct_input=path.root && (ptr.path<=inputs.size() || path.entry_slot);
            if (!replay && !via && !go && !named && direct_input && v.size>=128)
                masked.add(pos->second,ip,op,i);
            field.ip=std::min(field.ip,ip);
            field.read+=reads;
            field.write+=writes;
            if (reads) {
                field.first_read=std::min(field.first_read,ip);
                if (!named) {
                    if (show_checks && v.mem.index==ZYDIS_REGISTER_NONE && (path.root || path.parent!=Missing))
                        integer_uses.record(pos->second,ip,op,i);
                    const bool direct=!via && direct_input;
                    const bool numeric=direct || (!go && !fn && !image.project && source.empty() &&
                        v.mem.index==ZYDIS_REGISTER_NONE && (path.root || path.parent!=Missing));
                    const bool scalar=numeric && i && (v.size==32 || v.size==64) && m!=ZYDIS_MNEMONIC_MOV &&
                        scalar_read(image,ip,op,current,code.ops.end(),!listing,v.size,field.uses);
                    // MOVSX, MOVZX and a mask encoded at this access
                    // describe these bytes even on a nested object or
                    // through an already translated helper input.
                    if (!scalar && (direct || (numeric && show_checks))) field.uses.observe(ip,op,i);
                    else if (!scalar && numeric) field.uses.other=std::min(field.uses.other,ip);
                }
            }
            if (writes) {
                field.first_write=std::min(field.first_write,ip);
                // Reuse exact input identities at the store, including
                // register joins or stack reloads established by the CFG.
                if (show_values && !i && m==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    slot(op.ops[1].reg.value)<16 && WinFieldWrite::low(op.ops[1].reg.value)) {
                    const auto value=state[slot(op.ops[1].reg.value)];
                    if (value.path && !value.offset && !value.load && paths[value.path].root &&
                        (value.path<=inputs.size() || paths[value.path].entry_slot))
                        field.stored_input=value.path;
                }
                if (show_stores && !i && !named && direct_input &&
                    !ptr.load && !ptr.offset && v.mem.base!=ZYDIS_REGISTER_RBP && v.mem.base!=ZYDIS_REGISTER_RSP)
                    stores.add(pos->second,ip,op);
            }
            // A live local can name the register itself and takes
            // precedence over a field spelled through a raw register.
            const bool local_result=result && std::ranges::any_of(debug_locals.registers,[&](const auto &r) {
                if (r.name.empty() || r.reg!=ZydisRegisterGetString(v.mem.base) ||
                    r.begin>ip || ip+ins.length>r.end) return false;
                const auto layout=debug_locals.pointees.find(r.type);
                if (layout==debug_locals.pointees.end()) return false;
                // A live local can have no nameable field at this byte
                // (notably opaque union storage). Keep the typed fallback.
                return std::ranges::any_of(layout->second,[&](const auto &f) {
                    return f.offset<offset+v.size/8 && offset<std::int64_t(f.offset)+f.bytes;
                });
            });
            if (named && !local_result && (path.root || !ptr.offset)) {
                const auto expr=path.root ? path.select(named->name) :
                    std::string(ZydisRegisterGetString(v.mem.base))+"->"+named->name;
                auto &names=code.operand_names[ip];
                if (named->floating() && named->bits==v.size) {
                    names.floating_bits=static_cast<std::uint8_t>(v.size);
                    names.field=expr;
                    if (named->array_count) names.field+=named->subscript(within);
                } else names.field=named->access(expr,v.size,within);
                if (named->bits==8 && v.size==8 && !named->storage() && reads)
                    names.byte=named->type=="bool" ? ByteStorage::Boolean :
                               named->type=="u8" ? ByteStorage::Unsigned :
                               named->type=="i8" ? ByteStorage::Signed : ByteStorage::Character;
                op.names=&names;
            } else if (!named && origin<=inputs.size() && (pointer_bases&(1u<<origin)) &&
                       !ptr.offset && !ptr.load && i<2 && v.size<=64 && pointer_use(m)) {
                // Supply only the proven base. The fields view has its own
                // path for indexed accesses. value() keeps the live index,
                // scale, byte displacement and physical access width.
                if (track_results)
                    name_base(current,i,paths[origin],!offset && v.mem.index==ZYDIS_REGISTER_NONE);
                else if (project_bases && path.root && v.mem.index==ZYDIS_REGISTER_NONE) {
                    field.project_store|=writes;
                    updates.push_back({current,i,pos->second});
                }
            }
            // CMOV reads the address now. Its selected value is conditional
            // and distinct from any earlier observation of the same field.
            if ((m==ZYDIS_MNEMONIC_MOV || (select && select_fields)) &&
                i==1 && v.size==64 && path.depth<4 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64) {
                auto [child,fresh]=children.emplace(pos->second,static_cast<unsigned>(paths.size()));
                if (fresh) {
                    auto text=named ? named->access(path.select(named->name),v.size,within) :
                        "*("+path.address()+displacement(offset)+")";
                    paths.push_back({std::move(text),named ? named->record() : View{},pos->second,path.depth+1,
                                     false,false,0,path.layout,path.entry_slot,path.result});
                }
                loaded={child->second,0,ip};
            }
        }

        if (wrapper) {
            const auto kind=ins.meta.category;
            if (unknown_effect(ins)) wrapper=false;
            if (kind==ZYDIS_CATEGORY_CALL || (!op.destination &&
                (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR))) {
                const auto branch=ins.meta.branch_type;
                if (child_call.input || !op.direct || op.destination || op.no_return ||
                    (m!=ZYDIS_MNEMONIC_CALL && m!=ZYDIS_MNEMONIC_JMP) || ins.operand_width!=64 ||
                    !ins.raw.imm[0].is_relative ||
                    (branch!=ZYDIS_BRANCH_TYPE_NEAR && branch!=ZYDIS_BRANCH_TYPE_SHORT)) wrapper=false;
                if (wrapper) for (unsigned i=0;i<inputs.size();++i) {
                    const auto value=state[slot(inputs[i])];
                    if (!value.path || !value.load || paths[value.path].entry_slot || paths[value.path].result) continue;
                    if (child_call.input) { wrapper=false; break; }
                    child_call={ip,*op.direct,i+1,input_fields,value};
                }
                if (!child_call.input) wrapper=false;
            }
        }
        if (m==ZYDIS_MNEMONIC_CALL && op.direct) {
            if (const auto copied=arms.copies(ip)) {
                FieldCall call{entry,ip,*op.direct};
                bool any=false;
                for (unsigned i=0;i<inputs.size();++i) {
                    if (!(copied&(1u<<slot(inputs[i])))) continue;
                    const auto arg=state[slot(inputs[i])];
                    if (!arg.path || arg.path>inputs.size() || arg.load || arg.offset) continue;
                    call.inputs[i]={arg.path,0};
                    any=true;
                }
                if (any) {
                    if (branch_call) ambiguous_call=true;
                    else branch_call=std::move(call);
                }
            }
        }
        if (untyped_body && !sysv && !replay && op.direct && !op.destination && !op.no_return &&
            ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.raw.imm[0].is_relative &&
            (m==ZYDIS_MNEMONIC_CALL || m==ZYDIS_MNEMONIC_JMP)) {
            objects.observe(current,state,paths);
            if (!listing) stack_transfers.observe(current,state,saved,paths);
        }
        // Wrappers often pass a pointer on without touching it. Save just
        // the live input registers at a direct transfer. Discovery of the
        // callee is deferred to an explicit fields query. Return-object
        // accesses in the caller say nothing about the forwarded inputs.
        if (!replay && !go && !via && (!input_fields || input_slots.recovered()) &&
            (code.partial.empty() || code.switch_edges_closed) &&
            op.direct && !op.destination &&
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
                } else {
                    // Keep the fast path free of metadata lookups. Only a
                    // bounded primary Win64 caller can supply more sites.
                    if (code.field_calls.size()==8 && !code.field_limit && !sysv && code.bound) {
                        const auto owner=image.runtime_piece(entry);
                        if (owner && owner->win64_unwind && owner->entry==entry && owner->entry_end==*code.bound)
                            transfer_limit=32;
                    }
                    if (code.field_calls.size()<transfer_limit) code.field_calls.push_back(call);
                    else code.field_limit=true;
                }
            }
        }
        if (m==ZYDIS_MNEMONIC_CALL) {
            if (go || (op.direct && image.go_code(*op.direct))) {
                state={};
                saved.clear();
                frame=false;
                if (op.no_return) next.reset();
                continue;
            }
            // Save only intact entry arguments, never a derived address or
            // a sampled field. The call renderer checks the slot width.
            if (!via && fn && op.direct && !op.destination && code.known_calls.size()<64) {
                for (unsigned i=0;i<inputs.size();++i) {
                    const auto arg=state[slot(inputs[i])];
                    if (!arg.path || arg.path>inputs.size() || arg.offset || arg.load ||
                        !paths[arg.path].root || !paths[arg.path].input_bits) continue;
                    auto &site=code.known_calls[ip];
                    site.caller=entry;
                    site.forwarded[i]=static_cast<std::uint8_t>(arg.path);
                }
            }
            const auto result=untyped_body && !code.automatic_types && !sysv && !listing && !replay ?
                getters.resolve(image,entry,code,current,state,saved,paths,fields,children) : Pointer{};
            saved.clear();
            for (unsigned i=0;i<state.size();++i) {
                if (state[i].joined) state[i]={};
                auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+i);
                if (!state[i].path || nonvolatile_gpr(reg,sysv)) continue;
                const auto &base=paths[state[i].path];
                auto &budget=base.result ? getter_calls : base.entry_slot ? stack_call_budget : call_budget;
                if (op.direct && budget) {
                    --budget;
                    if (direct_call_preserves(image,ip,ins,reg)) continue;
                }
                state[i]={};
            }
            if (result.path) state[0]=result;
            // A fresh return is independent of the caller's parameters.
            // Use the exact callee layout even if a different translation
            // unit defines another record with the same spelling.
            if (!via && op.direct) {
                if (const auto *callee=find(*op.direct);callee && !callee->result.record().empty()) {
                    state[0]={static_cast<unsigned>(paths.size()),0,ip};
                    paths.push_back({"rax@"+hex_rva(ip),callee->result.record()});
                } else if (track_results && !op.destination && !op.no_return && !state[0].path &&
                           ins.operand_width==64 && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
                           ins.raw.imm[0].is_relative &&
                           (*op.direct<entry || *op.direct>=*code.bound) &&
                           (results.size()<8 || results.contains(*op.direct)) &&
                           return_use(std::next(current),code.ops.end())) {
                    auto [it,fresh]=results.try_emplace(*op.direct);
                    if (fresh) it->second=call_result_layout(image,*op.direct);
                    if (const auto *layout=it->second.get()) {
                        const auto *target=layout->find(*op.direct);
                        const auto record=target ? target->result.record() : View{};
                        if (!record.empty() && layout->records.contains(record)) {
                            state[0]={static_cast<unsigned>(paths.size()),0,ip};
                            paths.push_back({"rax@"+hex_rva(ip),record,Missing,0,false,false,0,layout});
                        }
                    }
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
            else if (select) {
                const auto yes=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? state[slot(src.reg.value)] : loaded;
                const auto no=state[slot(op.ops[0].reg.value)];
                // Independent executions of one load in a loop can still
                // produce different pointers even at the same static site.
                if (yes==no && (!yes.load || !(listing ? listing->may_loop : code.back_edge) ||
                    (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==op.ops[0].reg.value))) moved=yes;
                else if (yes!=no && select_fields && code.ops.begin()->first==entry) {
                    extra->selected(image,code,current,yes,no,paths,bases);
                    if (bases) moved=bases->combine(yes,no,ip,m);
                }
            }
            else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                moved=state[slot(op.ops[0].reg.value)];
                const auto distance=static_cast<std::int32_t>(src.imm.value.u);
                moved.offset+=m==ZYDIS_MNEMONIC_ADD ? std::int64_t(distance) : -std::int64_t(distance);
                if (moved.offset<INT32_MIN || moved.offset>INT32_MAX) moved={};
            }
        }
        // Inspect implicit writes as well. For example CDQ overwrites RDX
        // without mentioning it among the visible operands.
        const bool ordinary_writes=!saved.empty() || std::ranges::any_of(state,&Pointer::tracked);
        if (!ordinary_writes && entry_slot_reg<16 && ip!=entry_slot_load) {
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto operands=data_operands(image,ip,op,args);
            if (!operands.data() || std::ranges::any_of(operands,[&](const auto &v) {
                return v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                       slot(v.reg.value)==entry_slot_reg;
            })) entry_slot_reg=16;
        }
        if (ordinary_writes) {
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto operands=data_operands(image,ip,op,args);
            if (!operands.data()) {
                entry_slot_reg=16;
                wrapper=false;
                state={};
                moved={};
                saved.clear();
                frame=false;
            } else for (unsigned i=0;i<operands.size();++i) {
                const auto &v=operands[i];
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(v.reg.value)<16) {
                    const auto r=slot(v.reg.value);
                    if (ip!=entry_slot_load && r==entry_slot_reg) entry_slot_reg=16;
                    state[r]={};
                    if (r==slot(ZYDIS_REGISTER_RBP) || r==slot(ZYDIS_REGISTER_RSP)) {
                        saved.clear();
                        if (r==slot(ZYDIS_REGISTER_RBP)) {
                            frame=m==ZYDIS_MNEMONIC_MOV && v.reg.value==ZYDIS_REGISTER_RBP &&
                                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==ZYDIS_REGISTER_RSP;
                            // Clang Win64 also establishes a frame inside a
                            // fixed allocation. Only local, call-free functions
                            // with no escape of either stack base qualify.
                            if (!via && !go && !sysv && m==ZYDIS_MNEMONIC_LEA && !spills.area && !tried_anchor &&
                                code.ops.size()<=8192 && code.ops.begin()->first==entry && code.partial.empty()) {
                                tried_anchor=true;
                                const auto area=LocalArea::find(image,code,entry,ip);
                                if (area.anchor==ip) {
                                    spills.area=area;
                                    frame=true;
                                }
                            }
                        }
                    }
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    const auto adjusted=untyped_body && !sysv && !listing && !replay ?
                        input_slots.local_write(image,entry,code,ip,v) : std::optional<std::int64_t>{};
                    if ((!adjusted && !stack_slot(v)) || !v.size || v.size%8 || bit_string_index(ins,op.ops)) {
                        wrapper=false;
                        saved.clear();
                        continue;
                    }
                    const auto offset=adjusted.value_or(v.mem.disp.value);
                    const auto base=adjusted ? ZYDIS_REGISTER_RSP : v.mem.base;
                    if (!saved.empty() && saved.begin()->first.first!=base) saved.clear();
                    const auto first=saved.lower_bound({base,offset-7});
                    saved.erase(first,saved.lower_bound({base,offset+v.size/8}));
                    if (!i && m==ZYDIS_MNEMONIC_MOV && v.size==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        slot(op.ops[1].reg.value)<16 && saved.size()<64 &&
                        (v.mem.base!=ZYDIS_REGISTER_RBP || !spills.area || spills.area->anchor==Missing ||
                         spills.area->contains(v.mem.base,offset))) {
                        const auto ptr=state[slot(op.ops[1].reg.value)];
                        if (ptr.path) saved[{base,offset}]=ptr;
                        const auto &path=paths[ptr.path];
                        const bool eligible=(path.root && (!ptr.load || path.result)) ||
                            (ptr.load && path.parent!=Missing && paths[fields[path.parent].path].root);
                        if (!adjusted && ptr.path && eligible && path.addressable() && spills.stores.size()<64)
                            spills.stores.push_back({ip,v.mem.base,offset,ptr});
                    }
                }
            }
        } else if (wrapper) {
            // After a call the last tracked register can be gone. Reject
            // non-stack stores without changing ordinary frame tracking.
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto values=data_operands(image,ip,op,args);
            if (!values.data() || std::ranges::any_of(values,[&](const auto &v) {
                return v.type==ZYDIS_OPERAND_TYPE_MEMORY && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                       !stack_slot(v);
            })) wrapper=false;
        }
        if (assign && moved.tracked()) state[slot(op.ops[0].reg.value)]=moved;
        const auto kind=ins.meta.category;
        if (!loops.active() && (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
            op.direct && (*op.direct>ip || !order.empty()) && op.destination) {
            arrive(forward[*op.direct],state,bases);
        } else if (!loops.active() && kind==ZYDIS_CATEGORY_UNCOND_BR && !op.direct) {
            indirect_edges(code,ip,[&](U32 dest) {
                if (dest>ip || !order.empty()) arrive(forward.at(dest),state,bases);
            });
        }
        if (!falls(image,op)) next.reset();
    }

    if (listing) listing->complete=true;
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
    // Partial project layouts can still identify a direct update. Use
    // the same (root, offset, width) key for its reads and stores. Leave
    // read-only, overlapping and nested accesses to the usual renderer.
    for (const auto &site:updates) {
        const auto &field=fields[site.field];
        if (field.project_store && !field.overlap && !field.pointer)
            name_base(site.op,site.operand,paths[field.path],!field.delta);
    }
    if (extra && extra->homes && !replay) extra->retry_homes=input_slots.may_use_home();
    // Reinsert stand-alone address observations in instruction order.
    const bool indexed_rows=!replay && !output.empty();
    std::string observed_bits;
    std::unique_ptr<layout_detail::BitWrites> bit_writes;
    unsigned bit_work=4096;
    bool more_bits=false;
    for (unsigned id=0;id<fields.size();++id) {
        auto &field=fields[id];
        const bool retry_site=cas && field.read==1 && !field.write && !field.overlap && !field.pointer &&
            !field.storage && field.label.empty() && field.path<=inputs.size() && paths[field.path].root &&
            field.path==cas->path && field.bits==cas->bits && field.delta==cas->delta && field.first_read<cas->head;
        if (retry_site) {
            field.first_write=cas->ip;
            ++field.write;
            ++field.read;
            field.uses.observe(cas->ip,code.ops.at(cas->ip),0);
        }
        if (loop || (extra && extra->retry_homes)) extra->collect(field,paths[field.path]);
        if (replay) continue;
        const auto &path=paths[field.path];
        auto text=note(field,path);
        if (!path.record.empty() && field.delta>=0 && field.delta<=UINT32_MAX) {
            const auto &layout=path.layout ? *path.layout : *this;
            if (!field.label.empty()) {
                unsigned within=0;
                if (const auto *name=layout.member(path.record,static_cast<U32>(field.delta),field.bits,within);
                    name && !name->enumeration.empty()) text+=" enum "+name->enumeration;
            }
            if (field.bits==64) {
                const auto owner=layout.vtable_owner(path.record,field.delta);
                if (!owner.empty()) text+=" ("+std::string(owner)+" vptr)";
            }
            const auto parts=layout.bit_ranges(path.record,static_cast<U32>(field.delta),field.bits);
            if (!parts.empty()) {
                text+=" bits {"+parts+"}";
                std::string extracted,updates_at;
                if (!via && !listing && path.root && code.automatic_types.get()==this && fn &&
                    !code.fragment && !code.windowed && !code.resume_rva && !code.overlap && code.partial.empty()) {
                    if (field.write==1 && field.bits<=64 && field.path<=inputs.size() && !path.layout &&
                        code.ops.begin()->first==entry) {
                        if (!bit_writes) {
                            std::vector<layout_detail::BitWrites::Input> values;
                            for (const auto &v:fn->parameters) {
                                const bool integer=!v.floating() && !v.storage() && v.record().empty() &&
                                    (v.type.starts_with("u") || v.type.starts_with("i"));
                                values.push_back({v.name,integer ? v.bits : 0u});
                            }
                            bit_writes=std::make_unique<layout_detail::BitWrites>(
                                image,code,inputs,std::move(values),entry);
                        }
                        const auto values=bit_writes->describe(field.first_write,8ull*field.delta,
                            field.bits,layout.bit_fields.find(path.record)->second);
                        if (!values.empty()) {
                            updates_at=" values@+"+hex_rva(field.first_write)+" {"+values+"}";
                            text+=updates_at;
                        }
                    }
                    if (const auto proof=bit_projection(image,code,field,bit_work)) {
                        const auto &ranges=layout.bit_fields.find(path.record)->second;
                        const auto found=ranges.find(8ull*field.delta+proof->first);
                        if (found!=ranges.end() && found->second.width==proof->width &&
                            found->second.signed_value==proof->sign) {
                            extracted=path.select(found->second.name);
                            text+=" extract "+extracted+" @+"+hex_rva(proof->ip);
                            if (proof->returned && code.ops.begin()->first==entry && !code.inferred &&
                                code.bound && code.ops.rbegin()->first+code.ops.rbegin()->second.ins.length==*code.bound &&
                                fn->result.bits==proof->bits && fn->result.type.starts_with(proof->sign ? "i" : "u"))
                                code.automatic_types->bit_result=extracted;
                            extracted+="["+std::to_string(proof->first);
                            if (proof->width>1) extracted+=".."+std::to_string(proof->first+proof->width-1);
                            extracted+="]";
                        }
                    }
                }
                // Multi-field loads and stores must keep their physical
                // widths. Supply a compact legend for those that lack a
                // single exact expression, leaving operand syntax intact.
                if (!via && !more_bits && (field.label.empty() || !updates_at.empty()) &&
                    code.automatic_types.get()==this) {
                    const auto legend=extracted.empty() ? path.address()+displacement(field.delta)+" {"+parts+"}"+updates_at
                                                        : extracted;
                    if (observed_bits.size()+legend.size()>384) more_bits=true;
                    else {
                        if (!observed_bits.empty()) observed_bits+=", ";
                        observed_bits+=legend;
                    }
                }
            }
        }
        if (const auto it=bounds.find(field.path);it!=bounds.end()) append_offsets(text,it->second);
        if (retry_site) text+=" (lock cmpxchg: stores source if equal, old otherwise)";
        if (field.bits>=128) masked.append(text,id,field);
        if (show_stores) stores.append(text,id,field);
        if (show_values) assignments.append(image,entry,code,field,text,paths,fields,via!=nullptr);
        if (show_checks) integer_uses.append(text,id,field);
        output.push_back({field.ip,std::move(text)});
    }
    if (!observed_bits.empty()) {
        auto &description=code.automatic_types->observed_layout;
        description=source+", bitfields "+observed_bits;
        if (more_bits) description+=", ...";
    }
    if (indexed_rows || listing || !order.empty())
        std::stable_sort(output.begin(),output.end(),[primary=image.is_elf() ? entry : 0](const auto &a,const auto &b) {
            return std::pair{a.rva<primary,a.rva}<std::pair{b.rva<primary,b.rva};
        });
    output.insert(output.end(),std::make_move_iterator(slot_writes.begin()),std::make_move_iterator(slot_writes.end()));
    if (replay) return;
    const auto register_transfers=[&] {
        if (output.empty()) return;
        if (!via && !alternatives.empty()) compact_unions(output);
        if (!input_fields) return;
        // A reload can reveal local accesses on either side of a real
        // delegation. Keep that transfer and its site as separate evidence.
        if (!input_slots.recovered()) {
            code.field_calls.clear();
            code.field_limit=false;
        }
        if (!wrapper || !child_call.input || paths[child_call.value.path].depth!=child_call.prior_fields) {
            if (!input_slots.recovered() && branch_call && !ambiguous_call)
                code.field_calls.push_back(std::move(*branch_call));
            else objects.append(image,entry,code,paths,fields,children);
            return;
        }
        const auto ptr=child_call.value;
        const auto &path=paths[ptr.path];
        // Only the loads leading up to the transfer must form this chain.
        // Reading a different field after it returns cannot alter the
        // transferred pointer. Still reject any repeated or overlapping use
        // of a link in the chain, even on the continuation.
        if (!loaded_object(ptr.path,inputs.size(),paths,fields,children)) return;
        auto &call=code.field_calls.emplace_back(entry,child_call.ip,child_call.target);
        call.object=path.text;
        call.record=path.record;
        call.depth=path.depth;
        call.object_input=child_call.input;
        call.inputs[child_call.input-1].offset=static_cast<std::int32_t>(ptr.offset);
    };
    register_transfers();
    stack_transfers.append(image,entry,code,paths,fields,children);
}
} // namespace dfa::native
