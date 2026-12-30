#include "native_project.hpp"
#include "display/native_display.hpp"
#include "native_callsite.hpp"
#include "native_function.hpp"
#include "discovery/layout_evidence.hpp"
#include "native_noreturn.hpp"
#include "native_memory_ssa.hpp"
#include "native_input_ssa.hpp"
#include "native_abi.hpp"
#include "native_abi_inputs.hpp"
#include "native_decode.hpp"
#include "native_bit_writes.hpp"
#include "native_field_index.hpp"
#include "native_field_listing.hpp"
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include <bit>
#include "native_field_writes.hpp"
#include "native_slot_writes.hpp"
#include "native_stack_calls.hpp"
#include "native_stride.hpp"
#include "native_use.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"
#include "native_xref_decode.hpp"
#include <algorithm>
#include <array>
#include <map>
#include <set>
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
    unsigned array_root=0,stride=0;
    bool scale_only=false;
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
    bool input_base(std::span<const Path> paths) const {
        return path && !load && paths[path].root && paths[path].addressable() &&
               !paths[path].entry_slot && !paths[path].result;
    }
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

std::string displacement(std::int64_t value) {
    return (value<0 ? "-0x" : "+0x")+hex_rva(value<0 ? std::uint64_t(0)-value : value);
}
std::string note(const Field &f,const Path &p,bool legacy) {
    std::string text=f.label.empty() ? p.address() : p.select(f.label)+" ";
    text+=legacy ? displacement(f.delta) : f.delta ? display::hex_offset(f.delta) : "+$0";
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

    // Reject incomplete target sets before projecting any field.
    bool complete_indirect(U32 ip) const {
        const auto valid=[&](U32 x) {return std::ranges::binary_search(source.ops,x,{},&FlowInstruction::ip);};
        if (const auto it=source.switches.find(ip);it!=source.switches.end()) {
            if (it->second.possible()) return false;
            bool all=true;
            it->second.each_transfer([&](U32 target,unsigned){all&=valid(target);});
            return all && std::ranges::all_of(it->second.other_local,valid);
        }
        if (const auto it=source.jumps.find(ip);it!=source.jumps.end())
            return std::ranges::all_of(it->second,valid);
        return false;
    }
};

// The ordinary walk needs complete pointers only at pending joins.
// Iteration and listing replays track definition IDs on the same CFG.
// Different loads from the same offset need not return the same pointer.
class FieldInputs {
    using Ids=std::array<unsigned,16>;
    struct Block {
        Iter begin;
        unsigned count=0;
        Ids effect{},input{};
        bool reached=false,queued=true,branch_target=false,cut=false,external=false;
    };
    std::optional<FunctionCFG> partition;
    const FunctionCFG *cfg=nullptr;
    CFGOrder graph;
    std::vector<Block> blocks;
    std::vector<std::pair<U32,U32>> repeats;
    std::vector<Pointer> values;
    std::size_t block=0,after=0;
    FieldListing *listing=nullptr;
    struct Pending { State value{}; unsigned landing=Missing; };
    std::map<unsigned,Pending> pending;
    std::vector<unsigned> changes,multiple;
    unsigned prior=Missing,retry=Missing,seeded=Missing,condition=Missing;

    void count_extra(unsigned id,unsigned n) {
        if (multiple.empty()) multiple.resize(cfg->blocks.size());
        multiple[id]+=n;
    }

    // Tentative transfers can invalidate a join but never supply a value.
    static bool confirmed(const FunctionCode &code,U32 ip) {
        if (const auto it=code.switches.find(ip);it!=code.switches.end())
            return !it->second.possible() || code.switch_edges_closed;
        return code.jumps.contains(ip) && (code.partial.empty() || code.switch_edges_closed);
    }

    void append(unsigned id,Iter it,std::vector<Iter> &order) const {
        const auto &b=cfg->blocks[id];
        for (auto i=b.first;i<=b.last;++i) {
            if (listing) listing->order.push_back(i);
            else order.push_back(it++);
        }
    }

    // Within a cyclic region, verify callee preservation before
    // permitting a pointer to cross into the following iteration.
    bool check_loop_calls(const Image &image,bool dispatch) {
        if (!graph.cyclic) return true;
        std::map<U32,unsigned> preserved;
        unsigned mask=0,probes=384;
        for (unsigned r=0;r<16;++r) {
            const auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+r);
            if (reg!=ZYDIS_REGISTER_RSP && nonvolatile_gpr(reg,image.sysv_abi())) mask|=1u<<r;
        }
        for (auto id:graph.schedule) {
            const auto pos=cfg->blocks[id].last;
            if (!graph.in_loop[id] || cfg->instructions[pos].flow!=Flow::Call) continue;
            auto &b=blocks[id];
            const auto last=listing ? listing->cached[pos] : std::next(b.begin,b.count-1);
            const auto [ip,at]=listing ? listing->at(pos) : FieldListing::Site{last->first,&last->second};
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
        return true;
    }

public:
    bool active() const { return !values.empty(); }
    bool repeats_edge(U32 src,U32 dst) const {
        return std::ranges::binary_search(repeats,std::pair{src,dst});
    }
    std::size_t next_block() const { return after; }

    // A jump from a cold arm to lower addresses need not be a loop.
    // Only schedule by dependencies if every instruction belongs to the
    // primary entry. Straight-line and ordinary forward walks stay lazy.
    std::vector<Iter> arrange(const Image &image,FunctionCode &code,U32 entry,bool stack_retry) {
        if (!code.has_targets && !code.cfg_eh && code.ops.begin()->first==entry &&
            code.switches.empty() && code.jumps.empty() && !code.back_edge) return {};
        const bool aliases=std::ranges::any_of(code.switches,[](const auto &row){return !row.second.other_local.empty();});
        if (aliases || (code.back_edge && (!code.switches.empty() || !code.jumps.empty())) ||
            code.ops.begin()->first!=entry)
            cfg=&partition.emplace(code,image.pe.subsystem,std::span<const U32>{},CFGPartition{entry,{},false,true});
        else cfg=&function_cfg(image,code);
        // Only the verified input spill retry is excluded.
        if (stack_retry) retry=cfg->owner.back();
        if (stack_retry || !code.back_edge || (!code.partial.empty() && !code.switch_edges_closed) ||
            cfg->has_extra_entry(entry)) return {};
        const auto root=cfg->block_at(entry);
        if (root==Missing || cfg->instructions[cfg->blocks[root].first].ip!=entry) return {};
        const auto schedule=cfg->acyclic_order(root);
        if (schedule.empty()) return {};
        std::vector<Iter> order;
        order.reserve(code.ops.size());
        for (auto id:schedule) append(id,code.ops.find(cfg->instructions[cfg->blocks[id].first].ip),order);
        for (auto it:order) if (it->second.destination && it->second.ins.meta.category==ZYDIS_CATEGORY_CALL) return {};
        return order;
    }

    struct Join {
        const State *input=nullptr;
        unsigned count=0;
        bool missing=false,external=false,landing=false;
    };

    // Local CALL targets are not ordinary edges. Intersect their physical
    // register inputs before clobbering the caller. Never transfer a frame,
    // a load or an index fact from a different activation.
    void local_call(U32 ip,const FunctionOp &op,const State &state,std::span<const Path> paths) {
        if (!cfg || !op.direct || !op.destination || *op.direct<=ip+op.ins.length ||
            op.ins.operand_width!=64 || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            !op.ins.raw.imm[0].is_relative) return;
        const auto id=cfg->block_at(*op.direct);
        if (id==Missing) return;
        auto [it,first]=pending.try_emplace(id,Pending{state});
        if (!first) merge(it->second.value,state,nullptr);
        for (auto &p:it->second.value) if (p.offset || !p.input_base(paths)) p={};
        count_extra(id,1);
    }

    // The fall-through value stays in the caller's registers unless a
    // cold predecessor defers its continuation. Publish each distinct
    // switch destination once. Slot multiplicity only affects uniqueness.
    std::optional<Join> join(const FunctionCode &code,U32 entry,U32 ip,std::size_t n,bool ordered,
                             const State &state,JoinedBases *bases,std::optional<State> &normal) {
        if (!cfg || n!=after) return {};
        const auto id=ordered ? cfg->block_at(ip) : cfg->owner[n];
        const auto &b=cfg->blocks[id];
        after+=b.last-b.first+1;
        const auto from=std::exchange(prior,id);
        bool unrecorded=false;
        if (from==Missing) {
            for (unsigned i=0;i<cfg->table_counts.size();++i) {
                const auto count=cfg->table_counts[i];
                if (count>1) count_extra(cfg->switch_edges[i].second,count-1);
            }
        } else if (from!=retry) {
            pending.erase(from);
            const auto &src=cfg->blocks[from];
            const auto &op=cfg->instructions[src.last];
            const bool valid=op.flow!=Flow::IndirectJump || confirmed(code,op.ip);
            const bool direct=normal && (op.flow==Flow::Next || op.flow==Flow::Jump ||
                (op.flow==Flow::Conditional && src.taken!=Missing && src.fall!=Missing));
            cfg->successors(from,[&](unsigned dest) {
                if (!ordered && dest<=from) return;
                const bool carry=direct && !cfg->external(dest) && !cfg->call_entry(dest,entry) &&
                    cfg->instructions[cfg->blocks[dest].first].ip!=entry;
                if (!carry && dest==src.fall && dest==id && dest!=src.taken) {
                    unrecorded=true;
                    return;
                }
                // Every edge under the same ordinary-return condition
                // must agree. A different landing is a different proof.
                const auto landing=carry ? condition : Missing;
                auto [it,first]=pending.try_emplace(dest);
                auto &p=it->second;
                const auto &input=carry ? *normal : state;
                if (!valid || (!first && p.landing!=landing)) p={};
                else if (first) p={input,landing};
                else merge(p.value,input,carry || cfg->call_entry(dest,entry) ? nullptr : bases);
            });
        }
        normal.reset();
        Join result;
        result.count=(seeded==id)+(multiple.empty() ? 0u : multiple[id]);
        for (const auto src:cfg->predecessors(id)) {
            const auto &pred=cfg->blocks[src];
            if (src==retry) {
                unrecorded=true;
                continue;
            }
            if (src==from && pred.fall==id && pred.taken!=id) continue;
            ++result.count;
            if (!ordered && src>=id) result.missing=true;
        }
        result.external=cfg->external(id);
        if (cfg->call_entry(id,entry)) {
            // incoming includes direct callers but not a plain fall-through.
            // A missing call must not pass on the ordinary edge's value.
            const auto &op=code.ops.at(ip);
            if (op.indirect_entry || op.remote_label || cfg->predecessors(id).empty() ||
                multiple.empty() || !multiple[id] || !cfg->table_counts.empty() ||
                result.missing || result.count!=op.incoming) result.external=true;
        } else if (result.external && !result.missing && !cfg->predecessors(id).empty() &&
                   cfg->exceptions && !cfg->exceptions->to(ip).empty()) result.landing=true;
        condition=result.landing ? id : Missing;
        if (auto it=pending.find(id);it!=pending.end()) {
            if (it->second.landing==Missing) result.input=&it->second.value;
            else {
                // Missing backedges and a plain fall-through skipped by
                // pending cannot establish a shared ordinary projection.
                result.external=true;
                if (!result.missing && !unrecorded) {
                    normal=it->second.value;
                    condition=it->second.landing;
                }
            }
        }
        if (!result.count && !result.external) return {};
        return result;
    }

    State stable(const Image &image,const FunctionCode &code,U32 root,U32 head,const State *entry,
                 std::span<const Path> paths);
    unsigned changed() const { return changes.empty() ? 0 : changes[prior]; }
    void seed(U32 entry,const State &state) {
        seeded=cfg->block_at(entry);
        pending[seeded].value=state;
    }

    void prepare(const Image &image,FunctionCode &code,U32 entry,const State &inputs,
                 std::vector<Iter> &order,bool initial=false,FieldListing *full=nullptr) {
        // A Win64 dispatch can expose a loop back to its own selector.
        // For first-pass evidence, stop at every provisional transfer.
        const bool win=initial && !full && !image.sysv_abi();
        const bool dispatch=win && !code.switches.empty();
        bool slots=win && !code.inferred && code.partial.empty();
        if (!full && (!code.back_edge || code.ops.size()>12288 || code.overlap || code.fragment ||
            (!dispatch && !code.partial.empty() && !code.switch_edges_closed) || !order.empty())) return;
        listing=full;
        block=after=0;
        const auto count=listing ? listing->cached.size() : code.ops.size();
        if (!listing) order.reserve(count);
        if (initial && active()) {
            // Reuse the split function's ordered blocks and effects. Their
            // pointer values and joins belong only to the previous pass.
            auto fresh=static_cast<unsigned>(values.size());
            values.clear();
            for (auto &b:blocks) {
                b.input={};
                b.reached=false;
                b.queued=true;
            }
            solve(inputs,order,fresh,true);
            return;
        }
        // Cold pieces may precede the function and a listing can outlive
        // its detailed operand cache. Split calls to track their effects.
        auto labels=listing ? std::span<const U32>(listing->source.labels) : std::span<const U32>{};
        const CFGPartition cuts{entry,labels,true,true};
        if (listing) cfg=&partition.emplace(listing->source,code.cfg_eh,
            FlowRange{entry,code.bound},std::span<const U32>{},cuts);
        else cfg=&partition.emplace(code,image.pe.subsystem,std::span<const U32>{},cuts);
        if (!graph.prepare(*cfg,cfg->block_at(entry))) return;
        blocks.reserve(cfg->blocks.size());
        Ids identity;
        for (unsigned r=0;r<identity.size();++r) identity[r]=r+1;
        unsigned fresh=17;
        auto cursor=code.ops.begin();
        for (unsigned n=0;n<count;++n) {
            const auto it=listing ? listing->cached[n] : cursor++;
            const auto [ip,at]=listing ? listing->at(n) : FieldListing::Site{it->first,&it->second};
            if (!at) return;
            const auto &op=*at;
            const auto &ins=op.ins;
            const auto kind=ins.meta.category;
            const auto id=cfg->owner[n];
            const auto &range=cfg->blocks[id];
            if (n==range.first) {
                const bool target=!labels.empty() && ip==labels.front();
                if (target) labels=labels.subspan(1);
                blocks.push_back({it,range.last-n+1,identity});
                blocks.back().branch_target=target || std::ranges::any_of(cfg->predecessors(id),[&](auto src) {
                    const auto &p=cfg->blocks[src];
                    return p.fall!=id || p.taken==id;
                });
                // An independent entry invalidates incoming pointers on
                // this path. Earlier blocks keep their own evidence.
                blocks.back().external=cfg->external(id) || cfg->call_entry(id,entry);
            }
            auto &b=blocks.back();
            if (n==range.last) {
                const auto &item=cfg->instructions[n];
                if (!item.stops() && range.fall==Missing) return;
                if (item.flow==Flow::IndirectJump) {
                    if (listing) {
                        if (!listing->complete_indirect(ip)) return;
                    } else if (!confirmed(code,ip)) {
                        if (!dispatch || (!code.switches.contains(ip) && !code.jumps.contains(ip))) return;
                        b.cut=true;
                    }
                } else if ((item.flow==Flow::Jump || item.flow==Flow::Conditional) && range.taken==Missing &&
                           (listing ? item.target>=entry && item.target<*code.bound : op.destination!=nullptr)) return;
            }
            if (unknown_effect(ins)) {
                if (dispatch && ins.mnemonic==ZYDIS_MNEMONIC_INT3 && ins.length==1 && !falls(image,op)) continue;
                return;
            }
            if (kind==ZYDIS_CATEGORY_CALL) {
                if (op.destination && op.direct!=entry) return;
                slots=false;
                // Each volatile result belongs to this call. The ordinary
                // argument pass decides if the result has a known origin.
                for (unsigned r=0;r<16;++r)
                    if (!nonvolatile_gpr(static_cast<Reg>(ZYDIS_REGISTER_RAX+r),image.sysv_abi()))
                        b.effect[r]=fresh++;
                continue;
            }
            // The op may live in the transient listing scratch. Consume
            // its physical effects now, never keep a borrowed operand.
            const auto decoded=micro_op(image,code,ip,op);
            if (!decoded) return;
            const bool copy=ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && slot(op.ops[0].reg.value)<16 &&
                op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && slot(op.ops[1].reg.value)<16;
            const auto from=copy ? b.effect[slot(op.ops[1].reg.value)] : 0;
            for (auto writes=decoded.gprs().written&0xffff;writes;writes&=writes-1)
                b.effect[std::countr_zero(writes)]=fresh++;
            if (copy) b.effect[slot(op.ops[0].reg.value)]=from;
        }
        if (!labels.empty() || !check_loop_calls(image,dispatch)) return;
        solve(inputs,order,fresh,initial,slots);
    }

private:
    void solve(const State &inputs,std::vector<Iter> &order,unsigned fresh,bool initial,bool slots=false) {
        if (initial && !graph.first_iteration(*cfg,slots ? &repeats : nullptr)) return;
        auto &schedule=graph.schedule;
        auto &root=blocks[schedule.front()];
        root.reached=true;
        for (unsigned i=0;i<16;++i) if (inputs[i].path) root.input[i]=i+1;
        auto work=schedule;
        unsigned fuel=262144;
        for (std::size_t pos=0;pos<work.size();++pos) {
            const auto id=work[pos];
            auto &b=blocks[id];
            b.queued=false;
            if (b.external) b.input={};
            if (initial && (!b.reached || b.cut)) continue;
            const auto outgoing=graph.successors(id);
            if (!b.reached || outgoing.size()>fuel) return;
            fuel-=static_cast<unsigned>(outgoing.size());
            auto out=b.effect;
            for (auto &v:out) if (v && v<=16) v=b.input[v-1];
            for (auto dest:outgoing) {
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
        for (auto id:schedule) append(id,blocks[id].begin,order);
    }

public:
    bool enter(std::size_t n,State &state,JoinedBases *bases) {
        if (n!=after) return false;
        const auto &schedule=graph.schedule;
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
        const auto incoming=cfg->predecessors(schedule[block-1]);
        if (bases && !b.external && !graph.cyclic && incoming.size()>1) for (unsigned i=0;i<16;++i) {
            if (b.input[i]) continue;
            Pointer value{};
            for (auto src:incoming) {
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
        return b.branch_target || b.external;
    }
};

// At the first unresolved back edge all transfers from the earlier
// prefix are known. Keep a pointer at each later join only if every
// path starts with the same origin and leaves the register untouched.
State FieldInputs::stable(const Image &image,const FunctionCode &code,U32 root,U32 head,const State *entry,
                          std::span<const Path> paths) {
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
    for (const auto &[id,p]:pending) if (p.landing==Missing) propose(p.value);
    if (!active) return {};
    // Pointer equality includes the load site and the byte offset. Two
    // independent loads through the same field need not contain one value.
    auto changed=[&](const State &s) {
        unsigned bits=1u<<16; // reachable, including paths with no writes
        for (unsigned n=0;n<s.size();++n) if (seed[n].path && seed[n]!=s[n]) bits|=1u<<n;
        return bits;
    };
    const auto start=cfg->block_at(head);
    const auto count=unsigned(cfg->blocks.size());
    std::vector<unsigned> writes(count);
    std::map<U32,unsigned> calls;
    unsigned probes=64,stack_probes=16;
    auto it=first;
    for (unsigned id=start;id<count;++id) {
        const auto &b=cfg->blocks[id];
        const auto &last=cfg->instructions[b.last];
        if ((!last.stops() && b.fall==Missing) ||
            (last.flow==Flow::IndirectJump && !confirmed(code,last.ip))) return {};
        bool outside=false;
        cfg->successors(id,[&](auto dest){outside|=dest<start;});
        if (outside) return {};
        for (auto n=b.first;n<=b.last;++n,++it) {
            const auto &[ip,op]=*it;
            if (unknown_effect(op.ins)) return {};
            if (op.ins.meta.category!=ZYDIS_CATEGORY_CALL) {
                const auto decoded=micro_op(image,code,ip,op);
                if (!decoded) return {};
                writes[id]|=active&decoded.gprs().written;
            } else if (op.destination && op.direct!=root) return {};
            else if (!op.direct || op.ins.operand_width!=64 || op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL) writes[id]=active;
            else {
                auto [callee,fresh]=calls.try_emplace(*op.direct);
                if (fresh) {
                    callee->second=preserved_call_registers(image,ip,op,active&~stack_inputs,probes);
                    if (stack_inputs) callee->second|=preserved_call_registers(image,ip,op,stack_inputs,stack_probes);
                }
                writes[id]|=active&~callee->second;
            }
        }
    }
    // Inject all pending prefix values, including a cold function entry.
    // A reached block with no writes still propagates its reachability.
    changes.resize(count);
    if (entry) changes[start]=changed(*entry);
    for (const auto &[id,p]:pending) changes[id]|=p.landing!=Missing ? active|(1u<<16) : changed(p.value);
    // Bound the SCC updates by the cost of sixteen full block/edge passes.
    AbiBudget fuel{16u*(count+unsigned(cfg->parents.size()))};
    const auto advance=[&](unsigned id,unsigned &out,const auto &users,AbiBudget &)->std::optional<bool> {
        if (!fuel.spend(1u+unsigned(users.size()))) return {};
        if (id<start) return false;
        if (cfg->external(id) || cfg->call_entry(id,root)) changes[id]|=active|(1u<<16);
        if (!changes[id]) return false;
        const auto value=changes[id]|writes[id];
        if (out==value) return false;
        out=value;
        for (auto *user:users) changes[user->order]|=value;
        return true;
    };
    if (!abi_blocks<AbiDirection::Forward,unsigned>(*cfg,count,fuel.remaining,advance)) return {};
    return seed;
}

// Normalize stores of incoming Win64 arguments to the entry RSP. Track
// only the *addresses* of frame cells while checking escapes. Register
// contents and stack contents are both demanded at a use by InputSSA.
class WinInputSlots {
    using I64=std::int64_t;
    using Bank=InputSSA::Bank;
    using Use=InputSSA::Use;
    using Copy=InputSSA::Copy;
    friend class dfa::native::InputSSA;

    static constexpr I64 absent=INT64_MIN;
    struct Frame {
        std::array<I64,16> address;
        enum Phase { Unseen, Dead, Live, Preparing } phase=Unseen;
        bool passed=false;
        Frame() { address.fill(absent); }
        bool meet(const Frame &in) {
            if (phase==Dead) return false;
            if (phase==Unseen) { *this=in; return true; }
            // Never forget a potential frame address at a join. A later
            // store through the same register could still hit the frame.
            if (phase!=in.phase || address!=in.address) { phase=Dead; return true; }
            if (passed || !in.passed) return false;
            passed=true;
            return true;
        }
    };
    struct Rule {
        I64 load=absent,store=absent;
        unsigned written=0,bytes=0;
        unsigned dst=16,src=16,alias=16;
        bool live=false,select=false,entry_copy=false,call=false;
    };
    struct Leaf {
        unsigned checked=0,preserved=0;
        std::optional<bool> safe;
    };
    struct Call {
        std::vector<MemoryDef> outputs;
        Leaf *leaf=nullptr;
    };
    std::array<Pointer,4> inputs{};
    std::vector<Pointer> origins;
    std::map<U32,Leaf> leaves;
    std::map<unsigned,Call> calls;
    std::map<unsigned,std::vector<unsigned>> retained;
    std::vector<Rule> rules;
    std::array<std::vector<unsigned>,18> writes; // GPRs, stack and alias obligations
    InputSSA identities;
    const Image *source=nullptr;
    const FunctionCode *frozen=nullptr;
    const FunctionCFG *cfg=nullptr;
    unsigned body=0,remaining=0;
    I64 sp=0,bp=absent;
    unsigned allocation=0;
    bool tried=false,used=false,with_unwind=false,can_retry=false,possible=false;
    unsigned candidates=0,copies=0;
    bool copied=false,copy_load=false;
    const bool assume_homes,entry_slots,allow_copy;
    I64 largest_sp=0,largest_bp=0;
    std::uint64_t observed=0;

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

    I64 base_of(Reg r,const Frame &in) const {
        if (r==ZYDIS_REGISTER_RSP) return sp;
        if (r==ZYDIS_REGISTER_RBP) return bp;
        const auto i=slot(r);
        return i<16 ? in.address[i] : absent;
    }
    I64 coordinate(const ZydisDecodedOperand &v,unsigned width,const Frame &in,bool lea=false) const {
        if (width!=64 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.index!=ZYDIS_REGISTER_NONE ||
            v.mem.type!=(lea ? ZYDIS_MEMOP_TYPE_AGEN : ZYDIS_MEMOP_TYPE_MEM) ||
            (v.mem.segment!=ZYDIS_REGISTER_SS && v.mem.segment!=ZYDIS_REGISTER_DS)) return absent;
        const auto base=base_of(v.mem.base,in);
        return base==absent ? absent : base+v.mem.disp.value;
    }
    bool argument_cell(I64 at) const {
        if (entry_slots) return (observed&slot_bit(at))!=0;
        return at>=40 && at%8==0 && static_cast<std::size_t>(at/8)<=origins.size() && origins[at/8-1].path;
    }
    bool cell(I64 at) const {
        return at%8==0 && ((at>=8 && at<=32) || (at>=sp && at+8<=sp+allocation) || argument_cell(at));
    }
    static void store(Rule &rule,I64 at,unsigned bits,unsigned src=16) {
        rule.store=at;
        rule.bytes=bits && !(bits%8) && bits<=512 ? bits/8 : 0;
        if (bits==64) rule.src=src;
    }
    bool setup(const FunctionOp &op,bool &saved_bp,Frame &initial,Rule &rule) {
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
            const auto r=slot(v[0].reg.value);
            rule.written=1u<<r;
            initial.address[r]=0;
            copied=true;
            return true;
        }
        const auto src=slot(v[1].reg.value);
        if (src>=16 || src==slot(ZYDIS_REGISTER_RSP) ||
            initial.address[src]!=absent || (bp!=absent && src==slot(ZYDIS_REGISTER_RBP))) return false;
        // Argument setup can be interleaved with the saves. A narrow
        // move consumes the original destination, including high bytes.
        if (v[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto dst=slot(v[0].reg.value);
            if (dst>=16 || dst==slot(ZYDIS_REGISTER_RSP) || dst==slot(ZYDIS_REGISTER_RBP))
                return false;
            if (initial.address[dst]!=absent && v[0].size<32) return false;
            initial.address[dst]=absent;
            rule.written=1u<<dst;
            if (v[0].size==64) { rule.dst=dst; rule.src=src; }
            return true;
        }
        // Use the common graph for outgoing writes. A later call may
        // need the normalized RSP displacement of this instruction.
        if (copied && allocation && copy_operand(v[0]) && initial.address[slot(v[0].mem.base)]==0)
            return false;
        const auto at=coordinate(v[0],ins.address_width,initial);
        if (at==absent) return false;
        store(rule,at,v[0].size,src);
        return true;
    }
    bool call(const Image &image,unsigned pos,const FunctionOp &op,Frame &frame,Rule &rule) {
        const auto &ins=op.ins;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_CALL || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
            ins.operand_width!=64 || allocation<win64_abi.shadow || !win64_abi.call_frame(sp) ||
            (op.direct && image.go_code(*op.direct))) return false;
        if (copied && std::ranges::find(frame.address,I64{0})!=frame.address.end()) return false;
        auto &effect=calls[pos];
        effect.outputs.clear();
        rule.call=true;
        rule.written=0xffff;
        if (frame.phase==Frame::Preparing) {
            if (!op.direct || !ins.raw.imm[0].is_relative) return false;
            const auto summary=pointers.project(image,*op.direct,remaining);
            if (!summary.count) return false;
            for (unsigned i=0;i<summary.count;++i) {
                const auto &output=summary.stores[i];
                const auto base=frame.address[win64_abi.gprs[output.base-1]];
                const int value=output.source ? static_cast<int>(win64_abi.gprs[output.source-1]) : -1;
                // Never publish a frame address into memory. Exclude
                // shadow space, return addresses and pushed registers.
                if (base==absent || (value>=0 && frame.address[value]!=absent)) return false;
                const auto at=base+output.offset;
                if (!((at>=sp+win64_abi.shadow && at+output.bytes<=sp+allocation) ||
                      (at>=8 && at+output.bytes<=40) ||
                      (at>=40 && at%8+output.bytes<=8 && argument_cell(at-at%8)))) return false;
                effect.outputs.push_back({at,output.bytes,value});
            }
            rule.written=win64_abi.volatile_gpr;
            frame.phase=Frame::Live;
            frame.passed=true;
        } else {
            // A verified helper can leave a slot address in volatile
            // registers or outgoing homes. An opaque call can use either.
            if (frame.passed) return false;
            if (op.direct) effect.leaf=&leaves[*op.direct];
        }
        for (unsigned i=0;i<16;++i) if (rule.written&(1u<<i)) frame.address[i]=absent;
        return true;
    }
    bool describe(const Image &image,FunctionCode &function,unsigned pos,const FunctionOp &op,Frame &frame) {
        auto &rule=rules[pos];
        rule={};
        const auto ip=cfg->instructions[pos].ip;
        const auto &ins=op.ins;
        if (frame.phase==Frame::Dead || op.non_branch_entry || unknown_effect(ins)) return false;
        rule.live=frame.phase==Frame::Live;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) return call(image,pos,op,frame,rule);
        const auto m=ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP) return true;
        if (!rule.live && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA &&
            m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST &&
            ins.meta.category!=ZYDIS_CATEGORY_COND_BR && ins.meta.category!=ZYDIS_CATEGORY_UNCOND_BR) return false;
        const auto stack=[&](Reg r) {
            const auto n=slot(r);
            return n<16 && (n==slot(ZYDIS_REGISTER_RSP) || (n==slot(ZYDIS_REGISTER_RBP) && bp!=absent) ||
                            frame.address[n]!=absent);
        };
        const bool mov=m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 && op.ops[0].size==64;
        const bool lea=m==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2 && op.ops[0].size==64;
        const auto &dst=op.ops[0],&src=op.ops[1];
        I64 address=absent;
        rule.select=pointer_select(op);
        if (mov || lea || rule.select) {
            const auto base=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? base_of(src.reg.value,frame) :
                            coordinate(src,ins.address_width,frame,lea);
            if (base!=absent && (lea || src.type==ZYDIS_OPERAND_TYPE_REGISTER)) {
                if (rule.select || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(dst.reg.value)>=16 ||
                    dst.reg.value==ZYDIS_REGISTER_RBP || !cell(base) || base<sp+win64_abi.shadow) return false;
                address=base;
                if (lea || src.reg.value==ZYDIS_REGISTER_RSP || src.reg.value==ZYDIS_REGISTER_RBP)
                    frame.phase=Frame::Preparing;
            } else if (!lea && dst.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                rule.dst=slot(dst.reg.value);
                if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) rule.src=slot(src.reg.value);
                else if (cell(base)) rule.load=base;
            }
        }
        const auto micro=micro_op(image,function,ip,op);
        if (!micro) return false;
        rule.written=micro.gprs().written;
        for (unsigned i=0;i<micro.operands.size();++i) {
            const auto &v=micro.operands[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                const auto r=slot(v.reg.value);
                if (r>=16) continue;
                const bool replaced=frame.address[r]==0 && v.size>=32 && v.actions==ZYDIS_OPERAND_ACTION_WRITE;
                if (stack(v.reg.value) && !replaced && !(i==1 && mov && address!=absent)) return false;
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            auto at=coordinate(v,ins.address_width,frame,lea);
            if (at==absent && (stack(v.mem.base) || stack(v.mem.index))) {
                // Require every byte of a constant-indexed temporary
                // to remain inside the actual private allocation.
                if (!with_unwind || !allocation || lea || i>=ins.operand_count_visible ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.mem.segment!=ZYDIS_REGISTER_SS ||
                    (v.mem.base!=ZYDIS_REGISTER_RSP && v.mem.base!=ZYDIS_REGISTER_RBP) ||
                    v.mem.index==ZYDIS_REGISTER_NONE || stack(v.mem.index) || !v.size || v.size%8) return false;
                if (!op.index_checked) resolve_index(image,function,function.ops.find(ip));
                const auto base=base_of(v.mem.base,frame);
                if (!op.fixed_index || base==absent) return false;
                at=base+op.index_displacement;
                if (at<sp || at+v.size/8>sp+allocation) return false;
            }
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (bit_string_index(ins,op.ops) || rule.store!=absent || rule.alias!=16) return false;
            const auto r=slot(v.mem.base);
            if (at!=absent) {
                rule.entry_copy=r<16 && frame.address[r]==0;
                store(rule,at,v.size,!i && mov && src.type==ZYDIS_OPERAND_TYPE_REGISTER ? slot(src.reg.value) : 16);
            } else {
                // A store through an input object may hit caller slots.
                // The proof that the base is an input belongs to the
                // demand graph, including all aliases earlier on the path.
                if (r>=16 || ins.address_width!=64 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return false;
                if (v.mem.index!=ZYDIS_REGISTER_NONE) {
                    if (!op.index_checked) resolve_index(image,function,function.ops.find(ip));
                    if (!op.fixed_index || op.index_displacement<0) return false;
                } else if (v.mem.disp.value<0 || v.mem.disp.value>INT32_MAX) return false;
                rule.alias=r;
            }
        }
        for (auto bits=rule.written;bits;bits&=bits-1) frame.address[std::countr_zero(bits)]=absent;
        if (address!=absent) frame.address[slot(dst.reg.value)]=address;
        return true;
    }
    bool safe_leaf(unsigned pos) {
        auto *leaf=calls.at(pos).leaf;
        if (!leaf) return false;
        if (!leaf->safe) {
            const auto ip=cfg->instructions[pos].ip;
            leaf->safe=win64_private_inputs_safe(*source,ip,frozen->ops.at(ip).ins);
        }
        return *leaf->safe;
    }
    bool preserved(unsigned pos,unsigned reg) {
        auto *leaf=calls.at(pos).leaf;
        const auto bit=1u<<reg;
        if (!observed || !(win64_abi.preserved_gpr()&bit) || !safe_leaf(pos)) return false;
        if (!(leaf->checked&bit)) {
            leaf->checked|=bit;
            const auto ip=cfg->instructions[pos].ip;
            const auto r=static_cast<Reg>(ZYDIS_REGISTER_RAX+reg);
            if (direct_call_preserves(*source,ip,frozen->ops.at(ip).ins,r)) leaf->preserved|=bit;
        }
        return (leaf->preserved&bit)!=0;
    }
    MemoryDef definition(unsigned pos,Use use) {
        const auto &rule=rules[pos];
        const MemoryUse slot{use.location,64};
        const bool saved=use.bank==Bank::SavedHome;
        if (rule.alias!=16) {
            if (use.location<=0 || (assume_homes && (use.location<=32 || entry_slots))) return {};
            if (can_retry && (use.location<=32 || entry_slots)) possible=true;
            return MemoryDef::barrier();
        }
        if (rule.call) {
            // Shadow space belongs to the callee. Apply verified stores
            // in reverse order so a later short overwrite kills a copy.
            const MemoryDef shadow{sp,win64_abi.shadow};
            if (shadow.alias(slot)!=AliasClass::NoAlias) return shadow;
            const auto &call=calls.at(pos);
            for (auto i=call.outputs.rbegin();i!=call.outputs.rend();++i)
                if (i->alias(slot)!=AliasClass::NoAlias) return saved ? MemoryDef::barrier() : *i;
            if (!call.outputs.empty() || safe_leaf(pos)) return {};
            // An unverified call can only preserve an original prologue
            // home. Demand that stricter version at the call entry.
            if (use.location<8 || use.location>32) return MemoryDef::barrier();
            return saved ? MemoryDef{} : MemoryDef{use.location,8};
        }
        if (!rule.bytes) return MemoryDef::barrier();
        const MemoryDef write{rule.store,rule.bytes,rule.src<16 ? static_cast<int>(rule.src) : -1};
        if (saved && pos>=body && write.alias(slot)!=AliasClass::NoAlias) return MemoryDef::barrier();
        return write;
    }
    const std::vector<unsigned> &events(Use use) const {
        return writes[use.bank==Bank::Register ? static_cast<unsigned>(use.location) :
                      use.bank==Bank::Validity ? 17 : 16];
    }
    // Uses in a single block between two consecutive writes have
    // identical sources, even when many unrelated instructions intervene.
    Use canonical(Use use) const {
        const auto &indices=events(use);
        const auto first=cfg->blocks[cfg->owner[use.before]].first;
        const auto end=std::ranges::lower_bound(indices,use.before);
        use.before=end==indices.begin() ? first : std::max(first,end[-1]+1);
        return use;
    }
    BraunSSA::Sources sources(Use use,unsigned &work) {
        const auto &indices=events(use);
        const auto index=[&](unsigned pos) {
            return static_cast<unsigned>(std::ranges::lower_bound(indices,pos)-indices.begin());
        };
        const BraunSSA::View view{
            cfg->owner[use.before],index(use.before),cfg->owner.front(),
            [&](unsigned id) {
                const auto &b=cfg->blocks[id];
                return std::pair{index(b.first),index(b.last+1)};
            },
            [&](unsigned id) -> std::span<const unsigned> {
                if (!retained.empty()) if (auto it=retained.find(id);it!=retained.end()) return it->second;
                return cfg->predecessors(id);
            },
            [&](unsigned id) { return cfg->external(id) || cfg->call_entry(id,cfg->instructions.front().ip); }
        };
        BraunSSA::Sources result;
        if (use.bank==Bank::Stack || use.bank==Bank::SavedHome) {
            const MemorySSA ssa(view,work,{use.location,64},[&](unsigned i) {
                return definition(indices[i],use);
            });
            result=ssa.sources();
        } else {
            using Step=BraunSSA::Step;
            const BraunSSA ssa(view,work,[&](unsigned i) {
                const auto pos=indices[i];
                if (use.bank==Bank::Validity) return Step::Write;
                const auto &rule=rules[pos];
                const auto reg=static_cast<unsigned>(use.location);
                if (rule.call && preserved(pos,reg)) return Step::Pass;
                return rule.dst==reg ? Step::Write : Step::Barrier;
            });
            result=ssa.sources();
        }
        for (auto &pos:result.writers) pos=indices[pos];
        return result;
    }
    InputSSA::Label origin(Use use) const {
        if (use.bank==Bank::Validity) return InputSSA::mixed;
        if (use.bank==Bank::Register) {
            for (unsigned i=0;i<inputs.size();++i)
                if (use.location==win64_abi.gprs[i] && inputs[i].path) return i+1;
        } else if (observed&slot_bit(use.location)) return static_cast<unsigned>(use.location/8);
        return InputSSA::unknown;
    }
    Copy operands(Use use,unsigned pos) {
        const auto &rule=rules[pos];
        if (use.bank==Bank::Validity)
            return {Use{pos,Bank::Register,rule.alias},Use{pos,Bank::Validity}};
        if (use.bank==Bank::Register) {
            if (rule.src==16 && rule.load==absent) return {};
            const auto src=rule.src<16 ? Use{pos,Bank::Register,rule.src} : Use{pos,Bank::Stack,rule.load};
            return {src,rule.select ? Use{pos,Bank::Register,rule.dst} : Use{}};
        }
        const auto def=definition(pos,use);
        if (def.address!=use.location || def.bytes!=8) return {};
        if (def.source>=0) return {Use{pos,Bank::Register,def.source}};
        if (rule.call && calls.at(pos).outputs.empty()) return {Use{pos,Bank::SavedHome,use.location}};
        return {};
    }
    // A Win64 leaf without an unwind row can still have a real exported
    // entry. Require a declared or observed input and a closed set of
    // direct edges, ordinary returns and an unchanged stack coordinate.
    bool exported_leaf(const Image &image,U32 entry,const FunctionCode &code) const {
        if ((origins.empty() && !(entry_slots && largest_sp>=8)) || !leaf_candidate(image,entry,code)) return false;
        return closed_leaf(image,code,entry_slots);
    }
    // A complete table can contain both local arms and transfers out
    // of this runtime function. Such a block has no closed CFG exit.
    // Its local projection is nevertheless exact if every in-range arm
    // lands on a known block start. Never treat a missing local arm or
    // an unverified table prefix as an external transfer.
    bool local_arms(const FunctionCode &code,U32 ip,U32 entry,U32 bound) const {
        const auto it=code.switches.find(ip);
        if (it==code.switches.end() || !code.local_dispatch_closed()) return false;
        const auto &table=it->second;
        if (table.possible() || table.roots_only || table.prefix || !table.other_local.empty()) return false;
        bool outside=false,complete=true;
        table.each_transfer([&](U32 dest,unsigned count) {
            if (!count) complete=false;
            if (dest<entry || dest>=bound) {outside=true; return;}
            const auto id=cfg->block_at(dest);
            if (id==Missing || cfg->instructions[cfg->blocks[id].first].ip!=dest) complete=false;
        });
        return outside && complete;
    }
    bool analyze(const Image &image,U32 entry,FunctionCode &code,const FieldInputs *first) {
        if (code.ops.empty() || !code.partial.empty() ||
            code.windowed || code.resume_rva || code.ops.begin()->first!=entry ||
            (image.has_entry() && image.pe.entry_rva==entry) ||
            !windows_user_subsystem(image.pe.subsystem)) return false;
        const auto &[last,tail]=*code.ops.rbegin();
        const auto bound=code.bound.value_or(last+tail.ins.length);
        if (bound<=last || ((!code.bound || code.inferred) && !exported_leaf(image,entry,code))) return false;
        if (!code.inferred) {
            const auto owner=image.runtime_piece(entry);
            if (!owner || owner->entry!=entry || owner->begin!=entry || owner->end!=bound) return false;
            with_unwind=owner->win64_unwind;
        }
        can_retry=with_unwind || (entry_slots && code.inferred);
        if (assume_homes && !can_retry) return false;
        if (!with_unwind || assume_homes) first=nullptr;
        if (!observed && !candidates && !(entry_slots && can_retry && (largest_sp>=40 || largest_bp>=40)) &&
            std::none_of(code.ops.begin(),code.ops.end(),[](const auto &item) {
                const auto &op=item.second;
                return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                       frame_slot(op.ops[0],op.ins.address_width) && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
            })) return false;
        remaining=static_cast<unsigned>(std::clamp<std::size_t>(512*code.ops.size(),131072,4194304));
        if (code.ops.size()>remaining) return false;
        remaining-=static_cast<unsigned>(code.ops.size());
        source=&image;
        frozen=&code;
        cfg=&function_cfg(image,code);
        if (cfg->instructions.size()!=code.ops.size()) return false;
        std::vector<const FunctionOp *> ops;
        ops.reserve(code.ops.size());
        for (const auto &[ip,op]:code.ops) {
            if (op.remote_label || cfg->instructions[ops.size()].ip!=ip) return false;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.direct && *op.direct>entry && *op.direct<bound)
                return false;
            ops.push_back(&op);
        }
        rules.resize(ops.size());
        Frame initial;
        initial.phase=Frame::Live;
        bool saved_bp=false;
        auto next=entry;
        for (;body<ops.size();++body) {
            const auto &op=*ops[body];
            if (cfg->instructions[body].ip!=next || !setup(op,saved_bp,initial,rules[body])) break;
            if (op.incoming || op.non_branch_entry) return false;
            next+=op.ins.length;
        }
        if (body==ops.size() || cfg->instructions[body].ip!=next || (copied && !with_unwind)) return false;
        if (entry_slots && can_retry && (copy_load || largest_sp+sp>=40 || (bp!=absent && largest_bp+bp>=40)))
            for (unsigned i=body;i<ops.size();++i) {
                const auto &op=*ops[i];
                if (entry_load(op)) observed|=slot_bit(coordinate(op.ops[1],op.ins.address_width,initial));
            }

        // Only address formation, escape and fixed-frame validity need
        // forward propagation. All control edges come from FunctionCFG.
        // A first-pass request can omit proven returns to dominators.
        std::vector<Frame> frames(cfg->blocks.size());
        std::vector<unsigned> pending{cfg->owner.front()};
        frames[pending.front()]=initial;
        while (!pending.empty()) {
            const auto id=pending.back();
            pending.pop_back();
            const auto &block=cfg->blocks[id];
            const auto &lastOp=cfg->instructions[block.last];
            if (block.exit==FunctionCFG::Exit::Unresolved) {
                if (lastOp.flow==Flow::IndirectJump) {
                    if (!local_arms(code,lastOp.ip,entry,bound)) return false;
                } else if (lastOp.target==Missing || (lastOp.target>=entry && lastOp.target<bound) ||
                           (!lastOp.stops() && block.fall==Missing)) return false;
            }
            auto frame=frames[id];
            if (cfg->external(id) || cfg->call_entry(id,entry)) frame.phase=Frame::Dead;
            for (unsigned pos=std::max(block.first,body);pos<=block.last;++pos) {
                if (!remaining) return false;
                --remaining;
                if (!describe(image,code,pos,*ops[pos],frame)) {
                    frame.phase=Frame::Dead;
                    rules[pos]={};
                }
            }
            cfg->successors(id,[&](unsigned dest) {
                if (first && first->repeats_edge(lastOp.ip,cfg->instructions[cfg->blocks[dest].first].ip)) {
                    const auto preds=cfg->predecessors(dest);
                    auto &incoming=retained.try_emplace(dest,preds.begin(),preds.end()).first->second;
                    std::erase(incoming,id);
                } else if (frames[dest].meet(frame)) pending.push_back(dest);
            });
        }
        // A block without assignments has an empty event range and
        // all its ordinary predecessors, including back edges.
        for (unsigned pos=0;pos<rules.size();++pos) {
            const auto &rule=rules[pos];
            for (auto bits=rule.written;bits;bits&=bits-1) writes[std::countr_zero(bits)].push_back(pos);
            if (rule.store!=absent || rule.alias!=16 || rule.call) writes[16].push_back(pos);
            if (rule.alias!=16) writes[17].push_back(pos);
        }
        return true;
    }
    unsigned before(const Image &image,U32 entry,FunctionCode &code,U32 ip,const FieldInputs *first) {
        if (!tried) {
            tried=true;
            if (!analyze(image,entry,code,first)) cfg=nullptr;
        }
        if (!cfg) return Missing;
        const auto pos=cfg->index_at(ip);
        if (pos==Missing || !rules[pos].live) return Missing;
        if (!writes[17].empty() && !identities.read({pos,Bank::Validity},*this,remaining)) return Missing;
        return pos;
    }
public:
    PointerEffects pointers;
    static constexpr auto arguments=[] {
        std::array<Reg,win64_abi.gprs.size()> regs{};
        for (unsigned i=0;i<regs.size();++i)
            regs[i]=static_cast<Reg>(ZYDIS_REGISTER_RAX+win64_abi.gprs[i]);
        return regs;
    }();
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
        }
    }
    void declare(unsigned position,Pointer value) {
        // position is zero-based and includes floating argument slots.
        if (origins.size()<=position) origins.resize(position+1);
        origins[position]=value;
        observed|=slot_bit(8*(I64(position)+1));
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
    std::optional<I64> local_write(const Image &image,U32 entry,FunctionCode &code,U32 ip,
                                   const ZydisDecodedOperand &v) {
        if (!copy_operand(v) || !v.size || v.size%8) return {};
        const auto pos=before(image,entry,code,ip,nullptr);
        if (pos==Missing || !rules[pos].entry_copy) return {};
        const auto at=rules[pos].store;
        if (at<sp || at+v.size/8>sp+allocation) return {};
        return at-sp;
    }
    Pointer reload(const Image &image,U32 entry,FunctionCode &code,U32 ip,const ZydisDecodedOperand &v,
                   const FieldInputs *first,std::vector<Path> &paths) {
        if (v.mem.disp.value%8) return {};
        const auto pos=before(image,entry,code,ip,first);
        if (pos==Missing || rules[pos].load==absent) return {};
        const auto id=identities.read({pos,Bank::Stack,rules[pos].load},*this,remaining);
        if (!id || id==InputSSA::mixed) return {};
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
        if (!rules[pos].select && (!entry_slots || (id<=4 && !code.inferred))) used=true;
        return id<=4 ? inputs[id-1] : origins[id-1];
    }
    bool recovered() const { return used; }
    bool may_use_home() const { return possible; }
};

// Each child must be a unique observed load, from the innermost
// link back to the incoming object. Prove its order in the appropriate
// setup window, which can include a cold predecessor at a higher RVA.
template<class Read>
bool loaded_object(unsigned path,std::size_t roots,std::span<const Path> paths,std::span<const Field> fields,
                   const std::map<unsigned,unsigned> &children,Read read) {
    while (path>roots) {
        if (paths[path].root && paths[path].entry_slot) return true;
        const auto id=paths[path].parent;
        const auto child=children.find(id);
        if (child==children.end() || child->second!=path) return false;
        const auto &f=fields[id];
        if (f.read!=1 || f.write || f.storage || f.overlap ||
            (!f.label.empty() && paths[path].record.empty()) || !read(f.first_read)) return false;
        path=f.path;
    }
    return true;
}
// The ordinary field and handoff queries share one caller proof. A
// complete, inferred export may still qualify for field stores alone.
struct FieldCaller {
    const Image &image;
    U32 entry;
    FunctionCode &code;
    std::optional<bool> caller;

    bool verified() const {
        if (!windows_user_subsystem(image.pe.subsystem) || (image.has_entry() && entry==image.pe.entry_rva))
            return false;
        if (!code.bound)
            return code.inferred && code.ops.size()<=64 &&
                   std::ranges::binary_search(image.executable_exports(),entry) && closed_leaf(image,code);
        const auto owner=image.runtime_piece(entry);
        return owner && owner->win64_unwind && owner->entry==entry && owner->begin==entry &&
               owner->entry_end==*code.bound;
    }
    bool eligible(bool assignment=false) {
        if (!caller) caller=verified();
        return *caller && (assignment || code.bound);
    }
    // A source can become a physical input only after inspecting the
    // entire prefix up to the real entry. A stopped visitor or a cut
    // window cannot provide that evidence, even at the last operation.
    bool setup(U32 ip,unsigned limit,unsigned &work,auto visit) const {
        const auto &cfg=function_cfg(image,code);
        auto before=cfg.index_at(ip);
        if (before==Missing) return false;
        Win64Setup::before(image,cfg,before,std::min(limit,before),work,[&](const Win64Setup &step) {
            const auto id=cfg.owner[before];
            if (cfg.blocks[id].first==before && (cfg.external(id) || cfg.call_entry(id,entry))) return false;
            const auto &op=*step.row;
            if (op.non_branch_entry || op.remote_label || unknown_effect(op.ins) || !falls(image,op)) return false;
            const auto micro=micro_op(image,code,step.flow.ip,op);
            if (!micro || !visit(step.flow.ip,op,micro.operands)) return false;
            before=step.index;
            return true;
        },&code);
        return !before && !code.ops.begin()->second.incoming;
    }
};
class FieldAssignments {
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
    void append(FieldCaller &caller,const Field &field,std::string &text,
                std::span<const Path> paths,std::span<const Field> fields,bool via) {
        if (field.write!=1 || field.pointer || field.overlap || field.storage || !field.label.empty() ||
            (field.bits!=8 && field.bits!=16 && field.bits!=32 && field.bits!=64)) return;
        const auto &op=caller.code.ops.at(field.first_write);
        const auto immediate=immediate_store(op);
        if ((!immediate && !WinFieldWrite::supported(op)) || !caller.eligible(true)) return;
        if (immediate) text+="; store 0x"+hex_rva(*immediate);
        else if (field.stored_input) text+="; store "+paths[field.stored_input].address();
        else {
            const auto source=WinFieldWrite::source(caller,field.first_write,op,field.bits,budget);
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
                const auto &load=caller.code.ops.at(source.site);
                if (load.ins.operand_count_visible==2 && load.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    load.ops[1].mem.base==ZYDIS_REGISTER_RIP) {
                    fixed_value(caller.image,source.site,load,field.bits,text);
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

// An incoming pointer cannot refer to a private allocation in this
// activation. Require a fixed frame, no address escape and a normal ABI.
// The SysV red zone below RSP is private only for a call-free function.
struct LocalArea {
    // RBP relative to the high end of the allocation: positive for
    // registers pushed after MOV RBP,RSP, nonpositive for LEA after SUB.
    std::int64_t size=0,frame_bias=0;
    U32 anchor=Missing;
    bool frame=false,red_zone=false;
    bool contains(Reg base,std::int64_t at,unsigned bytes=8) const {
        if (base==ZYDIS_REGISTER_RSP)
            return red_zone ? at>=-size && at+bytes<=0 : at>=0 && at+bytes<=size;
        return frame && base==ZYDIS_REGISTER_RBP && at+frame_bias>=-size && at+frame_bias+bytes<=0;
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

// A missed stack reload may cross joins and loops. Walk the incoming
// edges until each path reaches an exact spill of the same entry input.
// Never learn a spill from the reload that is being justified.
struct InputSpills {
    using Location=std::pair<Reg,std::int64_t>;
    std::map<Location,std::map<U32,Pointer>> stores;
    std::set<U32> input_writes;
    std::optional<LocalArea> area;
    enum class Use { Reload, Argument };
    unsigned budget=0,submission_budget=0;
    bool checked=false;

    void remember(U32 ip,Reg base,std::int64_t offset,Pointer value) {
        auto [it,inserted]=stores[{base,offset}].try_emplace(ip,value);
        if (!inserted && it->second!=value) it->second={};
    }
    bool complete(const FunctionCode &code,const FunctionCFG &cfg,U32 entry) const {
        if (cfg.has_extra_entry(entry) || !code.partial.empty() || !code.local_dispatch_closed() ||
            code.ops.begin()->first!=entry || !cfg.linked_tables(code)) return false;
        // A provisional table slot cannot certify an input identity.
        for (const auto &b:cfg.blocks) if (cfg.instructions[b.last].flow==Flow::IndirectJump &&
            b.exit!=FunctionCFG::Exit::None) return false;
        for (const auto &[ip,op]:code.ops) {
            const auto kind=op.ins.meta.category;
            if (unknown_effect(op.ins) || (kind==ZYDIS_CATEGORY_CALL && op.destination) ||
                ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
                 op.direct && !op.destination && code.ops.contains(*op.direct))) return false;
        }
        return true;
    }
    Pointer reload(const Image &image,FunctionCode &code,U32 entry,U32 ip,Reg base,std::int64_t offset,
                   Use purpose=Use::Reload) {
        const auto found=stores.find({base,offset});
        if (found==stores.end()) return {};
        const auto &cfg=function_cfg(image,code);
        if (!checked) {
            checked=true;
            if (!complete(code,cfg,entry)) return {};
            budget=submission_budget=static_cast<unsigned>(std::clamp<std::size_t>(12*cfg.instructions.size(),8192,65536));
        }
        auto &work=purpose==Use::Reload ? budget : submission_budget;
        if (!work) return {};
        bool touched_input=false;
        const MemoryUse use{offset,64};
        const auto definition=[&](unsigned pos) -> MemoryDef {
            const auto &item=cfg.instructions[pos];
            if (item.flow==Flow::Call) return MemoryDef::barrier();
            const auto &row=code.ops.at(item.ip);
            if (purpose==Use::Argument && (row.non_branch_entry || row.remote_label || row.indirect_entry))
                return MemoryDef::barrier();
            const auto op=micro_op(image,code,item.ip,row);
            if (!op || micro::opaque(*op.ins) || op.gpr(4).written || op.gpr(slot(base)).written)
                return MemoryDef::barrier();
            MemoryDef write;
            for (const auto &v:op.operands) {
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (purpose==Use::Reload && &v==op.operands.data() && input_writes.contains(item.ip)) {
                    if (!area) area=LocalArea::find(image,code,entry);
                    if (area->contains(base,offset)) { touched_input=true; continue; }
                }
                if (!frame_slot(v,op.ins->address_width) || v.mem.base!=base || !v.size || v.size>512 ||
                    v.size%8 || bit_string_index(*op.ins,op.operands.data())) return MemoryDef::barrier();
                const MemoryDef store{v.mem.disp.value,v.size/8};
                if (store.alias(use)==AliasClass::NoAlias) continue;
                if (write.bytes || store.address!=offset || v.size!=64 ||
                    !(v.actions&ZYDIS_OPERAND_ACTION_WRITE)) return MemoryDef::barrier();
                write=store;
            }
            return write;
        };
        const MemorySSA ssa(cfg,entry,cfg.index_at(ip),work,use,definition);
        if (ssa.bounded()) return {};
        const auto sources=ssa.sources();
        if (sources.unresolved || sources.from_entry) return {};
        Pointer match{};
        for (auto pos:sources.writers) {
            const auto it=found->second.find(cfg.instructions[pos].ip);
            if (it==found->second.end() || !it->second.path || (match.path && match!=it->second)) return {};
            match=it->second;
        }
        // Even a write disjoint from the private spill can change the
        // parent object of a nested pointer.
        return touched_input && match.load ? Pointer{} : match;
    }

    // A CALL or tail transfer reads the same physical bytes as a
    // reload. Only examine slots for which the forward pass recorded
    // an actual pointer store. Never borrow the ordinary load budget.
    void arguments(const Image &image,FunctionCode &code,U32 entry,Iter it,SavedPointers &saved) {
        const auto &op=it->second;
        if (op.non_branch_entry || op.indirect_entry || op.remote_label) return;
        const auto first=op.ins.mnemonic==ZYDIS_MNEMONIC_CALL ? win64_abi.caller_stack() : win64_abi.entry_stack();
        auto slot=stores.lower_bound({ZYDIS_REGISTER_RSP,first});
        for (;slot!=stores.end() && (!checked || submission_budget);++slot) {
            const auto &[base,offset]=slot->first;
            if (base!=ZYDIS_REGISTER_RSP || offset>=first+8*(64-4)) break;
            if (offset%8 || saved.contains(slot->first)) continue;
            const auto value=reload(image,code,entry,it->first,base,offset,Use::Argument);
            if (value.path) saved.emplace(slot->first,value);
        }
    }
};

// The register and stack projections see the same pre-call pointers.
// Sample each site once, but keep the two evidence limits independent.
struct FieldTransfers : FieldCaller {
    std::vector<Path> &paths;
    const std::vector<Field> &fields;
    const std::map<unsigned,unsigned> &children;
    InputSpills &spills;
    bool acyclic;
    static constexpr auto &args=WinInputSlots::arguments;

    struct Value { unsigned position; Pointer pointer; };
    struct Site {
        Iter op;
        std::array<FieldCall::Input,4> values{};
        bool registers=false;
        std::vector<Value> stack{};
    };
    struct Samples {
        unsigned count=0;
        bool overflow=false;
        bool room() {
            if (count<32) return true;
            overflow=true;
            return false;
        }
    } registers,stack;
    std::vector<Site> sites;
    unsigned budget=16,work=8192;

    bool external(U32 target) const {
        return (target<entry || target>=*code.bound) && (!image.has_entry() || target!=image.pe.entry_rva);
    }

    void observe(Iter it,const State &state,SavedPointers &saved,bool physical) {
        // The straight-line map is reset at joins, then discarded at
        // this transfer. The return projection uses the same snapshot.
        if (physical && acyclic && code.has_targets && !spills.stores.empty() && eligible() &&
            external(*it->second.direct)) spills.arguments(image,code,entry,it,saved);
        Site site{it};
        const auto add=[&](unsigned position,Pointer value) {
            if (!value.path || paths[value.path].result || (!paths[value.path].root && !value.load)) return;
            if (!stack.room() || site.stack.size()>=8) { stack.overflow=true; return; }
            site.stack.push_back({position,value});
        };
        for (unsigned i=0;i<site.values.size();++i) {
            const auto value=state[slot(args[i])];
            if (!value.path || paths[value.path].result) continue;
            if (paths[value.path].entry_slot) {
                if (physical) add(i+1,value);
            } else if ((value.path<=site.values.size() || value.load) && registers.room()) {
                site.values[i]={value.path,static_cast<std::int32_t>(value.offset)};
                site.registers=true;
            }
        }
        // CALL pushes the return address. A tail jump does not.
        if (physical) for (const auto &[cell,value]:saved) {
            if (cell.first!=ZYDIS_REGISTER_RSP || cell.second%8) continue;
            const auto pos=cell.second/8+(it->second.ins.mnemonic==ZYDIS_MNEMONIC_CALL ? 1 : 0);
            if (pos>=5 && pos<=64) add(static_cast<unsigned>(pos),value);
        }
        if (site.registers) ++registers.count;
        if (!site.stack.empty()) ++stack.count;
        if (site.registers || !site.stack.empty()) sites.push_back(std::move(site));
    }

    bool bind_registers(const Site &site,FieldCall &call) const {
        unsigned assigned=0,written=0,steps=6;
        bool clean=true;
        U32 first=Missing;
        setup(call.ip,steps,steps,[&](U32 ip,const FunctionOp &op,auto all) {
            const auto &ins=op.ins;
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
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
                    assigned|=bit;
            }
            if (clean) first=ip;
            return true;
        });
        if (!assigned) return false;
        unsigned child=0;
        bool any=false;
        for (unsigned i=0;i<site.values.size();++i) {
            const auto input=site.values[i];
            if (input.argument>site.values.size()) child=child ? Missing : i+1;
            else if (input.argument && (assigned&(1u<<slot(args[i])))) {
                call.inputs[i]=input;
                any=true;
            }
        }
        if (child && child!=Missing && (assigned&(1u<<slot(args[child-1])))) {
            const auto input=site.values[child-1];
            auto before=call.ip;
            const auto observed=[&](U32 load) {
                if (load<first || load>=before) return false;
                before=load;
                return true;
            };
            if (loaded_object(input.argument,4,paths,fields,children,observed)) {
                object(call,child,input.argument);
                call.inputs[child-1].offset=input.offset;
            }
        }
        return any || call.object_input;
    }

    // A non-null guard can separate a child load and its transfer.
    // Demand the same first link along every incoming path. Any
    // possibly aliasing store, call or secondary entry kills it.
    bool carried(Pointer value,U32 ip) const {
        const auto parent=paths[value.path].parent;
        if (!acyclic || !value.load || parent==Missing || fields[parent].first_read!=value.load) return false;
        const auto &cfg=function_cfg(image,code);
        if (cfg.has_extra_entry(entry)) return false;
        auto to=cfg.index_at(ip);
        using Step=BraunSSA::Step;
        unsigned rows=48,steps=3*rows; // One instruction and up to two direct edges per row.
        const auto observed=[&](U32 load) {
            const auto from=cfg.index_at(load);
            if (from==Missing || to==Missing) return false;
            const BraunSSA source(cfg,entry,to,steps,[&](unsigned pos) {
                if (!rows) return Step::Barrier;
                --rows;
                const auto &line=cfg.instructions[pos];
                const auto &op=code.ops.at(line.ip);
                if (line.flow==Flow::Call || op.non_branch_entry || op.remote_label || unknown_effect(op.ins))
                    return Step::Barrier;
                const auto micro=micro_op(image,code,line.ip,op);
                if (!micro) return Step::Barrier;
                for (const auto &v:micro.operands) {
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                    // Even a fixed RSP store can extend into the caller's
                    // incoming slots. The whole write must stay private.
                    if (!frame_slot(v,op.ins.address_width) || bit_string_index(op.ins,op.ops) ||
                        code.ops.size()>8192 || !v.size || v.size>512 || v.size%8 ||
                        (v.mem.base==ZYDIS_REGISTER_RBP && v.size>64)) return Step::Barrier;
                    if (!spills.area) spills.area=LocalArea::find(image,code,entry);
                    if (!spills.area->contains(v.mem.base,v.mem.disp.value,v.size/8)) return Step::Barrier;
                }
                return pos==from ? Step::Write : Step::Pass;
            });
            to=from;
            return !source.bounded() && source[source.root()].kind==BraunSSA::Kind::Write;
        };
        return loaded_object(value.path,4,paths,fields,children,observed);
    }
    void object(FieldCall &call,unsigned position,unsigned index) const {
        call.object=paths[index].text;
        call.depth=paths[index].depth;
        call.object_input=position;
    }
    bool bind_stack(const Site &site,FieldCall &call) const {
        for (const auto &[position,value]:site.stack) {
            const auto &path=paths[value.path];
            const auto offset=static_cast<std::int32_t>(value.offset);
            if (path.root) {
                if (value.path>4 && !path.entry_slot) continue;
                call.stack.push_back({position,{path.entry_slot ? path.entry_slot : value.path,offset}});
            } else if (!call.object_input && carried(value,call.ip)) {
                object(call,position,value.path);
                call.stack.push_back({position,{0,offset}});
            }
        }
        return !call.stack.empty();
    }

    void append(bool physical) {
        const auto &group=physical ? stack : registers;
        auto &calls=code.field_calls;
        if (!group.count || (!physical && !calls.empty()) || !eligible()) return;
        const auto original=calls.size();
        for (const auto &site:sites) {
            if (physical ? site.stack.empty() : !site.registers) continue;
            const auto target=*site.op->second.direct;
            if (!external(target)) continue;
            FieldCall call{entry,site.op->first,target};
            if (physical) {
                if (!win_transfer_target(image,target,4096) || !bind_stack(site,call)) continue;
            } else if (!bind_registers(site,call) || !win_transfer_target(image,target,384)) continue;
            // Only one unshared register site can acquire this site's
            // stack mapping. A child has its own type and depth checks.
            const auto split=calls.begin()+original;
            if (physical && !call.object_input) {
                const auto existing=std::find_if(calls.begin(),split,[&](const FieldCall &c) {
                    return c.ip==call.ip && c.sites==1 && c.target==target;
                });
                if (existing!=split) {
                    existing->stack=std::move(call.stack);
                    continue;
                }
            }
            const auto prior=std::find_if(split,calls.end(),[&](const FieldCall &c) {
                return c.target==target && c.inputs==call.inputs && c.stack==call.stack &&
                       c.object_input==call.object_input && c.object==call.object;
            });
            if (prior!=calls.end()) {
                ++prior->sites;
                prior->ip=std::min(prior->ip,call.ip);
            } else if (calls.size()-original<8) {
                call.additional=physical;
                calls.push_back(std::move(call));
            } else { code.field_limit=true; break; }
        }
        if (group.overflow && !calls.empty()) code.field_limit=true;
    }

    // Instantiate the callee's formal return with exact pre-CALL values.
    Pointer resolve(Iter it,const State &state,const SavedPointers &saved,PointerEffects &pointers) {
        const auto &[ip,op]=*it;
        if (!budget || !op.direct || op.destination || op.no_return || op.ins.operand_width!=64 ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative ||
            !return_use(std::next(it),code.ops.end())) return {};
        --budget;
        const auto target=*op.direct;
        if (!eligible() || !external(target)) return {};
        const auto result=pointers.project(image,target,work).returned;
        if (!result) return {};
        Pointer source;
        if (result.input<=4) source=state[slot(args[result.input-1])];
        else {
            const auto cell=saved.find({ZYDIS_REGISTER_RSP,8*(result.input-1)});
            if (cell==saved.end()) return {};
            source=cell->second;
        }
        const auto &root=paths[source.path];
        if (!source.path || root.result || !root.addressable() || (root.depth>=4 && result.load)) return {};
        if (!root.root && !carried(source,ip)) return {};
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

std::string scaled_index(const ZydisDecodedOperand &v) {
    if (v.mem.index==ZYDIS_REGISTER_NONE) return {};
    std::string text="["+std::string(ZydisRegisterGetString(v.mem.index));
    if (v.mem.scale>1) text+="*"+std::to_string(v.mem.scale);
    return text+"]";
}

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
    std::vector<ArrayWalk> walks;
    FieldInputs graph;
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
                    index=scaled_index(v);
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

    void collect(Field &f,const Path &path,bool legacy) {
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
        rows.push_back({f.ip,note(f,path,legacy)+(probe==Probe::Initial ? " (first pass)" : " (if saved args intact)")});
        rows.back().field=NativeLine::Field::Conditional;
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
        if (track_results && (unknown_effect(op.ins) ||
            (op.ins.meta.category==ZYDIS_CATEGORY_CALL && op.destination))) track_results=false;
        if (project_bases && (unknown_effect(op.ins) || op.ins.meta.category==ZYDIS_CATEGORY_CALL ||
            op.ins.meta.category==ZYDIS_CATEGORY_COND_BR || op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR))
            project_bases=false;
    }
    if (fallthrough!=Missing) show_stores=false;
    FieldInputs local_graph;
    auto &loops=loop ? loop->graph : local_graph;
    auto order=initial || listing ? std::vector<Iter>{} : loops.arrange(image,code,entry,retry.has_value());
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
                             element_record(root,walk.index,walk.stride),Missing,0,false,false,0,root.layout,0,{},initial.path,walk.stride});
        } else heads.emplace(walk.head,id);
        arrays.push_back({walk.base,walk.index,path,walk.stride});
        for (U32 ip:walk.accesses) {
            auto [it,inserted]=elements.emplace(ip,id);
            if (!inserted) it->second=Missing;
        }
    }

    const auto bind_arrays=[&](U32 ip,const State &initial) {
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
                             false,false,0,path.layout,path.entry_slot,path.result,pointer.path,array.stride});
        }
    };

    std::optional<U32> next=entry;
    // Keep straight-line copies cheap. After a join, use a separate
    // bounded proof for exact input spills rather than trusting one arm.
    SavedPointers saved;
    InputSpills spills;
    // One loaded object can be delegated by an otherwise trivial wrapper.
    // Save register provenance only. Discovery runs for fields queries.
    struct Handoff { U32 ip,target; unsigned input,prior_fields; Pointer value; };
    Handoff child_call{};
    FieldTransfers transfers{{image,entry,code},paths,fields,children,spills,!code.back_edge || !order.empty()};
    unsigned getter_calls=16;
    bool wrapper=!go && !via && !code.inferred && code.ops.size()<=48 && !code.back_edge &&
                 code.partial.empty() && code.jumps.empty() && code.switches.empty();
    bool frame=false,tried_anchor=false;
    unsigned call_budget=64,stack_call_budget=16,transfer_limit=8;
    std::optional<State> fixed;
    const bool split=!go && image.is_elf() && (code.ops.begin()->first!=entry ||
        (code.bound && code.ops.rbegin()->first>=*code.bound));
    if (listing) {
        listing->order.clear();
        loops.prepare(image,code,entry,state,order,initial,listing);
        if (!loops.active()) return;
    } else if (initial || split) {
        loops.prepare(image,code,entry,state,order,initial);
        if (!loops.active()) {
            if (initial) return;
            loop=nullptr;
        }
    }
    if (!loops.active() && order.empty() && code.ops.begin()->first!=entry && code.ops.contains(entry)) {
        // A split loop has no topological order. Seed the real entry with
        // the external input, then prove invariants over the entire graph.
        // Walking addresses from the first cold block with live arguments
        // would invent origins there and lose them at the actual entry.
        loops.seed(entry,state);
        fixed.emplace(loops.stable(image,code,entry,code.ops.begin()->first,nullptr,paths));
        state={};
        next.reset();
    }
    std::optional<State> normal;
    auto cursor=code.ops.begin();
    const auto count=listing ? listing->order.size() : order.empty() ? code.ops.size() : order.size();
    for (std::size_t n=0;n<count;++n) {
        const auto current=listing ? listing->cached[listing->order[n]] : order.empty() ? cursor++ : order[n];
        const auto ip=listing ? listing->source.ops[listing->order[n]].ip : current->first;
        const bool adjacent=next==ip;
        if (loops.active()) {
            const bool start=n==loops.next_block();
            const bool target=loops.enter(n,state,bases);
            if (initial && !heads.empty()) bind_arrays(ip,state);
            if (!adjacent || target) {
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
        }
        auto *at=listing ? listing->at(listing->order[n]).op : &current->second;
        if (!at) return;
        auto &op=*at;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (const auto row=loops.active() ? std::nullopt :
                loops.join(code,entry,ip,n,!order.empty(),state,bases,normal)) {
            saved.clear();
            frame=false;
            if (row->external) {
                // Only reads through intact input roots belong to the
                // ordinary path. Never load a new root or name an operand
                // from this projection, including on a one-hop transfer.
                if (row->landing && !replay && (!row->count || row->input) &&
                    (!via || (extra && !via->depth && !via->object_input && via->stack.empty() &&
                              code.partial.empty() && code.bound && !code.inferred))) {
                    if (adjacent) {
                        normal=state;
                        if (row->input) merge(*normal,*row->input,nullptr);
                    } else if (row->input) normal=*row->input;
                    if (normal) for (auto &p:*normal) if (!p.input_base(paths)) p={};
                }
                state={};
            } else {
                // A rotated loop may enter via the taken edge.
                if (row->count==1 && (row->input || adjacent)) bind_arrays(ip,row->input ? *row->input : state);
                if (row->missing) {
                    if (!fixed && order.empty() && code.ops.begin()->first==entry) {
                        fixed.emplace(loops.stable(image,code,entry,ip,adjacent ? &state : nullptr,paths));
                        if (untyped_body && !loops.changed() && adjacent && row->count==1 && !row->input)
                            cas=retry_write(image,code,ip,state);
                    }
                    unsigned candidates=0,stack_inputs=0;
                    if (adjacent && !row->input)
                        for (unsigned i=0;i<state.size();++i) if (state[i].path)
                            (paths[state[i].path].entry_slot ? stack_inputs : candidates)|=1u<<i;
                    auto live=candidates ? invariant_registers(image,code,ip,row->count,candidates) : 0;
                    if (stack_inputs) live|=invariant_registers(image,code,ip,row->count,stack_inputs);
                    const auto changed=loops.changed();
                    for (unsigned i=0;i<state.size();++i) if (!(live&(1u<<i))) {
                        const bool intact=fixed && changed && !(changed&(1u<<i));
                        state[i]=intact ? (*fixed)[i] : Pointer{};
                    }
                } else if (!row->input) state={};
                else if (adjacent) merge(state,*row->input,bases);
                else state=*row->input;
            }
        } else if (!loops.active() && !adjacent) {
            state={};
            saved.clear();
            frame=false;
        }
        next=ip+ins.length;
        if (normal && (op.non_branch_entry || op.remote_label || unknown_effect(ins) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL)) normal.reset();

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
            if (normal && (*normal)[base].path) {
                const auto p=(*normal)[base];
                if (v.mem.index!=ZYDIS_REGISTER_NONE && (v.mem.index==v.mem.base || slot(v.mem.index)>=16)) continue;
                const auto delta=p.offset+v.mem.disp.value;
                if (delta>=INT32_MIN && delta<=INT32_MAX &&
                    v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.size && v.size<=512 && !(v.size%8) &&
                    v.actions==ZYDIS_OPERAND_ACTION_READ && direct_access(ins,v)) {
                    auto address=paths[p.path].address()+scaled_index(v)+displacement(delta);
                    auto line=access_line(ip,std::move(address),v);
                    line.text+=" [normal path]";
                    (extra ? extra->rows : output).push_back(std::move(line));
                }
                continue;
            }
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
            // The stride is only half the proof. Until the current view
            // has also established a base, retain the ordinary field and
            // allow the first iteration to recover the missing input.
            auto a=elements.find(ip);
            if (a!=elements.end() && a->second!=Missing && !arrays[a->second].path)
                a=elements.end();
            if (loop && !initial && !ptr.path && !ptr.joined && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                a==elements.end() && v.size && v.size<=512 && v.size%8==0)
                loop->unresolved=true;
            auto origin=ptr.path;
            auto displacement_bytes=v.mem.disp.value;
            if (ptr.joined && (v.mem.base==ZYDIS_REGISTER_RSP ||
                (ins.encoding==ZYDIS_INSTRUCTION_ENCODING_EVEX && ins.avx.mask.reg>=ZYDIS_REGISTER_K1 &&
                 ins.avx.mask.reg<=ZYDIS_REGISTER_K7))) continue;
            if (a!=elements.end() && a->second!=Missing) {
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
                    const auto index=scaled_index(v);
                    if (ptr.joined) {
                        if (!state[slot(v.mem.index)].joined)
                            extra->shared(image,code,current,ip,joined,ptr,ptr.offset+displacement_bytes,
                                          v,index,paths);
                        continue;
                    }
                    const auto base=ptr.path;
                    ptr.path=static_cast<unsigned>(paths.size());
                    paths.push_back({path.address()+index,{},path.parent,path.depth,false,false,0,nullptr,
                                     path.entry_slot,path.result,base,v.mem.scale,true});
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
                v.mem.index==ZYDIS_REGISTER_NONE && !spills.stores.empty())
                spills.input_writes.insert(ip);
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
            transfers.observe(current,state,saved,!listing);
        }
        // Wrappers often pass a pointer on without touching it. Save just
        // the live input registers at a direct transfer. Discovery of the
        // callee is deferred to an explicit fields query. Return-object
        // accesses in the caller say nothing about the forwarded inputs.
        if (!replay && !go && !via && (!input_fields || input_slots.recovered() || code.layout_evidence) &&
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
                if (code.layout_evidence && (arg.load || arg.joined || arg.offset<INT32_MIN || arg.offset>INT32_MAX)) continue;
                call.inputs[i]={arg.path,static_cast<std::int32_t>(arg.offset)};
                any=true;
            }
            if (any) {
                if (code.layout_evidence) code.layout_evidence->transfer(call,{});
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
            if (!via && !listing && !replay && !code.back_edge && code.partial.empty() &&
                code.switches.empty() && code.jumps.empty())
                loops.local_call(ip,op,state,paths);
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
                transfers.resolve(current,state,saved,input_slots.pointers) : Pointer{};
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

        Pointer moved{},carried{};
        const bool assign=ins.operand_count_visible>=2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                          (op.ops[0].size==64 || (op.ops[0].size==32 && m==ZYDIS_MNEMONIC_MOV)) &&
                          slot(op.ops[0].reg.value)<16;
        if (assign) {
            const auto &src=op.ops[1];
            if (m==ZYDIS_MNEMONIC_MOV && src.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(src.reg.value)<16) {
                moved=state[slot(src.reg.value)];
                if (normal && src.size==64 && op.ops[0].size==64 && op.ops[0].reg.value!=ZYDIS_REGISTER_RSP)
                    carried=(*normal)[slot(src.reg.value)];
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
        const bool ordinary_writes=normal || !saved.empty() || std::ranges::any_of(state,&Pointer::tracked);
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
                normal.reset();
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
                    if (normal) (*normal)[r]={};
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
                        slot(op.ops[1].reg.value)<16 &&
                        (v.mem.base!=ZYDIS_REGISTER_RBP || !spills.area || spills.area->anchor==Missing ||
                         spills.area->contains(v.mem.base,offset))) {
                        const auto ptr=state[slot(op.ops[1].reg.value)];
                        if (ptr.path) saved[{base,offset}]=ptr;
                        const auto &path=paths[ptr.path];
                        const bool eligible=(path.root && (!ptr.load || path.result)) ||
                            (ptr.load && path.parent!=Missing && paths[fields[path.parent].path].root);
                        if (!adjusted && ptr.path && eligible && path.addressable())
                            spills.remember(ip,v.mem.base,offset,ptr);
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
        if (normal) {
            if (carried.path) (*normal)[slot(op.ops[0].reg.value)]=carried;
            else if (std::ranges::none_of(*normal,&Pointer::tracked)) normal.reset();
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
        if (loop || (extra && extra->retry_homes)) extra->collect(field,paths[field.path],image.legacy_text);
        if (replay) continue;
        const auto &path=paths[field.path];
        auto text=note(field,path,image.legacy_text);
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
        if (show_values) assignments.append(transfers,field,text,paths,fields,via!=nullptr);
        if (show_checks) integer_uses.append(text,id,field);
        output.push_back({field.ip,std::move(text)});
        output.back().field=field.overlap || field.storage ? NativeLine::Field::Conflicting :
            field.choices.empty() ? NativeLine::Field::Observed : NativeLine::Field::Conditional;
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
            else transfers.append(false);
            return;
        }
        const auto ptr=child_call.value;
        const auto &path=paths[ptr.path];
        // Only the loads leading up to the transfer must form this chain.
        // Reading a different field after it returns cannot alter the
        // transferred pointer. Still reject any repeated or overlapping use
        // of a link in the chain, even on the continuation.
        if (!loaded_object(ptr.path,inputs.size(),paths,fields,children,[](U32){ return true; })) return;
        auto &call=code.field_calls.emplace_back(entry,child_call.ip,child_call.target);
        call.object=path.text;
        call.record=path.record;
        call.depth=path.depth;
        call.object_input=child_call.input;
        call.inputs[child_call.input-1].offset=static_cast<std::int32_t>(ptr.offset);
        if (code.layout_evidence && ptr.offset>=INT32_MIN && ptr.offset<=INT32_MAX)
            code.layout_evidence->transfer(call,discovery::LayoutEvidence::object(ptr.path,unsigned(inputs.size()),paths,fields));
    };
    register_transfers();
    transfers.append(true);
    if (code.layout_evidence && !go && !via)
        code.layout_evidence->capture(unsigned(inputs.size()),paths,fields);
}
} // namespace dfa::native
