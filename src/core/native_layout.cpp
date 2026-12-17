#include "native_project.hpp"
#include "native_callsite.hpp"
#include "native_integer.hpp"
#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_field_index.hpp"
#include "native_field_listing.hpp"
#include "native_slot_writes.hpp"
#include "native_stride.hpp"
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

// A numeric scalar operation is evidence about the memory operand,
// not its declared type. A move may copy bits, a packed operation may
// broadcast, and a conversion from an integer has a non-FP source.
unsigned float_source(ZydisMnemonic m) {
    switch (m) {
#define BOTH(name) case ZYDIS_MNEMONIC_##name: case ZYDIS_MNEMONIC_V##name:
    BOTH(ADDSS) BOTH(SUBSS) BOTH(MULSS) BOTH(DIVSS)
    BOTH(MINSS) BOTH(MAXSS) BOTH(SQRTSS)
    BOTH(CVTSS2SD) BOTH(CVTSS2SI) BOTH(CVTTSS2SI) return 32;
    BOTH(ADDSD) BOTH(SUBSD) BOTH(MULSD) BOTH(DIVSD)
    BOTH(MINSD) BOTH(MAXSD) BOTH(SQRTSD)
    BOTH(CVTSD2SS) BOTH(CVTSD2SI) BOTH(CVTTSD2SI) return 64;
#undef BOTH
    default: return scalar_compare_width(m);
    }
}

// Only a direct memory operation witnesses a mask on this storage.
// Do not follow a register value, infer a bit-field or widen a partial
// access. The encoded immediate may be shorter than the memory operand.
std::optional<std::uint64_t> memory_mask(const FunctionOp &op) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    const bool test=m==ZYDIS_MNEMONIC_TEST;
    if (!test && m!=ZYDIS_MNEMONIC_AND && m!=ZYDIS_MNEMONIC_OR && m!=ZYDIS_MNEMONIC_XOR) return {};
    const auto &dst=op.ops[0];
    if (ins.operand_count_visible!=2 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || dst.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
        dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        dst.mem.index!=ZYDIS_REGISTER_NONE ||
        dst.actions!=(test ? ZYDIS_OPERAND_ACTION_READ : ZYDIS_OPERAND_ACTION_READWRITE)) return {};
    for (unsigned i=0;i<ins.raw.prefix_count;++i) {
        const auto p=ins.raw.prefixes[i].value;
        if (p!=0x66 && (p<0x40 || p>0x4f)) return {}; // e.g. LOCK, segment overrides
    }
    const auto &imm=ins.raw.imm[0];
    const unsigned bits=dst.size,from=imm.size;
    if ((bits!=8 && bits!=16 && bits!=32 && bits!=64) ||
        (from!=(bits==64 ? 32 : bits) && (test || from!=8))) return {};
    const auto encoded=UINT64_MAX>>(64-from);
    auto mask=(imm.is_signed ? static_cast<std::uint64_t>(imm.value.s) : imm.value.u) & encoded;
    // Group-1 imm8 and all r/m64 imm32 forms sign-extend, including TEST.
    if (from<bits && mask>>(from-1)) mask|=~encoded;
    return mask & (UINT64_MAX>>(64-bits));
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
    U32 other=Missing,floating=Missing;
    ZydisMnemonic operation=ZYDIS_MNEMONIC_INVALID;
    struct Mask { std::uint64_t value; U32 ip; ZydisMnemonic op; unsigned sites=1; };
    unsigned omitted_masks=0;
    std::unique_ptr<std::vector<Mask>> masks;

    void observe(U32 ip,const FunctionOp &op,unsigned operand) {
        const auto m=op.ins.mnemonic;
        const auto &dst=op.ops[0];
        if (operand==1 && dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size>op.ops[1].size &&
            (m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVZX) &&
            (dst.size==16 || dst.size==32 || dst.size==64)) {
            auto &sites=m==ZYDIS_MNEMONIC_MOVZX ? zero : sign;
            auto &first=sites[dst.size==16 ? 0 : dst.size==32 ? 1 : 2];
            first=std::min(first,ip);
        } else if (operand && (op.ops[operand].size==32 || op.ops[operand].size==64) &&
                   (op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX) &&
                   op.ops[operand].size==float_source(m)) {
            if (ip<floating) {
                floating=ip;
                operation=m;
            }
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

    void append(std::string &text,U32 first,bool extension_sites_only=false) const {
        bool annotated=extension_sites_only;
        auto use=[&](U32 site,View label,unsigned bits) {
            if (site==Missing) return;
            text+=annotated ? "; " : " ";
            text+=label;
            if (bits) text+=std::to_string(bits);
            if (extension_sites_only || site!=first) text+=" @+"+hex_rva(site);
            annotated=true;
        };
        for (unsigned i=0;i<sign.size();++i) {
            use(sign[i],"sign-extended to ",16u<<i);
            use(zero[i],"zero-extended to ",16u<<i);
        }
        if (extension_sites_only) return;
        if (floating!=Missing) {
            if (operation==ZYDIS_MNEMONIC_CVTSI2SS) use(floating,"i32 converted to f32",0);
            else use(floating,"f"+std::to_string(float_source(operation))+" input to "+ZydisMnemonicGetString(operation),0);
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

// A masked move has a nominal memory width, not a known count of
// accessed bytes. Tie the mask and lane size to the original instruction.
// Merge/zero describes the load destination, not a store.
struct MaskedMoves {
    struct Site { U32 ip; unsigned bits; Reg mask; bool write,zero,vector_mask=false; };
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

    void add_vex_store(unsigned id,U32 ip,const FunctionOp &op) {
        const auto &ins=op.ins;
        if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX || ins.opcode_map!=ZYDIS_OPCODE_MAP_0F38 ||
            ins.operand_count!=3 || ins.operand_count_visible!=3) return;
        unsigned bits=0;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_VMASKMOVPS: case ZYDIS_MNEMONIC_VPMASKMOVD: bits=32; break;
        case ZYDIS_MNEMONIC_VMASKMOVPD: case ZYDIS_MNEMONIC_VPMASKMOVQ: bits=64; break;
        default: return;
        }
        const auto &mem=op.ops[0],&mask=op.ops[1],&value=op.ops[2];
        if (mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            mem.actions!=ZYDIS_OPERAND_ACTION_WRITE || mem.size!=ins.avx.vector_length ||
            (mem.size!=128 && mem.size!=256) || mem.element_size!=bits ||
            mem.element_count!=mem.size/bits) return;
        const auto vector=[&](const auto &v) {
            if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.actions!=ZYDIS_OPERAND_ACTION_READ ||
                v.size!=mem.size || v.element_size!=bits || v.element_count!=mem.element_count) return false;
            return ZydisRegisterGetClass(v.reg.value)==(mem.size==128 ? ZYDIS_REGCLASS_XMM : ZYDIS_REGCLASS_YMM);
        };
        if (!vector(mask) || !vector(value)) return;
        auto &g=observations[id];
        // Repeated use of a vector register is not the same mask value.
        // Keep the same bounded physical-site inventory as K-mask writes.
        if (++g.writes<=2) g.sites[g.used++]={ip,bits,mask.reg.value,true,false,true};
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
            text+=s.vector_mask ? ".sign}" : "}";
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
    bool addressable() const {return !input_bits || input_bits==64;}
    std::string address() const {return reference ? "(&"+text+")" : text;}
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
    // A join is never a definite path. Only the untyped fields query
    // consumes this index, never names, stack slots or call arguments.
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
std::string note(const Field &f,const Path &p,bool local_extensions=false) {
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
    // Overlap prevents a storage interpretation, not a proven extension
    // of a particular byte or word load. Explicitly retain its source site.
    if (!f.pointer && !f.storage && f.label.empty() &&
        (!f.overlap || (local_extensions && (f.bits==8 || f.bits==16))))
        f.uses.append(text,f.first_read,f.overlap);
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
                if (p.load) text+=" load@+0x"+hex_rva(p.load);
            }
        }
        text+=conditional ? ')' : '}';
        if (loads) text+=" "+paths[first.path].address();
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

// Recognize one closed, already decoded edge whose source cannot be reached.
// This does not rewrite the CFG. The Fields walk can omit its private,
// memory-free cold block from a pointer join without importing its address.
struct MaskedColdEdge { U32 branch,block,end,join; };
std::optional<MaskedColdEdge> masked_cold_edge(const Image &image,FunctionCode &code,Iter at) {
    const auto simple=[](const FunctionOp &op) {
        return !op.no_return && !op.non_branch_entry && !op.remote_label &&
            op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            !(op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_SEGMENT));
    };
    const auto sequential=[&](Iter from) {
        const auto to=std::next(from);
        if (to==code.ops.end() || std::uint64_t(from->first)+from->second.ins.length!=to->first ||
            to->second.incoming || !simple(to->second) || !falls(image,from->second)) return code.ops.end();
        return to;
    };
    const auto unique_target=[&](Iter from) {
        const auto &op=from->second;
        if (!op.destination || !op.direct) return code.ops.end();
        const auto to=code.ops.find(*op.direct);
        if (to==code.ops.end() || op.destination!=&to->second || to->second.incoming!=1 || !simple(to->second)) return code.ops.end();
        if (to!=code.ops.begin()) {
            const auto prev=std::prev(to);
            if (std::uint64_t(prev->first)+prev->second.ins.length==to->first && falls(image,prev->second))
                return code.ops.end();
        }
        return to;
    };
    const auto imm32=[](const FunctionOp &op,Reg reg) {
        return op.ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            op.ops[0].size==32 && op.ops[0].reg.value==reg &&
            op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
    };
    const auto &a=at->second;
    if (a.ins.mnemonic!=ZYDIS_MNEMONIC_AND || !simple(a) ||
        a.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(a.ops[0].reg.value)>=16 ||
        slot(a.ops[0].reg.value)==slot(ZYDIS_REGISTER_RSP) ||
        !imm32(a,a.ops[0].reg.value)) return {};
    const auto reg=a.ops[0].reg.value;
    const auto c=sequential(at);
    if (c==code.ops.end() || c->second.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || !imm32(c->second,reg)) return {};
    const auto eq=sequential(c);
    if (eq==code.ops.end() || eq->second.ins.mnemonic!=ZYDIS_MNEMONIC_JZ) return {};
    const auto above=sequential(eq);
    if (above==code.ops.end() || above->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNBE) return {};
    const auto target=unique_target(above);
    if (target==code.ops.end() || target->second.ins.mnemonic!=ZYDIS_MNEMONIC_CMP ||
        !imm32(target->second,reg)) return {};
    const auto ne=sequential(target);
    if (ne==code.ops.end() || ne->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ) return {};
    const auto cold=unique_target(ne);
    if (cold==code.ops.end() || cold->second.ins.mnemonic!=ZYDIS_MNEMONIC_LEA ||
        cold->second.ins.address_width!=64) return {};
    const auto exit=sequential(cold);
    if (exit==code.ops.end() || exit->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP ||
        !exit->second.direct || !exit->second.destination) return {};
    const auto mask=static_cast<U32>(a.ops[1].imm.value.u);
    const auto threshold=static_cast<U32>(c->second.ops[1].imm.value.u);
    const auto key=static_cast<U32>(target->second.ops[1].imm.value.u);
    auto x=mask;
    bool reaches_target=false;
    for (unsigned i=0;i<16;++i) {
        if (x>threshold) {
            if (x!=key) return {};
            reaches_target=true;
        }
        if (!x) return reaches_target ? std::optional{MaskedColdEdge{
            ne->first,cold->first,exit->first,*exit->second.direct}} : std::nullopt;
        x=(x-1)&mask;
    }
    return {};
}

bool unknown_effect(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_SYSCALL: case ZYDIS_CATEGORY_SYSRET: case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSTEM: case ZYDIS_CATEGORY_UINTR: case ZYDIS_CATEGORY_VTX:
    case ZYDIS_CATEGORY_SGX: return true;
    default: return false;
    }
}


// In the absence of unwind metadata, check the instructions actually
// reachable from the export. A case graph must already have been closed.
bool closed_leaf(const Image &image,const FunctionCode &code) {
    bool returns=false;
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
                if (!code.ops.contains(*op.direct)) return false;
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

bool exported_loop(const Image &image,U32 entry,const FunctionCode &code) {
    if (!code.partial.empty() || !code.jumps.empty() || code.ops.empty() || code.ops.begin()->first!=entry ||
        (!code.switches.empty() && !code.switch_edges_closed)) return false;
    const auto window=image.export_window(entry);
    if (!window || entry!=window->first) return false;
    const auto &[ip,op]=*code.ops.rbegin();
    return std::uint64_t(ip)+op.ins.length<=window->second && closed_leaf(image,code);
}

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
public:
    struct FirstIndex {
        U32 ip;
        unsigned block,operand,base,index,defined=0;
    };

private:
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
    std::vector<FirstIndex> first_indices;
    bool initial_acyclic=true;
    std::size_t block=0,after=0;
    FieldListing *listing=nullptr;
    bool cyclic=false;

    // Record the pre-write definition IDs of an ordinary SIB. The LEA
    // is a witness for its resulting address, never a memory access.
    void first_index(const FunctionOp &op,U32 ip,const Ids &ids) {
        if (first_indices.size()>=32 || op.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            op.ins.address_width!=64 || op.ins.operand_count_visible!=2 ||
            op.ins.attributes&ZYDIS_ATTRIB_HAS_LOCK || address_hint(op.ins) ||
            bit_string_index(op.ins,op.ops)) return;
        const unsigned i=op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY ? 0 : 1;
        const auto &v=op.ops[i];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.segment!=ZYDIS_REGISTER_DS ||
            v.mem.index==ZYDIS_REGISTER_NONE || v.mem.index==v.mem.base ||
            (v.mem.scale!=1 && v.mem.scale!=2 && v.mem.scale!=4 && v.mem.scale!=8)) return;
        const auto base=slot(v.mem.base),index=slot(v.mem.index);
        if (base>=16 || index>=16 || v.mem.base==ZYDIS_REGISTER_RSP || v.mem.base==ZYDIS_REGISTER_RBP ||
            v.mem.index==ZYDIS_REGISTER_RSP || v.mem.index==ZYDIS_REGISTER_RBP) return;
        const auto &dst=op.ops[0];
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
            if (i!=1 || v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                dst.actions!=ZYDIS_OPERAND_ACTION_WRITE || dst.size!=64 ||
                slot(dst.reg.value)>=16 || dst.reg.value==ZYDIS_REGISTER_RSP ||
                dst.reg.value==ZYDIS_REGISTER_RBP) return;
        } else if (v.mem.type!=ZYDIS_MEMOP_TYPE_MEM || v.actions!=ZYDIS_OPERAND_ACTION_READ ||
                   (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64)) return;
        first_indices.push_back({ip,static_cast<unsigned>(blocks.size()-1),i,ids[base],ids[index]});
    }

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
                if (p!=dst) {
                    if (dst<=i) initial_acyclic=false;
                    *keep++=to;
                    continue;
                }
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
    const FirstIndex *initial_index(U32 ip) const {
        const auto it=std::ranges::lower_bound(first_indices,ip,{},&FirstIndex::ip);
        return it!=first_indices.end() && it->ip==ip ? &*it : nullptr;
    }
    bool repeats_edge(U32 src,U32 dst) const {
        return std::ranges::binary_search(repeats,std::pair{src,dst});
    }
    std::size_t next_block() const { return after; }

    // The initial solve already removed edges back to dominators. Admit
    // the first physically adjacent loop body and at most one ordinary
    // transit block before it; never assume that transit has no effects.
    enum class InitialEdge { None, Transit, Head };
    InitialEdge initial_fallthrough(std::size_t n) const {
        if (n!=after || !block || block>2 || block>=schedule.size()) return InitialEdge::None;
        const auto from=schedule[block-1], to=schedule[block];
        const auto &pred=blocks[from], &head=blocks[to];
        if (pred.cut || head.cut || head.in.empty() || head.in.size()>2 ||
            std::ranges::count(pred.out,to)!=1 || std::ranges::count(head.in,from)!=1)
            return InitialEdge::None;
        if (block==1 && head.in.size()==1 && !head.branch_target && head.out.size()==1)
            return InitialEdge::Transit;
        if (!head.branch_target || head.in.size()!=2) return InitialEdge::None;
        const auto repeat=head.in.front()==from ? head.in.back() : head.in.front();
        const auto &out=blocks[repeat].out;
        return std::ranges::find(out,to)==out.end() ? InitialEdge::Head : InitialEdge::None;
    }

    void prepare(const Image &image,FunctionCode &code,U32 entry,std::span<const U32> labels,
                 const State &inputs,std::vector<Iter> &order,bool initial=false,FieldListing *full=nullptr,
                 bool first_zero=false) {
        first_indices.clear();
        initial_acyclic=true;
        first_zero=first_zero && initial && !full;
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
        std::vector<unsigned> zero_definitions;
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
            if (first_zero && (kind==ZYDIS_CATEGORY_CALL || op.no_return ||
                               op.non_branch_entry || op.remote_label ||
                               ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
                                !op.destination))) {
                first_zero=false;
                first_indices.clear();
            }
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
            if (first_zero) first_index(op,ip,b.effect);
            const bool record=first_zero && !first_indices.empty() && first_indices.back().ip==ip;
            const bool zero=first_zero && zero_definitions.size()<128 &&
                fixed_width::full_literal(ins,op.ops)==0;
            for (const auto &v:all) {
                if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto r=slot(v.reg.value);
                if (r<16) {
                    b.effect[r]=fresh++;
                    if (zero && &v==all.data() && !(v.actions&ZYDIS_OPERAND_ACTION_CONDWRITE))
                        zero_definitions.push_back(b.effect[r]);
                }
            }
            if (copy) b.effect[slot(op.ops[0].reg.value)]=from;
            if (record && ins.mnemonic==ZYDIS_MNEMONIC_LEA)
                first_indices.back().defined=b.effect[slot(op.ops[0].reg.value)];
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
        if (!active() || !initial_acyclic) first_indices.clear();
        // A use of an input register resolves to this block's exact
        // definition, or zero when any first-pass predecessor disagrees.
        auto keep=first_indices.begin();
        for (auto w:first_indices) {
            const auto &b=blocks[w.block];
            if (!b.reached || b.cut) continue;
            auto resolved=[&](unsigned id) {return id && id<=16 ? b.input[id-1] : id;};
            w.base=resolved(w.base);
            w.index=resolved(w.index);
            if (w.base && std::ranges::binary_search(zero_definitions,w.index)) *keep++=w;
        }
        first_indices.erase(keep,first_indices.end());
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
    unsigned active=0;
    auto propose=[&](const State &s) {
        for (unsigned n=0;n<s.size();++n) if (!seed[n].path && s[n].path && n!=slot(ZYDIS_REGISTER_RSP)) {
            const auto &path=paths[s[n].path];
            if ((!path.root && path.parent==Missing) || !path.addressable()) continue;
            seed[n]=s[n];
            active|=1u<<n;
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
    unsigned probes=64;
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
                if (fresh) callee->second=preserved_call_registers(image,ip,op,active,probes);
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
    static constexpr Id mixed=65,address=66;
    struct Values {
        std::array<Id,capacity> cells{};
        std::array<Id,16> regs{};
        // Each bit denotes the original declared pointer in ABI slots
        // 5..64. A replacement from a different input needs its own cell.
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
    std::vector<unsigned> declared;
    Values initial;
    std::array<I64,capacity> offsets{8,16,24,32};
    unsigned count=4;
    struct Leaf { U32 target; bool safe; };
    std::array<Leaf,16> leaves;
    unsigned leaf_count=0;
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
    bool tried=false,used=false,with_unwind=false,possible=false;
    unsigned aliased=0,candidates=0;
    const bool assume_homes;

    I64 base_of(Reg r,const Values &in) const {
        if (r==ZYDIS_REGISTER_RSP) return sp;
        if (r==ZYDIS_REGISTER_RBP) return bp;
        const auto i=slot(r);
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
        if (at<0 || !declared.empty()) for (unsigned n=4;n<count;++n) if (offsets[n]==at) return n;
        return capacity;
    }
    bool argument_cell(I64 at) const {
        return at>=40 && at%8==0 && static_cast<std::size_t>(at/8)<=declared.size() && declared[at/8-1];
    }
    Id read(const Values &in,I64 at) const {
        if (in.incoming && at>=40 && at<=512 && at%8==0 && ((in.incoming>>(at/8-5))&1))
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
        const auto src=slot(v[1].reg.value);
        if (src>=initial.regs.size() || src==slot(ZYDIS_REGISTER_RSP) ||
            (bp!=absent && src==slot(ZYDIS_REGISTER_RBP))) return false;
        // Argument setup can be interleaved with the saves. A narrow
        // move consumes the original destination, including high bytes.
        if (v[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto dst=slot(v[0].reg.value);
            if (dst>=initial.regs.size() || dst==slot(ZYDIS_REGISTER_RSP) || dst==slot(ZYDIS_REGISTER_RBP))
                return false;
            initial.regs[dst]=v[0].size==64 ? initial.regs[src] : 0;
            return true;
        }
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
                if (stack(v.reg.value) && !(i==1 && mov && value>=address)) return {};
                if (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) out.regs[r]=0;
            }
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            const auto at=coordinate(v,ins.address_width,in,lea);
            if (at==absent && (stack(v.mem.base) || stack(v.mem.index))) return {};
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
                out.incoming=0;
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
    // entry and an explicit pointer declaration. Require a closed set of
    // direct edges, ordinary returns and an unchanged stack coordinate.
    bool declared_leaf(const Image &image,U32 entry,const FunctionCode &code) const {
        if (declared.empty() || !code.inferred || code.bound || code.ops.size()>64 ||
            !code.jumps.empty() || !code.switches.empty() ||
            !std::ranges::binary_search(image.executable_exports(),entry)) return false;
        return closed_leaf(image,code);
    }
    bool analyze(const Image &image,U32 entry,FunctionCode &code,const LoopInputs *first) {
        if (code.ops.size()>8192 || !code.partial.empty() ||
            code.windowed || code.resume_rva || code.ops.begin()->first!=entry ||
            (image.has_entry() && image.pe.entry_rva==entry) ||
            !windows_user_subsystem(image.pe.subsystem)) return false;
        const auto &[last,tail]=*code.ops.rbegin();
        const auto bound=code.bound.value_or(last+tail.ins.length);
        if (bound<=last || ((!code.bound || code.inferred) && !declared_leaf(image,entry,code))) return false;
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
        if (!initial.incoming && !initial.replaced && !candidates && std::none_of(it,code.ops.end(),[](const auto &item) {
            const auto &op=item.second;
            return op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ops[0].size==64 &&
                   frame_slot(op.ops[0],op.ins.address_width) && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER;
        })) return false;
        if (!code.inferred) {
            const auto owner=image.runtime_piece(entry);
            if (!owner || owner->entry!=entry || owner->begin!=entry || owner->end!=bound) return false;
            with_unwind=owner->win64_unwind;
        }
        if (assume_homes && !with_unwind) return false;
        if (!with_unwind || assume_homes) first=nullptr;
        // A stack read can also be a saved register or an incoming scalar.
        // With no initial spill, skip building a graph if the first run
        // already loses all origins. Until the first save there is no
        // pointer reload to answer. Preserve incoming labels for the solver.
        const bool saved=initial.replaced || initial.incoming;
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
            sites.push_back({&it->second,{},it->first});
        }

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
    WinInputSlots(const State &entry,bool assume) : assume_homes(assume) {
        for (unsigned i=0;i<4;++i) {
            const auto reg=slot(arguments[i]);
            inputs[i]=entry[reg];
            if (inputs[i].path) initial.regs[reg]=static_cast<Id>(i+1);
        }
    }
    void declare(unsigned position,unsigned path) {
        // position is zero-based and includes floating argument slots.
        declared.resize(position+1);
        declared[position]=path;
        initial.incoming|=std::uint64_t(1)<<(position-4);
    }
    // Cheap trigger for loads via a nonvolatile frame-address copy. An
    // actual address must still be proved independently on every edge.
    void observe(const FunctionOp &op) {
        const auto m=op.ins.mnemonic;
        if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA) || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=64 ||
            op.ops[0].reg.value==ZYDIS_REGISTER_RBP || op.ops[0].reg.value==ZYDIS_REGISTER_RSP) return;
        const auto &src=op.ops[1];
        const auto base=m==ZYDIS_MNEMONIC_LEA && src.type==ZYDIS_OPERAND_TYPE_MEMORY ? src.mem.base :
                        src.type==ZYDIS_OPERAND_TYPE_REGISTER ? src.reg.value : ZYDIS_REGISTER_NONE;
        if (base==ZYDIS_REGISTER_RSP || base==ZYDIS_REGISTER_RBP || (candidates&(1u<<slot(base))))
            candidates|=1u<<slot(op.ops[0].reg.value);
    }
    bool candidate(const ZydisDecodedOperand &v) const {
        return candidates && v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.index==ZYDIS_REGISTER_NONE &&
               (candidates&(1u<<slot(v.mem.base)));
    }
    Pointer reload(const Image &image,U32 entry,FunctionCode &code,U32 ip,const ZydisDecodedOperand &v,
                   const LoopInputs *first) {
        if (v.mem.disp.value%8) return {};
        if (!tried) {
            tried=true;
            if (!analyze(image,entry,code,first)) sites.clear();
        }
        if (sites.empty()) return {};
        const auto it=std::ranges::lower_bound(sites,ip,{},&Site::ip);
        if (it==sites.end() || it->ip!=ip || it->op->non_branch_entry || !it->seen) return {};
        const auto at=coordinate(v,it->op->ins.address_width,it->in);
        const auto id=read(it->in,at);
        if (it->in.phase!=Values::Live || !id || id>=mixed) {
            // This is only a cost filter. The replay checks every path
            // again, including actual overwrites and address escapes. A
            // loop may have lost all its inputs on the ordinary pass.
            if (with_unwind && (aliased&(1u<<index(at)))) possible=true;
            return {};
        }
        if (code.inferred && id<=4) return {};
        // A conditional read by itself cannot justify expanding callees.
        if (it->op->ins.mnemonic==ZYDIS_MNEMONIC_MOV) used=true;
        return id<=4 ? inputs[id-1] : Pointer{declared[id-1]};
    }
    bool recovered() const { return used; }
    bool may_use_home() const { return possible; }
};

// A nested argument must follow actual, unambiguous pointer loads. For
// nontrivial callers require the entire chain to have been sampled in a
// store-free part of the setup block immediately preceding the transfer.
bool loaded_object(unsigned path,std::size_t roots,std::span<const Path> paths,std::span<const Field> fields,
                   const std::map<unsigned,unsigned> &children,U32 first=0,U32 before=Missing) {
    while (path>roots) {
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
    void observe(Iter it,const State &state) {
        const auto &op=it->second;
        if (!op.direct || op.destination || op.no_return || op.ins.operand_width!=64 ||
            op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || !op.ins.raw.imm[0].is_relative) return;
        Site site{it};
        bool any=false;
        for (unsigned i=0;i<site.values.size();++i) {
            const auto value=state[slot(args[i])];
            if (!value.path || (value.path>site.values.size() && !value.load)) continue;
            site.values[i]={value.path,static_cast<std::int32_t>(value.offset)};
            any=true;
        }
        if (!any) return;
        if (sites.size()==32) overflow=true;
        else sites.push_back(site);
    }
    void append(const Image &image,U32 entry,FunctionCode &code,std::span<const Path> paths,
                std::span<const Field> fields,const std::map<unsigned,unsigned> &children) const {
        if (sites.empty() || !code.field_calls.empty() || !code.bound ||
            (image.has_entry() && entry==image.pe.entry_rva) || !windows_user_subsystem(image.pe.subsystem)) return;
        const auto owner=image.runtime_piece(entry);
        if (!owner || !owner->win64_unwind || owner->entry!=entry || owner->begin!=entry ||
            owner->entry_end!=*code.bound) return;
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
            const auto piece=image.runtime_piece(target);
            if (!piece || !piece->win64_unwind || piece->entry!=target || piece->begin!=target ||
                piece->entry_end<=target || piece->entry_end-target>384 ||
                !image.contiguous_code(target,piece->entry_end-target) || image.go_code(target) ||
                image.vectorcall_entry(target)) continue;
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
            !code.partial.empty() || !code.jumps.empty() || !code.switches.empty()) return {};
        if (std::none_of(stores.begin(),stores.end(),[&](const Store &s) {
            return s.base==base && s.offset==offset;
        })) return {};
        if (!ready) {
            for (auto it=code.ops.begin();it!=code.ops.end();++it) {
                const auto &op=it->second;
                const auto kind=op.ins.meta.category;
                const bool branch=kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR;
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

// The VEX AVX2 completion mask is an explicit vector, not an EVEX k mask.
// The decoded memory size is one lane. Never turn the operation into a
// contiguous field, an unconditional read, or an alias/value fact.
std::optional<NativeLine> gather_read(U32 ip,const FunctionOp &op,const ZydisDecodedOperand &mem,
                                      const Path &root,std::int64_t offset) {
    const auto &ins=op.ins;
    if (ins.meta.category!=ZYDIS_CATEGORY_AVX2GATHER || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX ||
        ins.opcode_map!=ZYDIS_OPCODE_MAP_0F38 || (ins.opcode&0xfc)!=0x90 ||
        ins.operand_count_visible!=3 || ins.operand_count!=3 ||
        mem.actions!=ZYDIS_OPERAND_ACTION_READ || (mem.size!=32 && mem.size!=64) ||
        mem.element_size!=mem.size || mem.element_count!=1 ||
        (mem.mem.scale!=1 && mem.mem.scale!=2 && mem.mem.scale!=4 && mem.mem.scale!=8)) return {};
    const unsigned index_bits=(ins.opcode&1) ? 64 : 32;
    const unsigned vl=ins.avx.vector_length;
    if (vl!=128 && vl!=256) return {};
    const unsigned lanes=vl/std::max(index_bits,unsigned(mem.size));
    const auto &dst=op.ops[0],&mask=op.ops[2];
    const auto vector_id=[](Reg reg,unsigned bits) -> int {
        const auto cls=ZydisRegisterGetClass(reg);
        if ((cls!=ZYDIS_REGCLASS_XMM && cls!=ZYDIS_REGCLASS_YMM) ||
            ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,reg)<bits) return -1;
        return ZydisRegisterGetId(reg);
    };
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || mask.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        dst.actions!=ZYDIS_OPERAND_ACTION_CONDREAD_WRITE || mask.actions!=ZYDIS_OPERAND_ACTION_READWRITE ||
        dst.size!=lanes*mem.size || mask.size!=dst.size) return {};
    const auto d=vector_id(dst.reg.value,dst.size), k=vector_id(mask.reg.value,mask.size);
    const auto i=vector_id(mem.mem.index,lanes*index_bits);
    if (d<0 || k<0 || i<0 || d==k || d==i || k==i) return {};
    auto text=root.address()+"[i"+std::to_string(index_bits)+"("+ZydisRegisterGetString(mem.mem.index)+"[lane])";
    if (mem.mem.scale!=1) text+="*"+std::to_string(mem.mem.scale);
    text+="]"+displacement(offset)+" gather read"+std::to_string(mem.size);
    text+=" (0.."+std::to_string(lanes)+" lanes, i"+std::to_string(mem.size)+
        "("+ZydisRegisterGetString(mask.reg.value)+"[lane]) < 0)";
    return NativeLine{ip,std::move(text)};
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

// Stand-alone address observations, not Pointer state. Both roots are
// physical entry values; a load can never supply either root. The other
// term is normally a widened low dword. An initial-pass witness can
// separately represent a scaled full-width entry value in address bits.
struct EntryAddress {
    Reg base=ZYDIS_REGISTER_NONE, index=ZYDIS_REGISTER_NONE;
    std::int64_t offset=0;
    unsigned shift=0;
    bool signed_index=false, full_index=false;

    explicit operator bool() const { return base!=ZYDIS_REGISTER_NONE || index!=ZYDIS_REGISTER_NONE; }

    EntryAddress displaced(std::int64_t delta) const {
        if (!*this || delta<INT32_MIN || delta>INT32_MAX) return {};
        auto result=*this;
        result.offset+=delta;
        return result.offset>=INT32_MIN && result.offset<=INT32_MAX ? result : EntryAddress{};
    }

    EntryAddress scaled(unsigned amount,bool full=false) const {
        if (!amount) return *this;
        if (offset || amount>30-shift) return {};
        if (full && base!=ZYDIS_REGISTER_NONE && index==ZYDIS_REGISTER_NONE)
            return {ZYDIS_REGISTER_NONE,base,0,amount,false,true};
        if (base!=ZYDIS_REGISTER_NONE || index==ZYDIS_REGISTER_NONE) return {};
        auto result=*this;
        result.shift+=amount;
        return result;
    }

    EntryAddress plus(EntryAddress rhs) const {
        if (!*this || !rhs || (base!=ZYDIS_REGISTER_NONE && rhs.base!=ZYDIS_REGISTER_NONE) ||
            (index!=ZYDIS_REGISTER_NONE && rhs.index!=ZYDIS_REGISTER_NONE)) return {};
        auto result=index!=ZYDIS_REGISTER_NONE ? *this : rhs;
        result.base=base!=ZYDIS_REGISTER_NONE ? base : rhs.base;
        result.offset=offset+rhs.offset;
        return result.offset>=INT32_MIN && result.offset<=INT32_MAX ? result : EntryAddress{};
    }
};

struct EntryAddresses {
    std::array<EntryAddress,16> regs{};
    std::vector<NativeLine> rows;
    static constexpr unsigned row_limit=16;

    EntryAddress get(Reg reg) const { return slot(reg)<regs.size() ? regs[slot(reg)] : EntryAddress{}; }

    EntryAddress memory(const ZydisDecodedOperand &v,bool full=false) const {
        if (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS) return {};
        auto base=get(v.mem.base);
        if (v.mem.index!=ZYDIS_REGISTER_NONE) {
            const auto scale=v.mem.scale;
            if (scale!=1 && scale!=2 && scale!=4 && scale!=8) return {};
            const auto index=get(v.mem.index).scaled(scale==8 ? 3 : scale==4 ? 2 : scale==2 ? 1 : 0,full);
            base=v.mem.base==ZYDIS_REGISTER_NONE ? index : base.plus(index);
        }
        return base.displaced(v.mem.disp.value);
    }

    EntryAddress definition(const FunctionOp &op,bool full=false) const {
        const auto &ins=op.ins;
        if (ins.operand_count_visible!=2) return {};
        const auto &dst=op.ops[0], &src=op.ops[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || slot(dst.reg.value)>=regs.size() ||
            slot(dst.reg.value)==slot(ZYDIS_REGISTER_RSP)) return {};
        const auto m=ins.mnemonic;
        const auto lhs=get(dst.reg.value);
        if (dst.actions==ZYDIS_OPERAND_ACTION_WRITE) {
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.actions==ZYDIS_OPERAND_ACTION_READ) {
                const auto rhs=get(src.reg.value);
                if (m==ZYDIS_MNEMONIC_MOV && dst.size==64 && src.size==64) return rhs;
                const bool sx=m==ZYDIS_MNEMONIC_MOVSXD && dst.size==64;
                if ((sx || (m==ZYDIS_MNEMONIC_MOV && dst.size==32)) && src.size==32 &&
                    rhs.base!=ZYDIS_REGISTER_NONE && rhs.index==ZYDIS_REGISTER_NONE && !rhs.offset)
                    return {ZYDIS_REGISTER_NONE,rhs.base,0,0,sx};
            }
            if (m==ZYDIS_MNEMONIC_LEA && dst.size==64 && ins.address_width==64 &&
                src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.type==ZYDIS_MEMOP_TYPE_AGEN) return memory(src,full);
        }
        if (dst.size!=64 || dst.actions!=ZYDIS_OPERAND_ACTION_READWRITE) return {};
        if (m==ZYDIS_MNEMONIC_ADD && src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.size==64 &&
            src.actions==ZYDIS_OPERAND_ACTION_READ) return lhs.plus(get(src.reg.value));
        if (m==ZYDIS_MNEMONIC_SHL && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u<31)
            return lhs.scaled(static_cast<unsigned>(src.imm.value.u),full);
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            src.imm.value.s>=INT32_MIN && src.imm.value.s<=INT32_MAX)
            return lhs.displaced(m==ZYDIS_MNEMONIC_ADD ? src.imm.value.s : -src.imm.value.s);
        return {};
    }

    void observe(U32 ip,const FunctionOp &op,const ZydisDecodedOperand &v,bool arm=false,bool first=false) {
        if ((arm && v.actions!=ZYDIS_OPERAND_ACTION_READ) ||
            (first && v.actions!=ZYDIS_OPERAND_ACTION_READ && v.actions!=ZYDIS_OPERAND_ACTION_WRITE) ||
            rows.size()>=row_limit || op.ins.operand_count_visible>3 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) ||
            op.ins.meta.category==ZYDIS_CATEGORY_CMOV || !direct_access(op.ins,v)) return;
        const auto addr=memory(v,first);
        if (addr.base==ZYDIS_REGISTER_NONE || addr.index==ZYDIS_REGISTER_NONE || (arm && !addr.signed_index) ||
            (first && (!addr.full_index || addr.base==addr.index))) return;
        std::string text="entry.";
        text+=ZydisRegisterGetString(addr.base);
        text+="[";
        if (addr.shift) text+=std::to_string(1u<<addr.shift)+"*";
        if (addr.full_index) text+="entry.";
        else text+=addr.signed_index ? "i64(i32(entry." : "u64(u32(entry.";
        text+=ZydisRegisterGetString(addr.index);
        text+=(addr.full_index ? "]" : "))]")+displacement(addr.offset);
        auto line=access_line(ip,std::move(text),v);
        if (first) line.text+=" (first pass)";
        rows.push_back(std::move(line));
    }
};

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
    auto line=access_line(it->first,std::move(text),v,object.load ? object.load : Missing);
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
    enum class Probe { None, Initial, Home } probe=Probe::None;
    bool homes=false,dispatch=false,unresolved=false,retry_homes=false;
    unsigned select_budget=512,child_budget=256,address_budget=256;
    unsigned indexed_store_budget=16;
    std::optional<bool> indexed_store_owner;
    std::vector<NativeLine> indexed_stores,initial_reads;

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

    // A known, forward flag-only Jcc has one physical fallthrough. A
    // closed owner and an unlabelled successor rule out skipping the
    // earlier address capture on that edge. Do not walk the taken arm.
    bool indexed_fallthrough(const Image &image,const FunctionCode &code,Iter branch,U32 next) {
        const auto &op=branch->second;
        const auto &ins=op.ins;
        const auto after=std::next(branch);
        if (indexed_stores.size()>=16 || !image.is_elf() || !image.sysv_abi() ||
            code.fragment || code.overlap || code.inferred || code.windowed || code.resume_rva ||
            !code.bound || !code.partial.empty() || !code.jumps.empty() || !code.switches.empty() ||
            !visible_data(ins) || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.raw.prefix_count ||
            ins.operand_count_visible!=1 || !ins.cpu_flags || !ins.cpu_flags->tested ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !op.ops[0].imm.is_relative ||
            !op.direct || !op.destination || *op.direct<=next || *op.direct>=*code.bound ||
            after==code.ops.end() || after->first!=next || after->second.incoming ||
            after->second.non_branch_entry || after->second.remote_label) return false;
        if (!indexed_store_owner) {
            const auto [last,tail]=*code.ops.rbegin();
            const auto entry=code.ops.begin()->first;
            const auto owner=image.function_home(entry);
            indexed_store_owner=owner && owner->first==entry && owner->second==*code.bound &&
                std::uint64_t(last)+tail.ins.length==*code.bound &&
                (!image.has_entry() || image.pe.entry_rva!=entry);
        }
        return *indexed_store_owner;
    }

    // Optional first-arrival evidence only. Inspect a single decoded local
    // gate with a one-block data-dependent loop on the fall-through.
    // This does not feed pointer state, walk the loop, or grow the read budget.
    bool first_loop_checked=false;
    static Iter first_loop_read(FunctionCode &code,Iter guard,unsigned room) {
        const auto stop=code.ops.end();
        const auto eligible=[](const FunctionOp &op) {
            return !op.non_branch_entry && !op.remote_label && !op.no_return &&
                op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY;
        };
        const auto adjacent=[&](Iter it) {
            const auto next=std::next(it);
            return next!=stop && std::uint64_t(it->first)+it->second.ins.length==next->first &&
                eligible(next->second) ? next : stop;
        };
        const auto &gate=guard->second;
        if (!gate.direct || !gate.destination || code.inferred || code.fragment || code.windowed || code.overlap ||
            !code.bound || !code.partial.empty() || !code.jumps.empty() || !code.switches.empty() ||
            room<5) return stop;
        auto head=adjacent(guard);
        if (head==stop) return stop;
        if (head->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP && !head->second.incoming)
            head=adjacent(head);
        if (head==stop || head->second.incoming!=1) return stop;
        const auto &load=head->second;
        if (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || load.ins.address_width!=64 ||
            load.ins.operand_count_visible!=2 || load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            load.ops[0].size!=64 || slot(load.ops[0].reg.value)>=16) return stop;
        const auto &src=load.ops[1];
        if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            src.mem.index!=ZYDIS_REGISTER_NONE || src.mem.segment!=ZYDIS_REGISTER_DS ||
            src.size!=64 || src.actions!=ZYDIS_OPERAND_ACTION_READ ||
            slot(src.mem.base)>=16 || address_hint(load.ins)) return stop;
        // The actual loop must be this contiguous header/body and its
        // unique decoded back edge. We do not interpret the body or latch.
        auto it=head;
        for (unsigned i=0;i<3;++i) {
            it=adjacent(it);
            if (it==stop || it->second.incoming) return stop;
            const auto &op=it->second;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_JZ) {
                return op.direct==head->first && op.destination==&load &&
                    std::uint64_t(it->first)+op.ins.length==*gate.direct ? head : stop;
            }
            if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                op.ins.meta.category==ZYDIS_CATEGORY_CALL || unknown_effect(op.ins)) return stop;
        }
        return stop;
    }


    static Iter first_string_copy(FunctionCode &code,Iter gate) {
        const auto stop=code.ops.end();
        const auto &branch=gate->second;
        if (!branch.direct || !branch.destination || branch.non_branch_entry || branch.remote_label ||
            branch.no_return || !code.bound || code.inferred || code.overlap || code.fragment ||
            code.windowed || !code.partial.empty() || !code.jumps.empty() || !code.switches.empty()) return stop;
        const auto adjacent=[&](Iter it) {
            const auto next=std::next(it);
            return next!=stop && std::uint64_t(it->first)+it->second.ins.length==next->first &&
                !next->second.non_branch_entry && !next->second.remote_label && !next->second.no_return ? next : stop;
        };
        auto head=adjacent(gate);
        for (unsigned n=0;n<2 && head!=stop && !head->second.incoming &&
             head->second.ins.mnemonic==ZYDIS_MNEMONIC_NOP;++n) head=adjacent(head);
        if (head==stop || head->second.incoming!=1) return stop;
        const auto &a=head->second.ins;
        if (a.meta.category!=ZYDIS_CATEGORY_STRINGOP || a.mnemonic!=ZYDIS_MNEMONIC_MOVSD ||
            a.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || a.opcode_map!=ZYDIS_OPCODE_MAP_DEFAULT ||
            a.opcode!=0xa5 || a.length!=1 || a.operand_width!=32 || a.address_width!=64 ||
            a.operand_count_visible) return stop;
        auto it=head;
        for (unsigned n=0;n<6;++n) {
            it=adjacent(it);
            if (it==stop || it->second.incoming) return stop;
            const auto &op=it->second;
            const auto kind=op.ins.meta.category;
            if (kind==ZYDIS_CATEGORY_COND_BR) {
                return op.direct==head->first && op.destination==&head->second &&
                    std::uint64_t(it->first)+op.ins.length==*branch.direct ? head : stop;
            }
            if (op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE || kind==ZYDIS_CATEGORY_CALL ||
                unknown_effect(op.ins)) return stop;
        }
        return stop;
    }


    // Selected, loaded and computed addresses share register-copy rules.
    // A captured index describes one register at an earlier instruction.
    // Only its explicit Fields consumer can observe a later scalar store
    // on one proven fallthrough, within the same local work allowance.
    template<bool CapturedIndex=false,class Visit>
    void follow(const Image &image,FunctionCode &code,Iter first,unsigned &budget,Visit visit,
                bool conditional_store=false) {
        const auto result=slot(first->second.ops[0].reg.value);
        unsigned active=1u<<result;
        std::array<std::int64_t,16> offsets{};
        auto next=first->first+first->second.ins.length;
        auto it=std::next(first),guard=code.ops.end();
        bool prior_write=false;
        conditional_store=conditional_store && indexed_store_budget && code.field_calls.empty();
        for (unsigned n=0;n<16 && active && it!=code.ops.end();++n,++it) {
            // The old walk always charged its stopping Jcc. Keep that
            // accounting and isolate only the speculative fallthrough.
            auto &work=guard==code.ops.end() ? budget : indexed_store_budget;
            if (!work) break;
            --work;
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            if constexpr (CapturedIndex) {
                if (!first_loop_checked && image.is_elf() && image.sysv_abi() && !listing &&
                    probe==Probe::None && ip==next && !op.incoming && !op.non_branch_entry &&
                    !op.remote_label && !op.no_return && ins.mnemonic==ZYDIS_MNEMONIC_JNZ) {
                    first_loop_checked=true;
                    auto head=first_loop_read(code,it,std::min(16u-n,budget));
                    if (head!=code.ops.end()) {
                        const auto &mem=head->second.ops[1];
                        const auto base=slot(mem.mem.base);
                        if (active&(1u<<base)) visit(head,mem,"",offsets[base]+mem.mem.disp.value,code.ops.end(),true);
                    }
                }
            }
            if (ip!=next || op.incoming || op.non_branch_entry || op.remote_label || unknown_effect(ins) ||
                ins.meta.category==ZYDIS_CATEGORY_CALL || !falls(image,op)) break;
            next=ip+ins.length;
            if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                if constexpr (!CapturedIndex) break;
                if (!conditional_store || !indexed_store_budget || prior_write || guard!=code.ops.end() ||
                    !indexed_fallthrough(image,code,it,next)) break;
                guard=it;
                continue;
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) break;
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto all=data_operands(image,ip,op,args);
            if (!all.data()) break;
            unsigned clear=0;
            const ZydisDecodedOperand *store=nullptr;
            for (const auto &v:all) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE))
                    clear|=1u<<slot(v.reg.value);
                if constexpr (CapturedIndex) {
                    if (conditional_store && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) {
                        if (store && guard!=code.ops.end()) return;
                        store=&v;
                        prior_write=true;
                    }
                }
            }
            if constexpr (CapturedIndex) if (guard!=code.ops.end() && store) {
                const auto &v=*store;
                const auto base=slot(v.mem.base);
                // An unrecognised write ends this observation; we do not
                // assume disjointness. Even an exact store says nothing
                // about the value or whether it executes on other paths.
                const bool scalar_store=ins.mnemonic==ZYDIS_MNEMONIC_MOVSD &&
                    ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && v.size==64 &&
                    ins.operand_count_visible==2 && all.size()>=2 &&
                    all[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    all[1].actions==ZYDIS_OPERAND_ACTION_READ &&
                    ZydisRegisterGetClass(all[1].reg.value)==ZYDIS_REGCLASS_XMM;
                if (store==all.data() && ins.operand_count_visible==2 &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_MOV || scalar_store) && ins.address_width==64 &&
                    v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.index==ZYDIS_REGISTER_NONE &&
                    (v.mem.segment==ZYDIS_REGISTER_DS || v.mem.segment==ZYDIS_REGISTER_SS) &&
                    v.actions==ZYDIS_OPERAND_ACTION_WRITE && base<16 && (active&(1u<<base)) &&
                    (v.size==8 || v.size==16 || v.size==32 || v.size==64)) {
                    const auto delta=offsets[base]+v.mem.disp.value;
                    visit(it,v,std::string{},delta,guard);
                }
                return;
            }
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
                if constexpr (CapturedIndex) {
                    if (guard==code.ops.end()) visit(it,v,index,delta,guard);
                } else visit(it,v,index,delta);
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
        follow<true>(image,code,first,address_budget,[&](Iter it,const auto &v,const std::string &,std::int64_t d,Iter guard,bool first_iteration=false) {
            const auto at=start+d;
            if (at<INT32_MIN || at>INT32_MAX || elements.contains(it->first) ||
                !direct_access(it->second.ins,v)) return;
            if (address.empty()) {
                address=path.address()+"["+ZydisRegisterGetString(mem.index);
                if (mem.scale>1) address+="*"+std::to_string(mem.scale);
                address+="]";
            }
            auto line=access_line(it->first,address+displacement(at),v,load);
            line.text+=" lea@+0x"+hex_rva(first->first);
            if (first_iteration) line.text+=" first iteration (if entered)";
            append_offsets(line.text,bounds,d);
            if (guard==code.ops.end()) code.observations->push_back(std::move(line));
            else {
                line.text+=" ("+std::string(ZydisMnemonicGetString(guard->second.ins.mnemonic))+
                           "@+0x"+hex_rva(guard->first)+" not taken)";
                indexed_stores.push_back(std::move(line));
            }
        },path.root && !object.load && !object.joined);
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
                if (p.load && yes.path==no.path && yes.load!=no.load)
                    text+=" load@+0x"+hex_rva(p.load);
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

    void collect(Field &f,const Path &path,const MaskedMoves &masked,unsigned id) {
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
        auto text=note(f,path);
        // Only the new write evidence of this paid first pass can carry
        // its local vector-mask sites. Stable observations remain intact.
        if (probe==Probe::Initial && f.write && f.bits>=128) masked.append(text,id,f);
        text+=probe==Probe::Initial ? " (first pass)" : " (if saved args intact)";
        rows.push_back({f.ip,std::move(text)});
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
        if (!rows.empty()) {
            if ((homes || dispatch || selected) && !via && !ordinary) code.field_scope="conditional field accesses";
            all.insert(all.end(),std::make_move_iterator(rows.begin()),std::make_move_iterator(rows.end()));
        }
        // Conditional-only evidence is a suffix. Keep old local pages
        // intact, and never put it before a pending forwarded observation.
        if (!indexed_stores.empty() && code.field_calls.empty()) {
            std::ranges::stable_sort(indexed_stores,{},&NativeLine::rva);
            for (auto &line:indexed_stores) {
                const auto same=[&](const NativeLine &old){return old.rva==line.rva;};
                if (std::ranges::none_of(all,same)) all.push_back(std::move(line));
            }
        }
        if (!initial_reads.empty() && code.field_calls.empty()) {
            std::ranges::stable_sort(initial_reads,{},&NativeLine::rva);
            for (auto &line:initial_reads)
                if (std::ranges::none_of(all,[&](const NativeLine &old){return old.rva==line.rva;}))
                    all.push_back(std::move(line));
        }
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
    extra.homes=!image.sysv_abi() && !code.inferred && code.partial.empty();
    // One-hop forwarding starts from the caller's proven inputs. The
    // first pass may describe their uses, never create another transfer.
    extra.dispatch=!image.sysv_abi() && (!via || !via->depth) && code.back_edge && code.ops.size()<=8192 &&
        (!code.switches.empty() || (code.partial.empty() && advances_pointer(code)));
    const bool roots=!via || !via->depth ||
        std::ranges::any_of(via->inputs,[](const FieldCall::Input &v) {return v.argument!=0;});
    const bool check=roots && !code.resume_rva && !code.overlap && !code.windowed && !code.fragment &&
        ((code.bound && !code.inferred) || (code.inferred && extra.dispatch && !via && exported_loop(image,entry,code))) &&
        (!image.sysv_abi() ? code.ops.size()<=8192 && (extra.homes || extra.dispatch) :
                       image.is_elf() && code.ops.size()<=12288 &&
                       (code.partial.empty() || code.switch_edges_closed)) &&
        !image.project && !code.automatic_types && source.empty() && !find(entry) && !image.go_code(entry);
    bind_fields(image,entry,code,via,check ? &extra : nullptr);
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
        code.jumps.empty() && code.switches.empty() && code.ops.begin()->first==entry;
    bool track_results=complete && !source.empty() && !image.project;
    bool project_bases=complete && !go && image.project.get()==this;
    const auto returned=[&](const Path &path) {return !via && path.layout && path.layout!=this;};
    unsigned input_fields=0;
    std::vector<Field> fields;
    MaskedMoves masked;
    Stores stores;
    const bool untyped_body=!via && !go && !image.project && !fn && source.empty() && code.bound &&
        !code.inferred && !code.windowed && !code.resume_rva && code.partial.empty() &&
        code.jumps.empty() && code.switches.empty() && code.ops.begin()->first==entry;
    std::map<std::tuple<std::uint64_t,unsigned,unsigned,unsigned>,std::string> alternatives;
    const bool nested_sign_read=extra && untyped_body && !listing && (!replay || initial);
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

    WinInputSlots input_slots(state,extra && extra->probe==ConditionalFields::Probe::Home);
    if (fn && !go && !sysv && !via) {
        for (unsigned i=4;i<fn->parameters.size() && i<64;++i) {
            const auto *arg=fn->input(i);
            if (!arg || arg->bits!=64 || arg->record().empty()) continue;
            input_slots.declare(i,static_cast<unsigned>(paths.size()));
            paths.push_back({arg->name,arg->record(),Missing,0,true,arg->reference(),64});
        }
    }
    // Count edges independently of any folded comparison labels in a cached
    // body. An unknown switch input or back-edge discards ambiguous values.
    std::map<U32,Edge> forward;
    bool choices=extra && !replay && (listing || (untyped_body && code.ops.rbegin()->first<*code.bound));
    // Reuse the existing edge prepass. One exact straight-line owner is
    // sufficient here; do not manufacture a reaching version at joins.
    const bool owned_addresses=choices && image.is_elf() && sysv && !listing && !code.fragment && !code.overlap;
    bool gather_fields=owned_addresses;
    std::optional<bool> gather_owner;
    bool entry_addresses=owned_addresses && !code.back_edge && !code.has_targets &&
        code.ops.rbegin()->second.ins.meta.category==ZYDIS_CATEGORY_RET;
    // Only the successors of the entry block's first conditional can
    // restart from independently proved entry roots. Never carry a
    // scaled index or a joined address across an edge.
    bool arm_addresses=owned_addresses && code.has_targets;
    std::optional<std::pair<U32,U32>> address_arms;
    std::uint64_t address_next=entry;
    U32 fallthrough=entry;
    if (!initial && !listing) for (const auto &[ip,op]:code.ops) {
        if (gather_fields) {
            const auto kind=op.ins.meta.category;
            if (op.non_branch_entry || op.remote_label || op.no_return || unknown_effect(op.ins) ||
                kind==ZYDIS_CATEGORY_CALL || ((kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR) &&
                    (!op.direct || !op.destination))) gather_fields=false;
        }
        if (entry_addresses) {
            const auto kind=op.ins.meta.category;
            entry_addresses=ip==address_next && !op.incoming && !op.non_branch_entry && !op.remote_label &&
                !op.no_return && !unknown_effect(op.ins) &&
                kind!=ZYDIS_CATEGORY_CALL && kind!=ZYDIS_CATEGORY_COND_BR && kind!=ZYDIS_CATEGORY_UNCOND_BR &&
                (ip==code.ops.rbegin()->first ? kind==ZYDIS_CATEGORY_RET : falls(image,op));
            address_next=std::uint64_t(ip)+op.ins.length;
        }
        if (arm_addresses) {
            const auto kind=op.ins.meta.category;
            if (kind==ZYDIS_CATEGORY_CALL || (kind==ZYDIS_CATEGORY_UNCOND_BR && (!op.direct || !op.destination)) ||
                op.non_branch_entry || op.remote_label || unknown_effect(op.ins)) arm_addresses=false;
            else if (!address_arms) {
                const auto after=std::uint64_t(ip)+op.ins.length;
                // This prefix may copy or kill a register root, but must not
                // obtain one from memory, a partial transfer or another path.
                bool memory=!visible_data(op.ins) || kind==ZYDIS_CATEGORY_PUSH ||
                    kind==ZYDIS_CATEGORY_POP || kind==ZYDIS_CATEGORY_CMOV;
                for (unsigned i=0;!memory && i<op.ins.operand_count_visible;++i) {
                    const auto &v=op.ops[i];
                    memory=v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
                           v.actions;
                }
                if (ip!=address_next || op.incoming || memory || !falls(image,op)) arm_addresses=false;
                else if (kind==ZYDIS_CATEGORY_COND_BR) {
                    if (!op.direct || !op.destination || *op.direct<=after || *op.direct>=*code.bound ||
                        !code.ops.contains(static_cast<U32>(after))) arm_addresses=false;
                    else address_arms=std::pair{*op.direct,static_cast<U32>(after)};
                }
                address_next=after;
            }
        }
        if (choices && (op.non_branch_entry || op.remote_label || unknown_effect(op.ins))) choices=false;
        if (!sysv && !go) input_slots.observe(op);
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
    const bool select_fields=extra && !replay && !listing && (extra->homes || choices);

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

    EntryAddresses addresses;
    entry_addresses=entry_addresses && address_next==*code.bound;
    if (!arm_addresses || (code.back_edge && order.empty())) address_arms.reset();
    if (entry_addresses || address_arms) {
        // Match the selected bounds against the existing function metadata,
        // not a fragment, unwind continuation, or a length inferred here.
        const auto owner=image.function_home(entry);
        if (!owner || owner->first!=entry || owner->second!=*code.bound) {
            entry_addresses=false;
            address_arms.reset();
        }
        if (entry_addresses) for (auto reg:inputs) addresses.regs[slot(reg)].base=reg;
    }

    std::optional<U32> next=entry;
    // Keep straight-line copies cheap. After a join, use a separate
    // bounded proof for exact input spills rather than trusting one arm.
    using Slot=std::pair<Reg,std::int64_t>;
    std::map<Slot,Pointer> saved;
    InputSpills spills;
    // One loaded object can be delegated by an otherwise trivial wrapper.
    // Save register provenance only. Discovery runs for fields queries.
    struct Handoff { U32 ip,target; unsigned input,prior_fields; Pointer value; };
    Handoff child_call{};
    WinObjectTransfers objects;
    bool wrapper=!go && !via && !code.inferred && code.ops.size()<=48 && !code.back_edge &&
                 code.partial.empty() && code.jumps.empty() && code.switches.empty();
    bool frame=false,tried_anchor=false;
    unsigned call_budget=64,transfer_limit=8;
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
    bool exact_initial_owner=false;
    if (initial && untyped_body && sysv && image.is_elf() && !listing &&
        !code.automatic_types && (!image.has_entry() || image.pe.entry_rva!=entry)) {
        const auto owner=image.function_home(entry);
        const auto &[last,tail]=*code.ops.rbegin();
        exact_initial_owner=owner && owner->first==entry && owner->second==*code.bound &&
                            std::uint64_t(last)+tail.ins.length==*code.bound;
    }
    if (listing) {
        listing->order.clear();
        loops.prepare(image,code,entry,listing->source.labels,state,order,initial,listing);
        if (!loops.active()) return;
    } else if (initial || split) {
        loops.prepare(image,code,entry,labels,state,order,initial,nullptr,exact_initial_owner);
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
    enum class InitialAddress { Off, Prefix, Edge, Transit, Body };
    auto initial_address=InitialAddress::Off;
    if (exact_initial_owner && loops.active()) {
        initial_address=InitialAddress::Prefix;
        for (auto reg:inputs) addresses.regs[slot(reg)].base=reg;
    }
    // The new address stays an observation, never a definite Pointer in
    // State. Only the exact definition created by the witnessed LEA can
    // connect it to a first-pass physical memory read.
    std::map<unsigned,Pointer> initial_addresses;
    const auto track_initial=[&] {
        return initial_address==InitialAddress::Prefix || initial_address==InitialAddress::Transit ||
               initial_address==InitialAddress::Body;
    };
    bool first_copy_recorded=false;
    unsigned first_copy_tries=4;
    std::array<MaskedColdEdge,4> cold_edges{};
    unsigned cold_count=0;
    struct ColdJoinStore { U32 join,ip; unsigned field; std::uint64_t value; };
    std::array<ColdJoinStore,8> cold_stores{};
    unsigned cold_store_count=0;
    auto cursor=code.ops.begin();
    const auto count=listing ? listing->order.size() : order.empty() ? code.ops.size() : order.size();
    for (std::size_t n=0;n<count;++n) {
        const auto current=listing ? listing->cached[listing->order[n]] : order.empty() ? cursor++ : order[n];
        const auto ip=listing ? listing->source.ops[listing->order[n]].ip : current->first;
        if (std::any_of(cold_edges.begin(),cold_edges.begin()+cold_count,[&](const auto &e) {
            return ip==e.block || ip==e.end;
        })) continue;
        if (n==loops.next_block()) {
            if (initial_address==InitialAddress::Edge || initial_address==InitialAddress::Transit) {
                const auto edge=next==ip ? loops.initial_fallthrough(n) : LoopInputs::InitialEdge::None;
                initial_address=edge==LoopInputs::InitialEdge::Head ? InitialAddress::Body :
                    edge==LoopInputs::InitialEdge::Transit && initial_address==InitialAddress::Edge
                        ? InitialAddress::Transit : InitialAddress::Off;
            } else if (initial_address==InitialAddress::Body) initial_address=InitialAddress::Off;
        }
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
        if (extra && choices && untyped_body && sysv && !listing && !initial && !replay &&
            !order.empty() && !loops.active() && cold_count<cold_edges.size() && m==ZYDIS_MNEMONIC_AND) {
            if (auto cold=masked_cold_edge(image,code,current)) {
                const auto join=forward.find(cold->join);
                if (join!=forward.end() && !join->second.arrivals && join->second.expected>1) {
                    // Keep the original topological order. Its impossible
                    // predecessor will not contribute to this local merge.
                    --join->second.expected;
                    cold_edges[cold_count++]=*cold;
                }
            }
        }
        if (track_initial()) {
            const auto kind=ins.meta.category;
            if (next!=ip || op.non_branch_entry || op.remote_label || unknown_effect(ins) || !falls(image,op) ||
                kind==ZYDIS_CATEGORY_CALL || (initial_address!=InitialAddress::Body && op.incoming))
                initial_address=InitialAddress::Off;
            else if (kind==ZYDIS_CATEGORY_COND_BR)
                initial_address=initial_address==InitialAddress::Prefix && visible_data(ins) &&
                    op.destination && op.direct && *op.direct!=std::uint64_t(ip)+ins.length
                        ? InitialAddress::Edge : InitialAddress::Off;
        }
        const auto found=loops.active() ? forward.end() : forward.find(ip);
        bool seed_arm=false;
        if (address_arms) {
            const auto kind=ins.meta.category;
            const bool step=!loops.active() && !op.non_branch_entry && !op.remote_label &&
                !unknown_effect(ins) && kind!=ZYDIS_CATEGORY_CALL && kind!=ZYDIS_CATEGORY_COND_BR &&
                kind!=ZYDIS_CATEGORY_UNCOND_BR && falls(image,op);
            if (!step || op.incoming || next!=ip) entry_addresses=false;
            // Check the already scheduled predecessor proof before erasing
            // its record. A physical fall-through is a separate edge.
            if (step && !fixed) {
                if (ip==address_arms->first && op.incoming==1 && next!=ip && found!=forward.end())
                    seed_arm=found->second.expected==1 && found->second.arrivals==1;
                else if (ip==address_arms->second && !op.incoming && next==ip && found==forward.end())
                    seed_arm=true;
            }
        }
        if (found!=forward.end()) {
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
                                     false,false,0,path.layout});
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
                unsigned candidates=0;
                if (next==ip && !edge.arrivals)
                    for (unsigned i=0;i<state.size();++i) if (state[i].path) candidates|=1u<<i;
                const auto live=candidates ? invariant_registers(image,code,ip,edge.expected,candidates) : 0;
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
        if (seed_arm) {
            entry_addresses=true;
            addresses.regs={};
            for (unsigned r=0;r<state.size();++r) {
                const auto &p=state[r];
                if (p.path && p.path<=inputs.size() && paths[p.path].root && !p.offset && !p.load && !p.joined)
                    addresses.regs[r].base=inputs[p.path-1];
            }
        }
        next=ip+ins.length;


        // Observe both pre-update addresses on the first input edge.
        // Later pointers and the direction flag are not inferred.
        if (!first_copy_recorded && first_copy_tries && extra && !listing && !replay && untyped_body && sysv && image.is_elf() &&
            code.back_edge && (m==ZYDIS_MNEMONIC_JLE || m==ZYDIS_MNEMONIC_JZ)) {
            const auto src=state[slot(ZYDIS_REGISTER_RSI)],dst=state[slot(ZYDIS_REGISTER_RDI)];
            const auto usable=[&](const Pointer &p) {
                return p.path && !p.joined && paths[p.path].addressable() &&
                    (paths[p.path].root || p.load);
            };
            if (usable(src) && usable(dst) && (src.load || dst.load)) {
                --first_copy_tries;
                if (const auto copy=ConditionalFields::first_string_copy(code,current);copy!=code.ops.end()) {
                    const auto address=[&](const Pointer &p) {
                        auto text=paths[p.path].address()+displacement(p.offset);
                        if (p.load) text+=" load@+0x"+hex_rva(p.load);
                        return text;
                    };
                    extra->rows.push_back({copy->first,"first iteration (if entered): "+address(src)+
                                                         " read32; "+address(dst)+" write32"});
                    first_copy_recorded=true;
                }
            }
        }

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
                loaded=input_slots.reload(image,entry,code,ip,op.ops[1],initial ? &loops : nullptr);
        }
        const auto address_count=addresses.rows.size();
        if (exact_initial_owner) if (const auto *w=loops.initial_index(ip)) {
            const auto &v=op.ops[w->operand];
            if (w->defined) {
                auto from=state[slot(v.mem.base)];
                if (from.path && !from.joined && from.load && paths[from.path].addressable() &&
                    !paths[from.path].layout && paths[from.path].parent!=Missing &&
                    paths[fields[paths[from.path].parent].path].root &&
                    v.mem.disp.value>=INT32_MIN && v.mem.disp.value<=INT32_MAX) {
                    from.offset+=v.mem.disp.value;
                    if (from.offset>=INT32_MIN && from.offset<=INT32_MAX)
                        initial_addresses.emplace(w->defined,from);
                }
            } else if (!state[slot(v.mem.base)].tracked()) {
                if (const auto it=initial_addresses.find(w->base);it!=initial_addresses.end() &&
                    v.mem.disp.value>=INT32_MIN && v.mem.disp.value<=INT32_MAX) {
                    const auto &from=it->second;
                    const auto off=from.offset+v.mem.disp.value;
                    if (off>=INT32_MIN && off<=INT32_MAX && extra->initial_reads.size()<8) {
                        auto line=access_line(ip,paths[from.path].address()+displacement(off),v,from.load);
                        line.text+=" (first pass, if entered)";
                        extra->initial_reads.push_back(std::move(line));
                    }
                }
            }
        }
        if (ins.address_width==64 && !address_hint(ins) && !bit_string_index(ins,op.ops))
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || stack_slot(v) ||
                (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) continue;
            const auto base=slot(v.mem.base);
            if (base>=16) continue;
            if (entry_addresses) addresses.observe(ip,op,v,address_arms.has_value());
            if (initial_address==InitialAddress::Body && !state[base].tracked())
                addresses.observe(ip,op,v,false,true);
            auto ptr=state[base];
            if (ptr.path && !paths[ptr.path].addressable()) ptr={};
            if (v.mem.type==ZYDIS_MEMOP_TYPE_VSIB) {
                // Use only the live definite base from this pass. A
                // secondary entry, loaded base or join cannot substitute
                // for an entry argument. The index and mask stay at ip.
                if (gather_fields && i==1 && ptr.path && ptr.path<=inputs.size() &&
                    paths[ptr.path].root && !ptr.load && !ptr.joined &&
                    v.mem.base!=ZYDIS_REGISTER_RSP && v.mem.base!=ZYDIS_REGISTER_RBP) {
                    const auto offset=ptr.offset+v.mem.disp.value;
                    if (offset>=INT32_MIN && offset<=INT32_MAX)
                        if (auto row=gather_read(ip,op,v,paths[ptr.path],offset)) {
                            if (!gather_owner) {
                                const auto owner=image.function_home(entry);
                                const auto &[last,tail]=*code.ops.rbegin();
                                gather_owner=owner && owner->first==entry && owner->second==*code.bound &&
                                    std::uint64_t(last)+tail.ins.length==*code.bound;
                            }
                            if (*gather_owner) output.push_back(std::move(*row));
                        }
                }
                continue;
            }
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
                    paths.push_back({path.address()+"["+index+"]",{},path.parent,path.depth});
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
                if (!result) ++input_fields;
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
            if (!replay && !via && !go && !named && path.root && ptr.path<=inputs.size() && v.size>=128)
                masked.add(pos->second,ip,op,i);
            if (!i && writes && v.size>=128 && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_VEX &&
                extra && !listing && untyped_body && sysv && image.is_elf() && (!replay || initial) && !named)
                masked.add_vex_store(pos->second,ip,op);
            field.ip=std::min(field.ip,ip);
            field.read+=reads;
            field.write+=writes;
            const bool nested=nested_sign_read && !named && !path.root && !path.layout && path.parent!=Missing;
            // Like the direct-root use, report what this particular
            // decoded operand consumes, not a declaration or a different
            // reading of the same field. A proved indexed root also has
            // a derived path, without a parent pointer-load record.
            const bool numeric=nested_sign_read && !named && !path.root && !path.layout && v.size==32 &&
                (nested || (origin && origin<=inputs.size() && paths[origin].root &&
                            v.mem.index!=ZYDIS_REGISTER_NONE));
            if (reads) {
                field.first_read=std::min(field.first_read,ip);
                if (!via && !named && ptr.path<=inputs.size() && path.root)
                    field.uses.observe(ip,op,i);
                else if (nested && field.read==1 && !field.write && i==1 && v.size==32 &&
                         ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD && ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
                         ins.operand_count_visible==2 && v.actions==ZYDIS_OPERAND_ACTION_READ &&
                         op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].size==64 &&
                         op.ops[0].actions==ZYDIS_OPERAND_ACTION_WRITE)
                    field.uses.observe(ip,op,i);
                else if (numeric && field.read==1 && !field.write && i==1 &&
                         ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.operand_count_visible==2 &&
                         v.actions==ZYDIS_OPERAND_ACTION_READ && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                         ZydisRegisterGetClass(op.ops[0].reg.value)==ZYDIS_REGCLASS_XMM &&
                         (ins.mnemonic==ZYDIS_MNEMONIC_CVTSI2SS || float_source(ins.mnemonic)==32)) {
                    field.uses.floating=ip;
                    field.uses.operation=ins.mnemonic;
                }
            }
            if (numeric && (field.read>1 || field.write)) field.uses.floating=Missing;
            // Attribute the exact m32 -> r64 extension only to its own
            // observation, never to an aggregate with later reads/writes.
            if (nested && (field.read>1 || field.write)) field.uses.sign[2]=Missing;
            if (writes) {
                field.first_write=std::min(field.first_write,ip);
                // A narrowed join can aggregate its surviving writes.
                // Keep original physical byte stores from its direct arms.
                if (cold_count && cold_store_count<=cold_stores.size() && !i && !named &&
                    v.size==8 && ptr.path<=inputs.size() && path.root && !ptr.load &&
                    (!show_stores || ptr.offset || v.mem.base==ZYDIS_REGISTER_RBP || v.mem.base==ZYDIS_REGISTER_RSP)) {
                    const auto tail=std::next(current);
                    if (tail!=code.ops.end() && std::uint64_t(ip)+ins.length==tail->first &&
                        !tail->second.incoming && !tail->second.non_branch_entry && !tail->second.remote_label &&
                        tail->second.ins.mnemonic==ZYDIS_MNEMONIC_JMP && tail->second.direct && tail->second.destination &&
                        std::any_of(cold_edges.begin(),cold_edges.begin()+cold_count,[&](const auto &e) {
                            return e.join==*tail->second.direct;
                        })) {
                        if (const auto value=immediate_store(op)) {
                            if (cold_store_count<cold_stores.size())
                                cold_stores[cold_store_count]={*tail->second.direct,ip,pos->second,*value};
                            ++cold_store_count;
                        }
                    }
                }
                if (show_stores && !i && !named && ptr.path<=inputs.size() && path.root &&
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
                                     false,false,0,path.layout});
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
                    if (!value.path || !value.load) continue;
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
        if (untyped_body && !sysv && !replay &&
            (m==ZYDIS_MNEMONIC_CALL || m==ZYDIS_MNEMONIC_JMP)) objects.observe(current,state);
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
            saved.clear();
            for (unsigned i=0;i<state.size();++i) {
                if (state[i].joined) state[i]={};
                auto reg=static_cast<Reg>(ZYDIS_REGISTER_RAX+i);
                if (!state[i].path || nonvolatile_gpr(reg,sysv)) continue;
                if (op.direct && call_budget) {
                    --call_budget;
                    if (direct_call_preserves(image,ip,ins,reg)) continue;
                }
                state[i]={};
            }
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
        const bool inspect_writes=!saved.empty() || std::ranges::any_of(state,&Pointer::tracked);
        if ((entry_addresses || track_initial()) && !inspect_writes) {
            // The isolated first pass uses the same already-paid transfer.
            entry_addresses=false;
            initial_address=InitialAddress::Off;
            addresses.rows.resize(address_count);
        }
        if (inspect_writes) {
            const auto exact=entry_addresses || track_initial()
                ? addresses.definition(op,track_initial()) : EntryAddress{};
            ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
            const auto operands=data_operands(image,ip,op,args);
            if (!operands.data()) {
                entry_addresses=false;
                initial_address=InitialAddress::Off;
                addresses.rows.resize(address_count);
                wrapper=false;
                state={};
                moved={};
                saved.clear();
                frame=false;
            } else for (unsigned i=0;i<operands.size();++i) {
                const auto &v=operands[i];
                // The prefix carries addresses, never loaded contents.
                // An implicit memory effect cannot supply a new row.
                if (track_initial() && v.actions && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    v.mem.type==ZYDIS_MEMOP_TYPE_MEM && !address_hint(ins) &&
                    (initial_address!=InitialAddress::Body || i>=ins.operand_count_visible)) {
                    initial_address=InitialAddress::Off;
                    addresses.rows.resize(address_count);
                }
                if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                if (entry_addresses && address_arms && v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                    entry_addresses=false;
                    addresses.rows.resize(address_count);
                }
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && slot(v.reg.value)<16) {
                    const auto r=slot(v.reg.value);
                    state[r]={};
                    if (entry_addresses || track_initial()) addresses.regs[r]=i==0 ? exact : EntryAddress{};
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
                    if (!stack_slot(v) || !v.size || v.size%8 || bit_string_index(ins,op.ops)) {
                        wrapper=false;
                        saved.clear();
                        continue;
                    }
                    const auto offset=v.mem.disp.value;
                    if (!saved.empty() && saved.begin()->first.first!=v.mem.base) saved.clear();
                    const auto first=saved.lower_bound({v.mem.base,offset-7});
                    saved.erase(first,saved.lower_bound({v.mem.base,offset+v.size/8}));
                    if (!i && m==ZYDIS_MNEMONIC_MOV && v.size==64 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                        slot(op.ops[1].reg.value)<16 && saved.size()<64 &&
                        (v.mem.base!=ZYDIS_REGISTER_RBP || !spills.area || spills.area->anchor==Missing ||
                         spills.area->contains(v.mem.base,offset))) {
                        const auto ptr=state[slot(op.ops[1].reg.value)];
                        if (ptr.path) saved[{v.mem.base,offset}]=ptr;
                        const auto &path=paths[ptr.path];
                        const bool eligible=(path.root && !ptr.load) ||
                            (ptr.load && path.parent!=Missing && paths[fields[path.parent].path].root);
                        if (ptr.path && eligible && path.addressable() && spills.stores.size()<64)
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
            if (std::none_of(cold_edges.begin(),cold_edges.begin()+cold_count,[&](const auto &e) {
                return ip==e.branch;
            })) arrive(forward[*op.direct],state,bases);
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
    bool indexed_rows=!replay && !output.empty();
    const bool overlap_sites=extra && untyped_body && !listing && !replay && image.is_elf() && sysv;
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
        if (loop || (extra && extra->retry_homes)) extra->collect(field,paths[field.path],masked,id);
        if (replay) continue;
        const auto &path=paths[field.path];
        auto text=note(field,path,overlap_sites && field.path<=inputs.size() && path.root);
        if (const auto it=bounds.find(field.path);it!=bounds.end()) append_offsets(text,it->second);
        if (retry_site) text+=" (lock cmpxchg: stores source if equal, old otherwise)";
        if (field.bits>=128) masked.append(text,id,field);
        if (show_stores) stores.append(text,id,field);
        if (cold_store_count>=2 && cold_store_count<=cold_stores.size() &&
            !field.pointer && !field.overlap && !field.storage && field.label.empty()) {
            const auto end=cold_stores.begin()+cold_store_count;
            for (auto it=cold_stores.begin();it!=end;++it) {
                if (it->field!=id) continue;
                std::array<ColdJoinStore,8> siblings{};
                unsigned count=0;
                for (auto s=it;s!=end;++s)
                    if (s->field==id && s->join==it->join) siblings[count++]=*s;
                if (count<2) continue;
                std::sort(siblings.begin(),siblings.begin()+count,[](const auto &a,const auto &b) {
                    return a.ip<b.ip;
                });
                text+="; observed imm-store sites";
                for (unsigned n=0;n<count;++n) {
                    const auto &s=siblings[n];
                    text+=" 0x"+hex_rva(s.value)+"@+"+hex_rva(s.ip);
                }
                break;
            }
        }
        output.push_back({field.ip,std::move(text)});
    }
    // Old observations take precedence at the same physical site. The new
    // rows neither change field counts nor feed type/forwarding decisions.
    for (auto &row:addresses.rows) {
        const auto already=[&](const auto &old){return old.rva==row.rva;};
        if (initial && std::ranges::any_of(*code.observations,already)) continue;
        if (std::ranges::none_of(output,already)) {
            output.push_back(std::move(row));
            indexed_rows=true;
        }
    }
    if (indexed_rows || listing || !order.empty())
        std::stable_sort(output.begin(),output.end(),[primary=image.is_elf() ? entry : 0](const auto &a,const auto &b) {
            return std::pair{a.rva<primary,a.rva}<std::pair{b.rva<primary,b.rva};
        });
    if (replay) return;
    if (!output.empty()) {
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
    }
}
} // namespace dfa::native
