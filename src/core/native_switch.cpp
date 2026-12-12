#include "native_switch.hpp"
#include "native_decode.hpp"
#include "native_noreturn.hpp"
#include <cstring>

namespace dfa::native {
namespace {
struct Instruction {
    std::uint32_t ip;
    ZydisMnemonic m;
    unsigned length, address_width;
    ZydisDecodedOperand a, b;
};
bool reg(const ZydisDecodedOperand &op, unsigned width = 0) {
    return op.type == ZYDIS_OPERAND_TYPE_REGISTER && (!width || op.size == width);
}
ZydisRegister parent(ZydisRegister r) { return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r); }
bool high_byte(ZydisRegister r) { return r >= ZYDIS_REGISTER_AH && r <= ZYDIS_REGISTER_BH; }
std::uint64_t low(unsigned width) { return width >= 64 ? UINT64_MAX : (UINT64_C(1) << width)-1; }
bool range_branch(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_JNBE || m==ZYDIS_MNEMONIC_JNB || m==ZYDIS_MNEMONIC_JB;
}
bool modeled(ZydisMnemonic m) {
    return m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX || m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVSX ||
           m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_LEA ||
           m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_CMP || range_branch(m);
}
using Window = std::span<const Instruction>;
int writer(Window w, int before, ZydisRegister r) {
    for (int i=before-1;i>=0;--i) {
        const auto &v=w[i];
        if (v.m!=ZYDIS_MNEMONIC_CMP && v.m!=ZYDIS_MNEMONIC_NOP && reg(v.a) && parent(v.a.reg.value)==r)
            return i;
    }
    return -1;
}
struct Bits {
    int definition;
    ZydisRegister source;
    std::uint64_t mask;
    bool operator==(const Bits &) const = default;
};
// Prove equality of the checked bits and the entire 64-bit table index.
// 32-bit writes clear upper bits. An 8/16-bit AND preserves the other bits.
Bits value_before(Window w, int before, ZydisRegister r, std::uint64_t mask, std::uint32_t &first) {
    for (;;) {
        r=parent(r);
        const int at=writer(w,before,r);
        if (at<0) return {at,r,mask};
        const auto &v=w[at];
        first=std::min(first,v.ip);
        if (high_byte(v.a.reg.value)) return {at,r,mask};
        const auto written=low(v.a.size);
        if (v.a.size==32) mask &= UINT32_MAX;
        if (v.m==ZYDIS_MNEMONIC_AND && v.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            mask &= ~written | (v.b.imm.value.u & written);
        } else if ((v.m==ZYDIS_MNEMONIC_MOV || v.m==ZYDIS_MNEMONIC_MOVZX ||
                   ((v.m==ZYDIS_MNEMONIC_MOVSX || v.m==ZYDIS_MNEMONIC_MOVSXD) && !(mask & ~low(v.b.size)))) &&
                   !(mask & ~written)) {
            mask &= low(v.b.size);
            if (!reg(v.b) || high_byte(v.b.reg.value)) return {at,r,mask};
            r=v.b.reg.value;
        } else return {at,r,mask};
        before=at;
    }
}

bool table_address(const Instruction &v) {
    return v.m==ZYDIS_MNEMONIC_LEA && reg(v.a,64) && v.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        v.address_width==64 && v.b.mem.base==ZYDIS_REGISTER_RIP && v.b.mem.index==ZYDIS_REGISTER_NONE;
}

std::string checked_memory_index(Window w, int compare, const Bits &index, std::uint32_t &first) {
    const auto &cmp=w[compare];
    const auto &slot=cmp.a;
    if (slot.type!=ZYDIS_OPERAND_TYPE_MEMORY || index.definition<0 || index.mask!=low(slot.size)) return {};
    const auto &read=w[index.definition];
    if (read.m!=ZYDIS_MNEMONIC_MOV && read.m!=ZYDIS_MNEMONIC_MOVZX) return {};
    if (frame_slot(slot,cmp.address_width)) {
        if (!same_frame_slot(slot,read.b,read.address_width)) return {};
    } else {
        // A field may be checked in memory and loaded again immediately
        // after the guard. Require a plain, identical base+offset access.
        const auto &a=slot.mem, &b=read.b.mem;
        if (index.definition!=compare+2 || cmp.address_width!=64 || read.address_width!=64 ||
            read.b.type!=ZYDIS_OPERAND_TYPE_MEMORY || slot.size!=read.b.size ||
            a.type!=ZYDIS_MEMOP_TYPE_MEM || b.type!=ZYDIS_MEMOP_TYPE_MEM ||
            ZydisRegisterGetClass(a.base)!=ZYDIS_REGCLASS_GPR64 || a.index!=ZYDIS_REGISTER_NONE ||
            (a.segment!=ZYDIS_REGISTER_DS && a.segment!=ZYDIS_REGISTER_SS) ||
            a.segment!=b.segment || a.base!=b.base || a.index!=b.index || a.disp.value!=b.disp.value) return {};
    }
    // Either order of CMP and reload is safe only while the slot, its address,
    // and its value at the dispatch remain identical. Unknown aliases count.
    for (auto i=std::min(compare,index.definition); i<int(w.size()); ++i) {
        const auto &v=w[i].a;
        if ((v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
            (v.type==ZYDIS_OPERAND_TYPE_MEMORY || (reg(v) && parent(v.reg.value)==slot.mem.base))) return {};
    }
    first=std::min(first,read.ip);
    auto text="mem"+std::to_string(slot.size)+"["+ZydisRegisterGetString(slot.mem.base);
    if (slot.mem.disp.value>0) text+="+";
    if (slot.mem.disp.value) text+=std::to_string(slot.mem.disp.value);
    return text+"]";
}
// GCC can hoist the table address into a callee-saved register before the
// dispatch loop. Establish one entry path; alternate entrances stay partial.
std::optional<Instruction> entry_base(const Image &image, std::uint32_t start, std::uint32_t load,
                                      ZydisRegister base) {
    const auto fn=image.function_range(load);
    if (!fn || fn->first!=start) return {};
    std::optional<Instruction> definition;
    NoReturnCalls exits(image);
    for (auto ip=start; ip<load;) {
        const auto bytes=image.at(ip,true);
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),
                std::min<std::size_t>(bytes.size(),load-ip),&ins,ops))) return {};
        const auto after=ip+ins.length;
        const auto cat=ins.meta.category;
        if (cat==ZYDIS_CATEGORY_CALL) {
            const auto dest=std::int64_t(after)+ins.raw.imm[0].value.s;
            const auto target=ins.raw.imm[0].is_relative && dest>=0 && dest<image.pe.image_size ?
                std::optional{static_cast<std::uint32_t>(dest)} : std::nullopt;
            if (exits.stops(ip,target)) return {};
            if (image.go_code(ip) || !nonvolatile_gpr(base,image.sysv_abi())) definition.reset();
        } else if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_SYSRET ||
                   cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL ||
                   ins.mnemonic==ZYDIS_MNEMONIC_HLT || undefined_opcode(ins.mnemonic)) return {};
        for (unsigned i=0;i<ins.operand_count;++i)
            if (ops[i].type==ZYDIS_OPERAND_TYPE_REGISTER && parent(ops[i].reg.value)==base &&
                (ops[i].actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) definition.reset();
        if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && reg(ops[0],64) && ops[0].reg.value==base) {
            const Instruction v{ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
            if (table_address(v)) definition=v;
        }
        ip=after;
    }
    return definition;
}

// A worklist pops from the back. Keeping the last case that names each
// destination preserves the old traversal order, even under a work budget.
void group_aliases(SwitchTable &table,std::span<const std::uint32_t> starts) {
    const auto count=static_cast<std::uint32_t>(table.targets.size());
    if (count<32 || starts.size()>count/4) return;
    if (starts.size()==1) {
        table.aliases.push_back({starts[0],count,count-1});
        return;
    }
    table.aliases.reserve(starts.size());
    for (auto ip:starts) table.aliases.push_back({ip,0,0});
    std::array<std::uint32_t,64> recent{};
    for (std::uint32_t i=0;i<count;++i) {
        const auto ip=table.targets[i];
        auto &slot=recent[(ip^(ip>>7))%recent.size()];
        if (starts[slot]!=ip)
            slot=static_cast<std::uint32_t>(std::lower_bound(starts.begin(),starts.end(),ip)-starts.begin());
        auto &dest=table.aliases[slot];
        ++dest.count;
        dest.last_case=i;
    }
    std::sort(table.aliases.begin(),table.aliases.end(),[](const auto &a,const auto &b){return a.last_case<b.last_case;});
}

std::optional<SwitchTable> resolve(const Image &image, Window w, std::uint32_t start, std::uint32_t end,
                                   SwitchView view) {
    const int jump=static_cast<int>(w.size())-1;
    const auto result=w[jump].a.reg.value;
    const int add=writer(w,jump,result);
    if (add<0 || w[add].m!=ZYDIS_MNEMONIC_ADD || !reg(w[add].a,64) || !reg(w[add].b,64)) return {};
    const auto base=w[add].b.reg.value;
    if (base==result) return {};
    const int load=writer(w,add,result);
    if (load<0) return {};
    const auto &v=w[load];
    const auto &mem=v.b;
    const bool relative=v.m==ZYDIS_MNEMONIC_MOVSXD;
    if ((!relative && v.m!=ZYDIS_MNEMONIC_MOV) || !reg(v.a,relative ? 64 : 32) ||
        mem.type!=ZYDIS_OPERAND_TYPE_MEMORY || mem.size!=32 || v.address_width!=64 ||
        ZydisRegisterGetClass(mem.mem.base)!=ZYDIS_REGCLASS_GPR64 || mem.mem.index==ZYDIS_REGISTER_NONE || mem.mem.scale!=4 ||
        mem.mem.segment==ZYDIS_REGISTER_FS || mem.mem.segment==ZYDIS_REGISTER_GS) return {};
    int guard=jump-1;
    while (guard>=0 && !range_branch(w[guard].m)) --guard;
    std::uint32_t first=v.ip, selector_ip=v.ip;
    const auto index=value_before(w,load,mem.mem.index,UINT64_MAX,first);
    std::string selector;
    unsigned count;
    std::optional<std::uint32_t> otherwise;
    std::optional<SwitchBound> computed;
    const auto shifted=index.definition>=0 && w[index.definition].m==ZYDIS_MNEMONIC_SHR &&
        w[index.definition].b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && w[index.definition].b.imm.value.u &&
        base==mem.mem.base && writer(w,load,base)==writer(w,add,base);
    auto bounds=[&](std::span<const std::uint32_t> targets) {
        return switch_bound(image,start,end,v.ip,w[jump].ip,ZydisRegisterGetId(mem.mem.index),
                            ZydisRegisterGetId(base),targets);
    };
    if (shifted) computed=bounds({});
    if (computed) {
        count=computed->maximum+1;
        selector=ZydisRegisterGetString(mem.mem.index);
    } else if (guard>=0) {
        if (guard<1 || guard>=load) return {};
        const auto &cmp=w[guard-1], &branch=w[guard];
        if (cmp.m!=ZYDIS_MNEMONIC_CMP || cmp.b.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            branch.a.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || !branch.a.imm.is_relative) return {};
        const bool biased=branch.m==ZYDIS_MNEMONIC_JB;
        if (biased) {
            // CMP r32,-N / JB default selects exactly the final N values
            // of the unsigned domain. Only a matching 32-bit wraparound
            // maps them to [0,N). A 64-bit LEA can retain unknown high bits.
            if (!reg(cmp.a,32) || index.definition<=guard || index.mask!=UINT32_MAX) return {};
            const auto &lea=w[index.definition];
            count=0u-static_cast<std::uint32_t>(cmp.b.imm.value.u);
            if (!count || count>65536 || lea.m!=ZYDIS_MNEMONIC_LEA || !reg(lea.a,32) ||
                lea.b.type!=ZYDIS_OPERAND_TYPE_MEMORY || lea.b.mem.base!=parent(cmp.a.reg.value) ||
                lea.b.mem.index!=ZYDIS_REGISTER_NONE || lea.b.mem.disp.value!=count ||
                writer(w,index.definition,lea.b.mem.base)>=guard) return {};
            selector="u32("+std::string(ZydisRegisterGetString(cmp.a.reg.value))+"+"+std::to_string(count)+")";
        } else {
            const auto exclusive=branch.m==ZYDIS_MNEMONIC_JNB;
            if (cmp.b.imm.value.u>65535u+exclusive || (exclusive && !cmp.b.imm.value.u)) return {};
            count=static_cast<unsigned>(cmp.b.imm.value.u)+!exclusive;
        }
        selector_ip=cmp.ip;
        first=std::min(first,cmp.ip);
        if (!biased && reg(cmp.a)) {
            if (high_byte(cmp.a.reg.value)) return {};
            const auto checked=value_before(w,guard-1,cmp.a.reg.value,low(cmp.a.size),first);
            if (checked!=index) {
                if (index.definition<0) return {};
                const auto &ext=w[index.definition];
                if ((ext.m!=ZYDIS_MNEMONIC_MOVSXD && ext.m!=ZYDIS_MNEMONIC_MOVSX) || !reg(ext.b) ||
                    high_byte(ext.b.reg.value) || ext.b.size>=64 || cmp.a.size<ext.b.size ||
                    (index.mask & low(ext.b.size))!=low(ext.b.size) ||
                    cmp.b.imm.value.u>=(UINT64_C(1)<<(ext.b.size-1))) return {};
                // The accepted unsigned operand is below its sign bit. Its
                // sign extension and zero extension therefore agree, even
                // when a compiler copies or extends it before the comparison.
                const auto source=value_before(w,index.definition,ext.b.reg.value,low(ext.b.size),first);
                if (source!=value_before(w,guard-1,cmp.a.reg.value,low(ext.b.size),first)) return {};
            }
            selector=ZydisRegisterGetString(cmp.a.reg.value);
        } else if (!biased) {
            selector=checked_memory_index(w,guard-1,index,first);
            if (selector.empty()) return {};
        }
        const auto dest=std::int64_t(branch.ip)+branch.length+branch.a.imm.value.s;
        if (dest<0 || dest>=image.pe.image_size || image.at(static_cast<std::uint32_t>(dest),true).empty()) return {};
        otherwise=static_cast<std::uint32_t>(dest);
    } else {
        // A zero-extended byte, or a contiguous low-bit mask, bounds the
        // complete address index without a conditional default edge.
        if (!index.mask || index.mask>255 || (index.mask & (index.mask+1)) || !image.function_range(w[jump].ip)) return {};
        count=static_cast<unsigned>(index.mask)+1;
        selector=ZydisRegisterGetString(mem.mem.index);
    }
    // The table load and the final ADD may use different RIP-derived
    // addresses. Prove each register at the instruction that consumes it.
    const auto selector_begin=first;
    auto base_at=[&](ZydisRegister r,int before,int definition) -> std::optional<std::int64_t> {
        // A full-width copy carries the producer's value as of the copy,
        // even when the source register is repurposed before the consumer.
        while (definition>=0 && w[definition].m==ZYDIS_MNEMONIC_MOV &&
               reg(w[definition].a,64) && reg(w[definition].b,64)) {
            first=std::min(first,w[definition].ip);
            r=w[definition].b.reg.value;
            before=definition;
            definition=writer(w,before,r);
        }
        std::optional<Instruction> hoisted;
        if (definition<0) {
            if (w[jump].ip-start>switch_entry_window) return {};
            hoisted=entry_base(image,start,w[before].ip,r);
            if (!hoisted) return {};
        }
        const auto &lea=hoisted ? *hoisted : w[definition];
        if (!table_address(lea)) return {};
        first=std::min(first,lea.ip);
        return std::int64_t(lea.ip)+lea.length+lea.b.mem.disp.value;
    };
    const int table_def=writer(w,load,mem.mem.base), origin_def=writer(w,add,base);
    const auto table_base=computed ? std::optional<std::int64_t>{computed->base} : base_at(mem.mem.base,load,table_def);
    if (!table_base) return {};
    const auto anchor=mem.mem.base==base && table_def==origin_def ? table_base : base_at(base,add,origin_def);
    if (!anchor) return {};
    const auto origin=*anchor,table=*table_base+mem.mem.disp.value;
    const auto after=std::int64_t(w[jump].ip)+w[jump].length, table_end=table+4*count;
    if (origin<0 || origin>=image.pe.image_size || table<0 || table_end>image.pe.image_size ||
        (table<after && table_end>first) || (otherwise && ((*otherwise>first && *otherwise<after) ||
         (*otherwise>=table && *otherwise<table_end))) ||
        !image.readonly_section(static_cast<std::uint32_t>(table),4u*count,true)) return {};
    const auto bytes=image.at(static_cast<std::uint32_t>(table));
    SwitchTable out{selector_ip,otherwise,first,std::move(selector),{}};
    if (view==SwitchView::Cases && !computed && first<selector_begin && selector_begin<v.ip &&
        mem.mem.base==base && table_def==origin_def)
        out.loop=SwitchTable::Loop{selector_begin,v.ip,static_cast<std::uint32_t>(origin),
            static_cast<unsigned>(ZydisRegisterGetId(mem.mem.index)),static_cast<unsigned>(ZydisRegisterGetId(base))};
    if (view==SwitchView::Cases) out.targets.reserve(count);
    std::vector<std::uint32_t> starts;
    starts.reserve(std::min(count,256u));
    std::array<std::uint32_t,64> recent;
    recent.fill(UINT32_MAX);
    unsigned groups=0;
    FunctionRegions regions{image,{start,end},true};
    for (unsigned i=0;i<count;++i) {
        std::uint32_t word;
        std::memcpy(&word,bytes.data()+4*i,4);
        const auto dest=origin+(relative ? std::int64_t(static_cast<std::int32_t>(word)) : std::int64_t(word));
        if (dest<0 || dest>=image.pe.image_size || (dest>=table && dest<table_end) || (dest>=first && dest<after)) return {};
        const auto ip=static_cast<std::uint32_t>(dest);
        if (view==SwitchView::Cases) {
            if (!i || out.targets.back()!=ip) {
                if (groups && !(groups%8)) out.case_pages.push_back(i);
                ++groups;
            }
            out.targets.push_back(ip);
        }
        auto &known=recent[(ip^(ip>>7))%recent.size()];
        if (known!=ip) { known=ip; starts.push_back(ip); }
    }
    if (!std::is_sorted(starts.begin(),starts.end())) std::sort(starts.begin(),starts.end());
    starts.erase(std::unique(starts.begin(),starts.end()),starts.end());
    out.distinct_targets=static_cast<unsigned>(starts.size());
    std::uint64_t last_end=0;
    for (auto ip:starts) {
        const auto span=regions.locate(ip);
        if (!span.second || ip<last_end) return {};
        ZydisDecodedInstruction ins;
        const auto code=image.at(ip,true);
        if (!intel_decoder().read(code.first(std::min<std::size_t>(code.size(),span.second-ip)),ins,nullptr)) return {};
        last_end=std::uint64_t(ip)+ins.length;
        if (ip<table && last_end>static_cast<std::uint64_t>(table)) return {};
    }
    if (computed) {
        const auto closed=bounds(starts);
        if (!closed || closed->base!=computed->base || closed->maximum!=computed->maximum) return {};
        out.partial_paths=closed->partial;
    }
    if (view==SwitchView::Destinations) out.targets=std::move(starts);
    else group_aliases(out,starts);
    return out;
}
} // namespace

void switch_coverage(const Image &image,std::map<std::uint32_t,SwitchTable> &tables,std::string &partial,
                     std::uint32_t first,std::uint32_t last) {
    bool unknown=false;
    for (auto &[ip,table]:tables) {
        // Only relax a complete local function. The global xref walk must
        // still account for labels reached from outside this runtime extent.
        if (table.alternate_entry && table.loop && partial.empty() && tables.size()==1) {
            const auto fn=image.function_range(ip);
            if (fn && first==fn->first && last<fn->second) {
                const auto &loop=*table.loop;
                const auto closed=switch_bound(image,first,fn->second,loop.load,ip,loop.index,loop.base,
                                                table.targets,loop.header);
                if (closed && !closed->partial && closed->base==loop.address && closed->maximum<table.targets.size())
                    table.alternate_entry=false;
            }
        }
        if (table.alternate_entry) {
            if (!partial.empty()) partial+=", ";
            partial+="unresolved indirect jump on alternate entry";
            return;
        }
        unknown|=table.partial_paths;
    }
    if (unknown) {
        if (!partial.empty()) partial+=", ";
        partial+="table bounds proven on known paths only";
    }
}

std::optional<SwitchTable> read_switch(const Image &image, std::span<const std::uint32_t> ips,
                                       std::uint32_t start, std::uint32_t end, SwitchView view) {
    std::array<Instruction,std::tuple_size_v<SwitchSequence>> decoded;
    if (ips.size()<5 || ips.size()>decoded.size()) return {};
    unsigned first=static_cast<unsigned>(ips.size());
    bool guard=false;
    unsigned independent=0;
    while (first) {
        const auto i=first-1, ip=ips[i];
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand ops[ZYDIS_MAX_OPERAND_COUNT_VISIBLE]{};
        if (ip<start || ip>=end || !intel_decoder().read(image.at(ip,true),ins,ops) || ins.length>end-ip) break;
        if (i+1==ips.size()) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JMP || !reg(ops[0],64)) return {};
        } else if (ip+ins.length!=ips[i+1] || !modeled(ins.mnemonic)) break;
        if (range_branch(ins.mnemonic)) {
            if (guard) break;
            guard=true;
            if (ins.mnemonic!=ZYDIS_MNEMONIC_JNBE) independent=i+1;
        }
        decoded[i]={ip,ins.mnemonic,ins.length,ins.address_width,ops[0],ops[1]};
        first=i;
    }
    const Window sequence{decoded.data(),ips.size()};
    auto result=resolve(image,sequence.subspan(first),start,end,view);
    // An unrelated earlier branch must not hide a selector bounded by
    // its own zero-extension or mask. Retry only the straight-line suffix,
    // without assigning the unrelated branch as the switch default.
    if (!result && independent && ips.size()-independent>=5)
        return resolve(image,sequence.subspan(independent),start,end,view);
    return result;
}
} // namespace dfa::native
