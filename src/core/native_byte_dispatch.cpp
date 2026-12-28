#include "native_xref_flow.hpp"
#include "native_xref_decode.hpp"
#include "native_switch.hpp"
#include "native_value_bits.hpp"

#include <algorithm>
#include <bit>
#include <map>
#include <vector>

namespace dfa::native::xref {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
using Ins=ZydisDecodedInstruction;
using Operand=ZydisDecodedOperand;
using Sites=std::vector<ThreadedSite>;

// Repeated dispatches can each have hundreds of predecessors. Instead
// of exploring their cross product, prove a loop invariant in a small
// projection of the owner. Track the table address and all GPRs still
// carrying a zero-extended byte. No value at function entry is known.
struct State {
    U32 address=0;
    unsigned bytes=0,aliases=0,proved=0;

    bool merge(const State &other) {
        const auto before=*this;
        aliases=address==other.address ? aliases&other.aliases : 0;
        if (!aliases) address=0;
        proved&=other.proved&aliases;
        bytes&=other.bytes;
        return before!=*this;
    }
    bool operator==(const State &) const =default;
};

Reg byte_load(const Ins &ins,const Operand *v) {
    if (ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || ins.operand_count_visible!=2 ||
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.address_width!=64 ||
        v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size<32 ||
        v[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || v[1].size!=8 ||
        v[1].mem.type!=ZYDIS_MEMOP_TYPE_MEM || v[1].mem.base==ZYDIS_REGISTER_RIP ||
        v[1].mem.base==ZYDIS_REGISTER_NONE || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return ZYDIS_REGISTER_NONE;
    return enclosing64(v[0].reg.value);
}

unsigned bit(Reg r) {
    const auto id=gpr_number(r);
    return id<0 || id==4 ? 0 : 1u<<id;
}

Reg byte_copy(const Ins &ins,const Operand *v) {
    if (ins.mnemonic!=ZYDIS_MNEMONIC_MOV || ins.operand_count_visible!=2 ||
        v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[0].size<32 ||
        v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return ZYDIS_REGISTER_NONE;
    return enclosing64(v[1].reg.value);
}

// Gate the owner walk on a nearby definition. The backward slice just
// avoids scanning unrelated indirect jumps. The graph independently
// checks every incoming path, including entries after the apparent load.
bool nearby_byte(const Image &image,const TransferPaths &paths,U32 ip,Reg wanted) {
    for (unsigned depth=0;depth<16;++depth) {
        const auto size=paths.previous(ip);
        if (!size || size>ip) return false;
        ip-=size;
        Ins ins;
        Operand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,v) || ins.length!=size ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
        for (unsigned i=0;i<ins.operand_count;++i) {
            if (v[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || !(v[i].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                enclosing64(v[i].reg.value)!=wanted) continue;
            if (i) return false;
            if (byte_load(ins,v)==wanted) return true;
            wanted=byte_copy(ins,v);
            if (!bit(wanted)) return false;
            break;
        }
    }
    return false;
}

struct Dispatch {
    const Image &image;
    FilePointers &slots;
    const TransferPaths &paths;
    U32 start,end;
    Reg base;
    struct Point {
        U32 ip;
        State before;
        bool pending=true;
    };
    struct Domain {
        State in;
        bool visited=false;
    };
    std::vector<int> ids;
    std::vector<std::uint8_t> bytes,entries;
    std::vector<Point> points;
    std::vector<unsigned> work;
    std::map<U32,Domain> domains;
    std::map<U32,ThreadedSite> sites;
    std::map<U32,SwitchTable> switches;
    enum class Preservation { Unknown, Abi, Strict };
    std::map<std::pair<U32,Reg>,Preservation> calls;
    unsigned fuel=0;

    bool push(U32 ip,const State &s,bool branch=false) {
        if (ip<start || ip>=end || !fuel) return false;
        --fuel;
        const auto index=ip-start;
        if (branch) entries[index]=1;
        auto &id=ids[index];
        if (id<0) {
            if (points.size()>=65536) return false;
            id=static_cast<int>(points.size());
            points.push_back({ip,s});
        } else {
            auto &at=points[id];
            if (!at.before.merge(s) || at.pending) return true;
            at.pending=true;
        }
        work.push_back(static_cast<unsigned>(id));
        return true;
    }

    // Reuse the same call summaries for every use of a helper. Check
    // even a conditional route for a write that contradicts the ABI.
    // Only a strict proof can contribute a successor or an xref.
    Preservation preserved(U32 ip,const Ins &ins,Reg saved) {
        using P=Preservation;
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return P::Unknown;
        if (!ins.raw.imm[0].is_relative) return win64_nonvolatile_gpr(saved) ? P::Abi : P::Unknown;
        const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (dest<=0 || dest>=image.pe.image_size) return P::Unknown;
        const auto key=std::pair{static_cast<U32>(dest),saved};
        if (const auto it=calls.find(key);it!=calls.end()) return it->second;
        if (calls.size()>=512) return P::Unknown;
        const bool proved=direct_call_preserves(image,ip,ins,saved,false) ||
            (direct_selector_untouched(image,ip,ins)&(1u<<gpr_number(saved)));
        const auto how=proved ? P::Strict : win64_nonvolatile_gpr(saved) &&
            direct_call_preserves(image,ip,ins,saved,true) ? P::Abi : P::Unknown;
        calls.emplace(key,how);
        return how;
    }

    // A native switch nested inside a byte dispatch must have its
    // own local guard. No guessed prefix, alternate entry or recursive
    // whole-function proof is allowed to complete this walk.
    bool separate(U32 ip,const State &s) {
        auto it=switches.find(ip);
        if (it==switches.end()) {
            if (switches.size()>=64) return false;
            auto table=switch_at(image,ip,start,end,[&](U32 pc) {
                for (unsigned n=1;n<=15 && n<=pc-start;++n)
                    if (bytes[pc-start-n]==n) return n;
                return 0u;
            },SwitchView::Local);
            if (!table || table->possible() || table->prefix || table->roots_only ||
                table->targets.empty() || table->proof_start<start || table->proof_start>ip) return false;
            it=switches.emplace(ip,std::move(*table)).first;
        }
        bool ok=true;
        it->second.each_transfer([&](U32 target,unsigned) {if (ok) ok=push(target,s,true);});
        return ok;
    }

    bool transfer(U32 ip,const Ins &ins,const Operand *v,State state) {
        const auto cat=ins.meta.category;
        const auto next=ip+ins.length;
        const auto sources=state.bytes;
        // A condition may have excluded byte values. Do not export a
        // full-domain claim through it, a call or a table dispatch.
        if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_CALL ||
            (cat==ZYDIS_CATEGORY_UNCOND_BR && !ins.raw.imm[0].is_relative)) state.bytes=0;
        if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
            ins.mnemonic==ZYDIS_MNEMONIC_XABORT || ins.mnemonic==ZYDIS_MNEMONIC_XEND ||
            ins.mnemonic==ZYDIS_MNEMONIC_INT3 || cat==ZYDIS_CATEGORY_INTERRUPT) return false;
        if (terminal_instruction(ins,image.pe.subsystem)) return true;

        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            const bool cond=cat==ZYDIS_CATEGORY_COND_BR;
            if (ins.raw.imm[0].is_relative) {
                const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                // LOOP also changes its implicit counter register.
                if (cond && (state.aliases&bit(ZYDIS_REGISTER_RCX)) &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_LOOP || ins.mnemonic==ZYDIS_MNEMONIC_LOOPE ||
                     ins.mnemonic==ZYDIS_MNEMONIC_LOOPNE)) {
                    state.aliases&=~bit(ZYDIS_REGISTER_RCX);
                    state.proved&=state.aliases;
                    if (!state.aliases) state.address=0;
                }
                if (target>=start && target<end && !push(static_cast<U32>(target),state,true)) return false;
                return !cond || push(next,state);
            }
            if (cond || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.operand_count_visible!=1) return false;
            if (!indexed_pointer(ins,v[0]) || v[0].mem.base!=base || v[0].mem.scale!=8)
                return separate(ip,state);
            if (!(state.aliases&bit(base)) || v[0].mem.index==base || !(sources&bit(v[0].mem.index))) return false;
            const auto at=std::int64_t(state.address)+v[0].mem.disp.value;
            if (at<=0 || at>=image.pe.image_size) return false;
            const auto table=static_cast<U32>(at);
            auto [it,added]=domains.try_emplace(table);
            auto &group=it->second;
            if (domains.size()>8 || sites.size()>1024) return false;
            const bool strict=(state.proved&bit(base))!=0;
            sites[ip]={ip,table,strict};
            // Only strictly reachable tables are allowed to seed
            // successors. A weak incoming path to that same table can
            // subsequently invalidate a previously proven loop fact.
            if (added) group.in=state;
            else if (!group.in.merge(state) && (group.visited || !strict)) return true;
            if (!strict && !group.visited) return true;
            group.visited=true;
            const auto *data=slots.byte_table(table);
            if (!data) return false;
            for (unsigned i=0;i<data->distinct;++i)
                if (!push(data->sorted[i],group.in,true)) return false;
            return true;
        }
        if (cat==ZYDIS_CATEGORY_CALL) {
            if (ins.raw.imm[0].is_relative) {
                const auto to=std::int64_t(next)+ins.raw.imm[0].value.s;
                // A recursive call at the canonical entry creates a
                // fresh activation. A call into the body does not.
                if (!ins.raw.imm[0].value.s || (to>start && to<end)) return false;
            }
            // Copies may cross different helpers. An ABI-only proof
            // for a saved copy must not certify a later restore.
            for (auto mask=state.aliases;mask;mask&=mask-1) {
                const auto id=std::countr_zero(mask);
                const auto how=preserved(ip,ins,static_cast<Reg>(ZYDIS_REGISTER_RAX+id));
                if (how==Preservation::Unknown) state.aliases&=~(1u<<id);
                if (how!=Preservation::Strict) state.proved&=~(1u<<id);
            }
            if (!state.aliases) state.address=0;
            return push(next,state);
        }
        if (fixed_width::literal_barrier(ins,image.pe.subsystem)) return false;
        const auto source=bit(byte_copy(ins,v));
        const bool copy=source && v[0].size==64 && (state.aliases&source);
        const bool proved=(state.proved&source)!=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &dst=v[i];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            // Includes implicit and partial writes (AH, MUL, CMOV).
            const auto keep=~bit(dst.reg.value);
            state.bytes&=keep;
            state.aliases&=keep;
            state.proved&=keep;
        }
        if (copy) {
            state.aliases|=bit(v[0].reg.value);
            if (proved) state.proved|=bit(v[0].reg.value);
        } else if (ins.mnemonic==ZYDIS_MNEMONIC_LEA && v[0].reg.value==base && ins.address_width==64 &&
                   v[1].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1].mem.base==ZYDIS_REGISTER_RIP) {
            if (const auto at=static_address(image,ip,ins,v[1]);at && *at) {
                if (*at!=state.address) state.aliases=state.proved=0;
                state.address=*at;
                state.aliases|=bit(base);
                state.proved|=bit(base);
            }
        }
        if (!state.aliases) state.address=0;
        if (sources&source) state.bytes|=bit(v[0].reg.value);
        else state.bytes|=bit(byte_load(ins,v));
        return push(next,state);
    }

    bool run(Sites &out) {
        ids.assign(end-start,-1);
        bytes.resize(end-start);
        entries.resize(end-start);
        points.reserve(std::min<U32>(16384,(end-start)/3));
        fuel=std::clamp(3u*(end-start),4096u,256u*1024);
        if (!push(start,{})) return false;
        while (!work.empty()) {
            auto &point=points[work.back()];
            work.pop_back();
            point.pending=false;
            const auto ip=point.ip;
            const auto off=ip-start;
            auto &seen=bytes[off];
            Ins ins;
            Operand v[ZYDIS_MAX_OPERAND_COUNT];
            if (seen==255 || !intel_decoder().read_data(image.at(ip,true),ins,v) ||
                !ins.length || ins.length>end-ip || (seen && seen!=ins.length)) return false;
            if (!seen) {
                if (ip!=start && ((paths.root && paths.root(ip)) ||
                    (paths.enters && paths.enters(ip,start,end)))) return false;
                seen=ins.length;
                for (unsigned i=1;i<ins.length;++i) {
                    if (bytes[off+i]) return false;
                    bytes[off+i]=255;
                }
            }
            if (!transfer(ip,ins,v,point.before)) return false;
        }
        if (sites.size()<2) return false;
        for (const auto &[address,group]:domains) if (!group.visited) return false;
        for (const auto &[ip,table]:switches)
            for (auto pc=table.proof_start+1;pc<=ip;++pc)
                if (entries[pc-start]) return false;
        out.reserve(sites.size());
        for (const auto &[ip,site]:sites) out.push_back(site);
        return !out.empty();
    }
};
} // namespace

bool TransferPaths::threaded_table(const Image &image,FilePointers &slots,U32 site,
    const Operand &memory,TransferTargets &out,DispatchInput *dispatch) const {
    const auto base=memory.mem.base,index=memory.mem.index;
    if (image.sysv_abi() || !previous || !root || (!decoded && !enters) ||
        gpr_number(base)<0 || base==ZYDIS_REGISTER_RSP || index==ZYDIS_REGISTER_NONE || base==index)
        return false;
    auto &cache=slots.dispatch;
    if (!cache || cache->version!=revision || site<cache->start || site>=cache->end || cache->reg!=base) {
        // No new owner scan for a plain register jump, a word table,
        // a fixed index, or a byte table the usual walk already solved.
        if (!nearby_byte(image,*this,site,index)) return false;
        const auto owner=image.runtime_piece(site);
        if (!owner || !owner->win64_unwind || owner->begin!=owner->entry ||
            owner->end!=owner->entry_end || owner->end<=owner->begin || owner->handler ||
            owner->end-owner->begin>256*1024 || image.go_code(site)) return false;
        const auto size=owner->end-owner->begin;
        if (!image.readonly_section(owner->begin,size,true) || !image.contiguous_code(owner->begin,size) ||
            !image.loader_unchanged(owner->begin,size)) return false;
        cache=std::make_unique<FilePointers::Threaded>();
        cache->start=owner->begin;
        cache->end=owner->end;
        cache->reg=base;
        cache->version=revision;
        Dispatch graph{image,slots,*this,cache->start,cache->end,base};
        if (!graph.run(cache->sites)) cache->sites.clear();
    }
    out.depends_on(cache->start);
    out.depends_on(cache->end-1);
    const auto it=std::lower_bound(cache->sites.begin(),cache->sites.end(),site,
        [](const auto &e,U32 key){return e.ip<key;});
    if (it==cache->sites.end() || it->ip!=site) return false;
    if (!it->strict) {
        if (!dispatch) return false;
        dispatch->abi_byte_table=it->table;
        out.complete=false;
        return true;
    }
    const auto *table=slots.byte_table(it->table);
    if (!table) return false;
    out.byte_table=it->table;
    out.values.assign(table->sorted.begin(),table->sorted.begin()+table->distinct);
    return true;
}
} // namespace dfa::native::xref
