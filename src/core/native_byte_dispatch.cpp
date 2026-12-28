#include "native_xref_flow.hpp"
#include "native_xref_decode.hpp"
#include "native_switch.hpp"
#include "native_value_bits.hpp"

#include <algorithm>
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
// projection of the owner. Track one table register and the byte load
// immediately before the transfer. No value at function entry is known.
struct State {
    U32 address=0;
    Reg index=ZYDIS_REGISTER_NONE;
    bool strict=false;

    bool merge(const State &other) {
        const auto before=*this;
        if (address!=other.address) address=0;
        strict&=other.strict && address!=0;
        if (index!=other.index) index=ZYDIS_REGISTER_NONE;
        return address!=before.address || strict!=before.strict || index!=before.index;
    }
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
    std::map<U32,Preservation> calls;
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
    Preservation preserved(U32 ip,const Ins &ins) {
        using P=Preservation;
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64) return P::Unknown;
        if (!ins.raw.imm[0].is_relative) return win64_nonvolatile_gpr(base) ? P::Abi : P::Unknown;
        const auto dest=std::int64_t(ip)+ins.length+ins.raw.imm[0].value.s;
        if (dest<=0 || dest>=image.pe.image_size) return P::Unknown;
        const auto key=static_cast<U32>(dest);
        if (const auto it=calls.find(key);it!=calls.end()) return it->second;
        if (calls.size()>=128) return P::Unknown;
        const bool proved=direct_call_preserves(image,ip,ins,base,false) ||
            (direct_selector_untouched(image,ip,ins)&(1u<<gpr_number(base)));
        const auto how=proved ? P::Strict : win64_nonvolatile_gpr(base) &&
            direct_call_preserves(image,ip,ins,base,true) ? P::Abi : P::Unknown;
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
        const auto reg=state.index;
        state.index=ZYDIS_REGISTER_NONE;
        if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || ins.mnemonic==ZYDIS_MNEMONIC_XBEGIN ||
            ins.mnemonic==ZYDIS_MNEMONIC_XABORT || ins.mnemonic==ZYDIS_MNEMONIC_XEND ||
            ins.mnemonic==ZYDIS_MNEMONIC_INT3 || cat==ZYDIS_CATEGORY_INTERRUPT) return false;
        if (terminal_instruction(ins,image.pe.subsystem)) return true;

        if (cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            const bool cond=cat==ZYDIS_CATEGORY_COND_BR;
            if (ins.raw.imm[0].is_relative) {
                const auto target=std::int64_t(next)+ins.raw.imm[0].value.s;
                // LOOP also changes its implicit counter register.
                if (cond && base==ZYDIS_REGISTER_RCX &&
                    (ins.mnemonic==ZYDIS_MNEMONIC_LOOP || ins.mnemonic==ZYDIS_MNEMONIC_LOOPE ||
                     ins.mnemonic==ZYDIS_MNEMONIC_LOOPNE)) state={};
                if (target>=start && target<end && !push(static_cast<U32>(target),state,true)) return false;
                return !cond || push(next,state);
            }
            if (cond || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.operand_count_visible!=1) return false;
            if (!indexed_pointer(ins,v[0]) || v[0].mem.base!=base || v[0].mem.scale!=8)
                return separate(ip,state);
            if (!state.address || reg==ZYDIS_REGISTER_NONE || reg!=v[0].mem.index || reg==base) return false;
            const auto at=std::int64_t(state.address)+v[0].mem.disp.value;
            if (at<=0 || at>=image.pe.image_size) return false;
            const auto table=static_cast<U32>(at);
            auto [it,added]=domains.try_emplace(table);
            auto &group=it->second;
            if (domains.size()>8 || sites.size()>1024) return false;
            sites[ip]={ip,table,state.strict};
            // Only strictly reachable tables are allowed to seed
            // successors. A weak incoming path to that same table can
            // subsequently invalidate a previously proven loop fact.
            if (added) group.in=state;
            else if (!group.in.merge(state) && (group.visited || !state.strict)) return true;
            if (!state.strict && !group.visited) return true;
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
            if (state.address) {
                const auto how=preserved(ip,ins);
                if (how==Preservation::Unknown) state.address=0;
                state.strict&=how==Preservation::Strict;
            }
            return push(next,state);
        }
        if (fixed_width::literal_barrier(ins,image.pe.subsystem)) return false;
        state.index=byte_load(ins,v);
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &dst=v[i];
            if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                enclosing64(dst.reg.value)!=base) continue;
            if (!i && ins.mnemonic==ZYDIS_MNEMONIC_MOV && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                dst.size==64 && v[1].reg.value==base) continue;
            state.address=0;
            if (!i && ins.mnemonic==ZYDIS_MNEMONIC_LEA && dst.size==64 && ins.address_width==64 &&
                v[1].type==ZYDIS_OPERAND_TYPE_MEMORY && v[1].mem.base==ZYDIS_REGISTER_RIP)
                state.address=static_address(image,ip,ins,v[1]).value_or(0);
            state.strict=state.address!=0;
        }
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
        const auto length=previous(site);
        if (!length || length>site) return false;
        Ins ins;
        Operand v[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        if (!intel_decoder().read(image.at(site-length,true),ins,v) || ins.length!=length ||
            byte_load(ins,v)!=index) return false;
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
