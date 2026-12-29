#pragma once
#include "native_memory_ssa.hpp"
#include "native_dominance.hpp"
#include <map>

namespace dfa::native {

// A projected SSA view numbers only the physical writes relevant to
// one location. Map the resulting operands back to CFG instruction IDs
// before any caller can observe them. The view is consumed immediately.
struct ScalarDefinitions {
    const FunctionCFG &cfg;
    std::span<const unsigned> writes;
    unsigned rank(unsigned pos) const {
        return static_cast<unsigned>(std::ranges::lower_bound(writes,pos)-writes.begin());
    }
    BraunSSA::View view(unsigned before,bool direct=false) const {
        const auto block=cfg.owner[direct ? writes.back() : before];
        return {
            block,direct ? static_cast<unsigned>(writes.size()) : rank(before),direct ? block : cfg.owner.front(),
            [this](unsigned b) {return std::pair{rank(cfg.blocks[b].first),rank(cfg.blocks[b].last+1)};},
            [this,direct](unsigned b) {return direct ? std::span<const unsigned>{} : cfg.predecessors(b);},
            [this](unsigned b) {return cfg.external(b) || cfg.call_entry(b,cfg.instructions.front().ip);}
        };
    }
    BraunSSA::Sources sources(const auto &ssa) const {
        auto result=ssa.sources();
        for (auto &pos:result.writers) pos=writes[pos];
        return result;
    }
};

// A structured expression may visit a shared return twice, once for
// each branch. The physical dependencies are still the same. Resolve
// them once over FunctionCFG, then give only demanded ranges a place
// in the renderer state. Coordinates are relative to RSP at entry.
class ScalarMemory {
    using I64=std::int64_t;
    using U32=std::uint32_t;
    static constexpr unsigned absent=FunctionCFG::absent;
    struct Access {
        MemoryUse use;
        unsigned region;
        bool read,write;
        unsigned lane=absent;
        bool demanded=false;
    };
    std::map<U32,Access> accesses;
    std::vector<U32> aliases;
    std::vector<MemoryUse> lanes;
    bool consumed=true;
public:
    bool empty() const { return accesses.empty(); }
    unsigned size() const { return static_cast<unsigned>(lanes.size()); }
    bool all_consumed() const { return consumed; }
    bool below(I64 floor) const {
        return std::ranges::any_of(accesses,[&](const auto &item){return item.second.use.address<floor;});
    }
    const MemoryUse &operator[](unsigned lane) const { return lanes[lane]; }
    bool contains(U32 ip) const { return accesses.contains(ip); }
    unsigned lane(U32 ip) const { return accesses.at(ip).lane; }
    const MemoryUse &at(U32 ip) const { return accesses.at(ip).use; }
    bool needed(U32 ip) const { return accesses.at(ip).demanded; }
    // Project only the first external operand and the final definition
    // of each live lane in a region. The event evaluator handles all
    // intermediate versions in their physical instruction order.
    void operands(const auto &read,const auto &write) const {
        std::vector<unsigned> seen(size(),absent),defined(size(),absent);
        for (const auto &[ip,op]:accesses) {
            if (op.lane==absent) continue;
            if (op.read && seen[op.lane]!=op.region) read(op.region,op.lane);
            seen[op.lane]=op.region;
            if (!op.demanded || defined[op.lane]==op.region) continue;
            defined[op.lane]=op.region;
            write(op.region,op.lane);
        }
    }
    bool add(U32 ip,const MemoryUse &use,unsigned actions,unsigned region) {
        if (!use.bits || use.bits>64 || use.bits%8) return false;
        const bool read=actions&ZYDIS_OPERAND_ACTION_MASK_READ;
        const bool write=actions&ZYDIS_OPERAND_ACTION_MASK_WRITE;
        // No masked or conditional store can define an entire scalar.
        if ((!read && !write) || (write && !(actions&ZYDIS_OPERAND_ACTION_WRITE))) return false;
        return accesses.emplace(ip,Access{use,region,read,write}).second;
    }
    // An external pointer can refer to a caller home. The frame proof
    // forbids taking an address into this function's private allocation.
    void external_write(U32 ip) { aliases.push_back(ip); }

    // A renderer that emits explicit versions also needs the operand
    // of a full redefinition, to distinguish it from an initial spill.
    using Links=std::map<U32,BraunSSA::Sources>;
    bool link(const FunctionCFG &cfg,const Dominators &dom,bool saved_homes,Links *links=nullptr) {
        if (empty()) return true;
        const auto count=cfg.instructions.size();
        std::vector<Access *> operations(count);
        std::map<I64,std::vector<unsigned>> events;
        for (auto &[ip,op]:accesses) {
            const auto pos=cfg.index_at(ip);
            if (pos==absent) return false;
            operations[pos]=&op;
            if (!op.write) continue;
            // An eight-byte use can start in the preceding word. Keep
            // all such candidates and let MemorySSA test byte overlap.
            const auto first=op.use.address>>3,last=(op.use.end()-1)>>3;
            for (auto word=first-1;word<=last;++word) events[word].push_back(pos);
        }
        if (!aliases.empty()) {
            for (auto ip:aliases) {
                const auto pos=cfg.index_at(ip);
                if (pos==absent) return false;
                for (auto word=1;word<=4;++word) events[word].push_back(pos);
            }
            for (auto word=1;word<=4;++word) std::ranges::sort(events[word]);
        }
        unsigned work=static_cast<unsigned>(std::clamp<std::size_t>(128*count,8192,1048576));
        for (auto &[ip,op]:accesses) {
            const bool home=op.use.address>0;
            if (!op.read && !home && !links) continue;
            const auto before=cfg.index_at(ip);
            const auto &writes=events[op.use.address>>3];
            const ScalarDefinitions definitions{cfg,writes};
            // If every candidate write is in a single dominating
            // block, querying at its exit is equivalent. A long chain
            // of unrelated joins need only be proved once, by dom.
            const auto *only=!writes.empty() && cfg.owner[writes.front()]==cfg.owner[writes.back()] ?
                operations[writes.back()] : nullptr;
            const bool direct=only && cfg.owner[writes.back()]!=cfg.owner[before] &&
                only->region!=op.region && dom.dominates(only->region,op.region);
            const MemorySSA ssa(definitions.view(before,direct),work,op.use,[&](unsigned i) {
                const auto *store=operations[writes[i]];
                if (!store) return MemoryDef::barrier();
                return MemoryDef{store->use.address,store->use.bits/8};
            });
            if (ssa.bounded()) return false;
            const auto sources=definitions.sources(ssa);
            if (sources.unresolved) return false;
            if (links) links->emplace(ip,sources);
            // A home is uninitialized at ABI entry. Only the verified
            // incoming spill can populate it, and only once on each path.
            if (home && op.write && (saved_homes || !sources.from_entry || !sources.writers.empty())) return false;
            if (!op.read) continue;
            if (sources.from_entry && !(home && saved_homes)) return false;
            for (auto i:sources.writers) {
                auto *writer=operations[i];
                if (!writer || writer->use.address!=op.use.address || writer->use.bits!=op.use.bits) return false;
                writer->demanded=true;
            }
        }
        std::map<std::pair<I64,unsigned>,unsigned> assigned;
        for (auto &[ip,op]:accesses) {
            if (op.write && !op.demanded) consumed=false;
            if (!op.read && !op.demanded) continue;
            const auto [it,fresh]=assigned.try_emplace(std::pair{op.use.address,op.use.bits},size());
            if (fresh) lanes.push_back(op.use);
            op.lane=it->second;
        }
        return true;
    }
};
} // namespace dfa::native
