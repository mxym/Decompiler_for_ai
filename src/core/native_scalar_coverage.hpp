#pragma once
#include "native_scalar_memory.hpp"

namespace dfa::native {

// Prove that every input byte exists at the use. A later narrow write
// cannot uninitialize the remaining bytes of a previously valid word.
// This is weaker than a value identity, so the result never supplies a
// value for folding. Only closed, forward-only leaf CFGs may append to it.
class ScalarCoverage {
    using Mask=std::uint64_t;
    const FunctionCFG &cfg;
    unsigned &work;
    struct Lane {
        std::vector<unsigned> positions;
        struct Effect { Mask defined,invalid; };
        std::vector<Effect> effects;
        void add(unsigned pos,Mask defined,Mask invalid=0) {
            if (!defined && !invalid) return;
            positions.push_back(pos);
            effects.push_back({defined,invalid});
        }
    };
    std::array<Lane,16> gprs;
    Lane flags;
    std::map<std::int64_t,std::vector<unsigned>> bytes;

    BraunSSA::Sources before(unsigned pos,const Lane &lane,Mask required) const {
        const ScalarDefinitions defs{cfg,lane.positions};
        const BraunSSA ssa(defs.view(pos),work,[&](unsigned i) {
            const auto &e=lane.effects[i];
            if (e.invalid&required) return BraunSSA::Step::Barrier;
            return (e.defined&required)==required ? BraunSSA::Step::Write : BraunSSA::Step::Pass;
        });
        return defs.sources(ssa);
    }
public:
    ScalarCoverage(const FunctionCFG &graph,unsigned &remaining):cfg(graph),work(remaining) {}
    // A successful empty definition list with from_entry is a real
    // register input. An unresolved definition never establishes one.
    BraunSSA::Sources reg(unsigned pos,unsigned id,Mask required) const {
        return before(pos,gprs[id],required);
    }
    bool written(unsigned pos,unsigned id,Mask required) const {
        if (!required) return true;
        const auto args=reg(pos,id,required);
        return !args.unresolved && !args.from_entry && !args.writers.empty();
    }
    bool stack(unsigned pos,const MemoryUse &use,unsigned actions) {
        for (auto byte=use.address;byte<use.end();++byte) {
            auto &sites=bytes[byte];
            if (actions&ZYDIS_OPERAND_ACTION_MASK_READ) {
                const ScalarDefinitions defs{cfg,sites};
                const MemorySSA ssa(defs.view(pos),work,{byte,8},[&](unsigned){return MemoryDef{byte,1};});
                const auto source=ssa.sources();
                if (source.from_entry || source.unresolved || source.writers.empty()) return false;
            }
            if (actions&ZYDIS_OPERAND_ACTION_WRITE) sites.push_back(pos);
        }
        return true;
    }
    bool reads_flags(unsigned pos,std::uint32_t required) const {
        for (;required;required&=required-1) {
            const auto args=before(pos,flags,required&(~required+1u));
            if (args.unresolved || args.from_entry || args.writers.empty()) return false;
        }
        return true;
    }
    // A branch annotation names one physical producer. Split or
    // path-dependent flags cannot supply this particular form.
    std::optional<unsigned> flag_writer(unsigned pos,std::uint32_t required) const {
        std::optional<unsigned> writer;
        for (;required;required&=required-1) {
            const auto value=before(pos,flags,required&(~required+1u));
            if (value.unresolved || value.from_entry || value.writers.size()!=1 ||
                (writer && *writer!=value.writers.front())) return {};
            writer=value.writers.front();
        }
        return writer;
    }
    void define(unsigned pos,const MicroOp &op) {
        for (auto mask=op.gprs().written;mask;mask&=mask-1) {
            const auto id=std::countr_zero(mask);
            gprs[id].add(pos,op.gpr(id).replaced);
        }
        const auto f=op.flags();
        flags.add(pos,f.replaced&~f.undefined,f.undefined|(f.written&~f.replaced));
    }
};
} // namespace dfa::native
