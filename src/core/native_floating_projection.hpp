#pragma once
#include "native_abi_summary.hpp"
#include "native_scalar_schedule.hpp"
#include <bit>

namespace dfa::native {

// A straight scalar block has one occurrence of each instruction. Names
// refer to the defining occurrence (zero denotes entry), never to a
// decoder buffer or function arena. Keep the two low dwords distinct:
// a legacy SS write may leave a prior SysV result in XMM1[32..63].
struct FloatingProjection {
    static constexpr unsigned xmm(unsigned id) {return 16+2*id;}
    static constexpr unsigned upper(unsigned id) {return 48+id;}
    static constexpr unsigned flags=64;
    static constexpr unsigned limit=262144;
    using Lanes=std::uint64_t;
    static constexpr Lanes bit(unsigned lane) {return Lanes{1}<<lane;}
    enum class Kind : std::uint8_t { Entry, Integer, Bits, Copy, Zero, Math, Convert, Store, Compare, Select, Return };
    enum Usage : unsigned { Floating=1, Integer=2, Stored=4, Repeated=8 };
    struct Access {
        Lanes read=0,write=0,repeat=0;
        unsigned upper_from=0;
        void use(unsigned lane) {
            repeat|=read&bit(lane);
            read|=bit(lane);
        }
    };
    struct Operand {
        unsigned owner,lane;
        bool data() const {return lane<16 || lane==flags || (lane<48 && !(lane&1));}
        bool evidence() const {return lane>=48 || data();}
    };
    struct Step {
        std::uint32_t ip;
        unsigned first=0,end=0,index=0;
        Kind kind=Kind::Entry;
        bool upper_zero=false,repeated_slot=false,identity=false;
    };

    std::vector<Step> steps;
    std::vector<Operand> operands;
    unsigned cost=0,integers=0,reads=0,shared_gprs=0;
    AbiId convention=AbiId::Unknown;
    unsigned candidates=Floating|Integer|Stored;
    bool expression=true,program=true,writes=false;
    bool bind_math() const {return reads>1;}
    std::span<const Operand> inputs(const Step &step) const {
        return std::span(operands).subspan(step.first,step.end-step.first);
    }
    unsigned source(const Step &step,unsigned lane) const {
        for (const auto &v:inputs(step)) if (v.lane==lane) return v.owner;
        return 0;
    }
    unsigned result(unsigned usage) const {
        if (usage==Stored) return 0;
        return source(steps.back(),usage==Floating ? xmm(0) : 0);
    }

    bool bind(std::span<const Access> access,const AbiDescriptor &abi,bool secondary,AbiBudget &budget) {
        convention=abi.id;
        const auto end=static_cast<unsigned>(steps.size()-1);
        unsigned count=0;
        for (unsigned i=1;i<=end;++i) {
            const auto &part=access[i];
            const auto uses=std::popcount(part.read)+(steps[i].kind==Kind::Select);
            if (!budget.spend(1+uses+std::popcount(part.write)+(steps[i].kind==Kind::Compare))) return false;
            count+=uses;
        }
        operands.reserve(count);
        std::array<ScalarSchedule::LinearName,flags+1> names{};
        if (!ScalarSchedule::linear(names,end+1,[&](unsigned i,const auto &use,const auto &define) {
            const auto &part=access[i];
            auto &step=steps[i];
            step.first=static_cast<unsigned>(operands.size());
            for (auto r=part.read;r;r&=r-1) use(std::countr_zero(r));
            if (step.kind==Kind::Select) use(flags);
            for (auto w=part.write;w;w&=w-1) define(std::countr_zero(w));
            if (step.kind==Kind::Compare) define(flags);
            step.end=static_cast<unsigned>(operands.size());
        },[&](unsigned i,unsigned lane,const auto &name) {
            auto &step=steps[i];
            if (!name.owner && i!=end && lane<16 && lane!=4 && !(lane==0 && step.kind==Kind::Select)) {
                const auto pos=std::ranges::find(abi.gprs,lane);
                if (pos==abi.gprs.end()) return false;
                if (abi.shared_ordinals()) shared_gprs|=1u<<(pos-abi.gprs.begin());
            }
            if (lane==access[i].upper_from && lane) step.upper_zero=steps[name.owner].upper_zero;
            operands.push_back({name.owner,lane});
            return true;
        })) return false;

        // Propagate three possible sinks together. A store observes its
        // inputs before later memory operations, never after them. Count a
        // second path to an FP operation even for two uses in one opcode.
        std::vector<unsigned> used(steps.size());
        used[result(Floating)]|=Floating;
        used[result(Integer)]|=Integer;
        for (auto i=end-1;i;--i) {
            const auto &step=steps[i];
            if (step.kind==Kind::Store) {used[i]|=Stored; writes=true;}
            if (step.kind!=Kind::Copy && step.kind!=Kind::Zero && !(used[i]&Stored)) candidates&=used[i];
            // Multi-read expressions bind *every* arithmetic result
            // before substituting names. Repeated uses then observe a
            // single load or rounding, just like the ordered program.
            if (step.kind==Kind::Math && (used[i]&Repeated) && !bind_math()) expression=false;
            if (!budget.spend(step.end-step.first+1)) return false;
            for (const auto &v:inputs(step)) {
                if (!v.owner || !v.data()) continue;
                auto &parent=used[v.owner];
                if ((used[i]&Floating) && ((parent&Floating) || (v.lane<flags && (access[i].repeat&bit(v.lane)))))
                    parent|=Repeated;
                parent|=used[i];
            }
        }
        if (!writes) candidates&=~Stored;
        if (!result(Floating)) candidates&=~Floating;
        if (!result(Integer)) candidates&=~Integer;
        if (secondary) {
            for (auto lane:{xmm(1),xmm(1)+1}) {
                auto writer=source(steps.back(),lane);
                while (writer && steps[writer].identity) {
                    if (!budget.spend()) return false;
                    writer=source(steps[writer],lane);
                }
                // For a terminal SETcc the store and comparison rows
                // jointly account for all visible inputs.
                if (writer && !(steps[end-1].kind==Kind::Select && (used[writer]&Stored)))
                    candidates&=used[writer];
            }
        }
        expression&=(candidates&Floating)!=0;
        return candidates && (expression || program);
    }
};
} // namespace dfa::native
