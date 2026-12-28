#pragma once
#include "native_stack_reads.hpp"
#include "native_entry_reads.hpp"

namespace dfa::native {
// Evaluate only those straight-line effects needed to place indexed
// reads and choose proven successors. The caller supplies literal
// values, never addresses for this analysis to dereference.
class WinCallPath {
    using Ins=ZydisDecodedInstruction;
    using Operand=ZydisDecodedOperand;
    using Reg=ZydisRegister;
    using U64=std::uint64_t;
    using U32=std::uint32_t;
    static constexpr unsigned stack=5,missing=17;

    // A known integer (base=0), one original register plus an
    // offset, or an unknown value. Offsets wrap at machine width.
    struct Value {
        U64 value=0;
        unsigned base=missing;
        static Value literal(U64 v) {return {v,0};}
        bool known() const {return base==0;}
        Value add(Value b,bool subtract=false) const;
    };
    std::array<Value,16> regs{};
    U32 flags=UINT32_MAX;
    int memory=-1;
    Value location{};
    Value get(Reg r) const;
    Value address(const Ins &,const Operand &) const;
    Value definition(const Ins &,const Operand *) const;
    void compare(const Ins &,const Operand *);
    static std::optional<int> displacement(Value);
public:
    explicit WinCallPath(const WinPathInputs &);
    void step(const Ins &,const Operand *,int sp);
    std::optional<bool> branch(const Ins &) const;
    std::optional<int> position(unsigned operand) const {
        return memory==int(operand) ? displacement(location) : std::nullopt;
    }
    std::optional<int> relative(unsigned id) const {return displacement(regs[id]);}
};
} // namespace dfa::native
