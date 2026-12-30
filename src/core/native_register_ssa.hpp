#pragma once
#include "native_function_cfg.hpp"
#include "native_micro_ir.hpp"
#include <functional>
#include <optional>

namespace dfa::native {

// One live variable at one use. Definitions of unrelated locations and
// unused phis are never created. A partial write defines an insert whose
// retained input can be requested at that instruction, not at the use.
struct SSARegister {
    enum class Bank : std::uint8_t { Gpr, LowVector, Flag };
    Bank bank;
    unsigned id;
    std::uint64_t bits;
    MicroAccess access(const MicroOp &op) const;
};

// A query owns the value and operand arrays, not the CFG. Instruction
// and edge IDs refer to that frozen graph. A new query gets a fresh
// work budget even when every operand decode is already cached.
class BraunSSA {
public:
    using Id=unsigned;
    static constexpr Id unknown=0,entry=1;
    enum class Step { Pass, Write, Barrier };
    // Resolve the first reaching definition in one block. A linear
    // projection has the same transfer and charging rules as a phi arm.
    static Step prefix(unsigned first,unsigned &before,unsigned &work,auto &&transfer,bool *bounded=nullptr) {
        while (before>first) {
            if (!work) {
                if (bounded) *bounded=true;
                return Step::Barrier;
            }
            --work;
            const auto step=transfer(--before);
            if (step!=Step::Pass) return step;
        }
        return Step::Pass;
    }
    // A known linear history is charged by its caller. Stream it once
    // for all requested register parts, including deferred spill events.
    static bool project_registers(std::span<const std::uint32_t> path,auto pending,auto visit) {
        if (!pending()) return true;
        auto before=static_cast<unsigned>(path.size()),work=before;
        return prefix(0,before,work,[&](unsigned i) {
            if (!visit(i,path[i])) return Step::Barrier;
            return pending() ? Step::Pass : Step::Write;
        })!=Step::Barrier;
    }
    enum class Kind { Unknown, Entry, Write, Phi };
    struct Value {
        Kind kind=Kind::Unknown;
        unsigned block=FunctionCFG::absent;
        unsigned position=FunctionCFG::absent; // writer index for Write
        unsigned first=0,count=0;
        Id representative=unknown;
    };
    struct Input {
        unsigned predecessor;
        Id value;
    };
    struct Sources {
        std::vector<unsigned> writers;
        bool from_entry=false,unresolved=false;
    };
    // Optional subset that reaches the query through at least one
    // selected block exit. The use prefix has its own transfer.
    struct Via {
        std::vector<unsigned> exits;
        Sources sources;
    };
    using Transfer=std::function<Step(unsigned)>;
    using Special=std::function<Step(unsigned,const MicroOp &)>;
    // A transient projection may index only memory definitions. Blocks
    // keep the original graph IDs, with a half-open range in that space.
    // No callback or reference is retained after the constructor returns.
    struct View {
        unsigned block,before,initial;
        std::function<std::pair<unsigned,unsigned>(unsigned)> bounds;
        std::function<std::span<const unsigned>(unsigned)> predecessors;
        std::function<bool(unsigned)> external{};
    };
    BraunSSA(const View &view,unsigned &work,const Transfer &transfer);
    // A first loop iteration may enter only by fallthrough. Bind the
    // request to that physical exit, without the latch's back edge.
    enum class Point { Before, Fallthrough };
    BraunSSA(const FunctionCFG &cfg,std::uint32_t start,unsigned before,unsigned &work,const Transfer &transfer,
             Point point=Point::Before);
    BraunSSA(const FunctionCFG &cfg,std::uint32_t start,unsigned before,unsigned &work,
             const Image &image,SSARegister reg,const Special &special={},const FunctionCode *code=nullptr);
    // Edge predicates live on raw phi operands. A value-only consumer
    // may use root() to skip an entire trivial component instead.
    Id requested() const { return values.size()>2 ? 2 : unknown; }
    unsigned size() const { return static_cast<unsigned>(values.size()); }
    Id root() const { return values.empty() ? unknown : canonical(requested()); }
    Id canonical(Id id) const { return values[id].representative; }
    const Value &operator[](Id id) const { return values[id]; }
    std::span<const Input> inputs(Id id) const {
        const auto &node=values[id];
        return std::span(args).subspan(node.first,node.count);
    }
    struct Recurrence {
        unsigned header=FunctionCFG::absent;
        unsigned initial=FunctionCFG::absent;  // invocation or sole preheader
        unsigned position=FunctionCFG::absent; // invariant or single update
    };
    static std::optional<Recurrence> recurrence(const FunctionCFG &cfg,std::uint32_t start,
        unsigned header,unsigned &work,const Transfer &transfer);
    Sources sources(Via *via=nullptr) const;
    using Filter=std::function<std::uint32_t(unsigned,unsigned,std::uint32_t)>;
    using Reach=std::function<void(const Value &,std::uint32_t)>;
    bool project(std::uint32_t states,unsigned &work,const Filter &edge,const Reach &emit) const;
    bool bounded() const { return exhausted; }
private:
    bool exhausted=false;
    std::vector<Value> values;
    std::vector<Input> args;
    void seal();
};
} // namespace dfa::native
