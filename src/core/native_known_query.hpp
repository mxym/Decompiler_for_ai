#pragma once
#include "native_known_facts.hpp"
#include <array>
#include <functional>
#include <span>
#include <vector>

namespace dfa::native {
struct FunctionCode;
struct FunctionCFG;
struct Image;
struct FlowListing;
struct ProofRange {
    std::uint32_t first=UINT32_MAX,last=0;
    void include(std::uint32_t ip) {
        if (ip<first) first=ip;
        if (ip>last) last=ip;
    }
    void include(ProofRange p) {
        if (p.first!=UINT32_MAX) { include(p.first); include(p.last); }
    }
};
struct PathDecision {
    std::optional<bool> direction;
    std::uint32_t first=0,last=0;
    unsigned count=0;
    bool first_taken=false,last_taken=false;
};

enum class IntegerScope : std::uint8_t { Local,Literal,Index };
struct IntegerProof {
    fixed_width::KnownFacts value;
    unsigned stack_offset=0;
    bool unchanged_entry=false,bounded=false;
    ProofRange witnesses;
};

// Values for a single actual call, before the first callee instruction.
// Only exact, zero-extended GPR values are accepted. Contextual results
// never enter the per-function memo for unconstrained queries.
struct IntegerInputs {
    std::array<std::uint32_t,16> values{};
    unsigned known=0;
    // A caller may supply either a literal or an unsigned interval.
    // The latter requires a checked load and a proof of every write
    // to the same bytes on all reachable paths.
    struct Load {unsigned position;std::uint32_t value,last=value;};
    std::vector<Load> loads;
};
struct IntegerDemand {
    unsigned position,reg;
    fixed_width::KnownFacts value{};
};
// Optional physical check, one window per distinct use. A biased
// comparison can admit more elements than the actual loop visits.
// This additional footprint must never narrow a register interval.
struct IndexWindow {std::uint64_t first=UINT64_MAX,last=0;};
// Demands from the same caller share equations and a single allowance.
// No result is published if any part of the solve is incomplete.
// A caller-specific preservation witness is borrowed only by this solve.
// Its nested proofs debit the same allowance. With no witness a CALL
// always ends the reaching definition.
using IntegerPreservation=std::function<bool(unsigned,unsigned,const ZydisDecodedInstruction &)>;
bool entered_registers(const Image &image,const FunctionCFG &cfg,std::span<IntegerDemand> demands,
                       const IntegerInputs &actual,unsigned &remaining,const IntegerPreservation &preserves={},
                       std::span<IndexWindow> windows={});
IntegerProof entered_register(const Image &image,const FunctionCFG &cfg,unsigned position,
                              unsigned reg,const IntegerInputs &actual,unsigned &remaining);

// An indexed LEA can precede its guarding branch. The returned base
// still denotes the same physical value at the memory use. Offsets
// include the LEA displacement, with inclusive byte-address bounds.
struct GuardedAddress {
    unsigned base;
    std::int64_t low,high;
    unsigned stride_shift;
};
// Signed constant change of one 32- or 64-bit GPR. The instruction
// width still determines whether a cursor may wrap or lose high bits.
std::optional<std::int64_t> integer_stride(const ZydisDecodedInstruction &,const ZydisDecodedOperand *);

// A zero-based subscript or pointer cursor advancing to a checked
// end. The returned offsets are inclusive. A pointer requires an
// unchanged base supplied by the caller throughout the walk.
struct WalkExtent {unsigned last,update;};
std::optional<WalkExtent> entered_walk(const Image &image,const FunctionCFG &cfg,
    unsigned position,unsigned reg,unsigned base,const IntegerInputs &actual,unsigned &remaining);

std::optional<GuardedAddress> entered_address(const Image &image,const FunctionCFG &cfg,
    unsigned position,unsigned reg,const IntegerInputs &actual,unsigned &remaining);

// A physical GPR at an instruction, before that instruction executes.
// Local queries may not cross a basic block edge. Index queries also
// retain partial register setters and infeasible incoming edges.
unsigned integer_work(const FunctionCFG &cfg,IntegerScope scope);
IntegerProof known_register(const Image &image,const FunctionCode &code,std::uint32_t ip,
                            ZydisRegister reg,IntegerScope scope,unsigned &remaining);

// A rendering shortcut requires a register-only path from the entry.
std::optional<bool> known_prefix(const Image &image,const FunctionCode &code,std::uint32_t ip);

// Flow queries carry the actual entry, which may not be the first
// instruction of a hot / cold listing. Both views share the same
// register equations, edge refinement and charged cache.
IntegerProof known_register(const Image &image,const FlowListing &code,const FunctionCFG &cfg,
                            std::uint32_t entry,std::uint32_t ip,ZydisRegister reg,unsigned &remaining);
PathDecision known_path(const Image &image,const FlowListing &code,const FunctionCFG &cfg,
                        std::uint32_t entry,unsigned branch,unsigned &remaining);
} // namespace dfa::native
