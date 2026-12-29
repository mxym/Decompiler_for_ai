#pragma once
#include "native_known_facts.hpp"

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
