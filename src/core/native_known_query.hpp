#pragma once
#include "native_known_facts.hpp"

namespace dfa::native {
struct FunctionCode;
struct FunctionCFG;
struct Image;

enum class IntegerScope : std::uint8_t { Local,Literal,Index };
struct IntegerProof {
    fixed_width::KnownFacts value;
    unsigned stack_offset=0;
    bool unchanged_entry=false,bounded=false;
};

// A physical GPR at an instruction, before that instruction executes.
// Local queries may not cross a basic block edge. Index queries also
// retain partial register setters and infeasible incoming edges.
unsigned integer_work(const FunctionCFG &cfg,IntegerScope scope);
IntegerProof known_register(const Image &image,const FunctionCode &code,std::uint32_t ip,
                            ZydisRegister reg,IntegerScope scope,unsigned &remaining);
} // namespace dfa::native
