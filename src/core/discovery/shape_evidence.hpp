#pragma once
#include "../native_function.hpp"
#include <set>

namespace dfa::native::discovery {
// Heuristics only. Stop at the normal 4096-instruction body horizon.
// Require several independent sites. Four distinct wide states rule
// out a binary flag or a three-way comparison, repeated Boolean
// families rule out a single idiom, and two tables plus repeated byte
// fetches distinguish the dispatch hint from an ordinary switch.
struct ShapeEvidence {
    static constexpr unsigned horizon=4096,states=4,wide=0xffffu,returns=2;
    static constexpr unsigned families=4,density=8,products=2,tables=2,fetches=4;
    using U32=std::uint32_t;
    unsigned seen=0,ands=0,ors=0,xors=0,inverts=0,multiplies=0,bytes=0,back=0;
    std::array<std::set<U32>,16> tags;
    std::map<U32,unsigned> joins;
    std::string reference;
    void observe(const Image &,const FlowInstruction &,const ZydisDecodedInstruction &,const ZydisDecodedOperand *);
    std::string text(const std::map<U32,SwitchTable> &) const;
};
void describe_shape(const Image &,const FunctionCode &,NativeAnswer &);
} // namespace dfa::native::discovery
