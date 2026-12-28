#pragma once
#include "native_stack_reads.hpp"

namespace dfa::native {
// Evidence for one direct Win64 call, with the integer and scalar
// alternatives at the same ordinal. This record does not own a
// pointer into the listing that produced it.
struct WinRegisterSetup {
    using Byte=std::uint8_t;
    using Quad=std::array<Byte,4>;
    Quad bits{},fresh{},written{},lanes{},typed{},scalars{};
    std::array<std::uint64_t,4> integer{},floating{};
    Byte gpr=0,xmm=0,original=0,inherited=0,duplicates=0;
    Byte literals=0,assigned=0;
    // Candidate preparations since the last conditional split. A
    // setup in only one arm is a possible extra, never a must-write.
    Byte recent=0,common=0;
    bool unknown=false,reset=false,saved_input=false,saved_memory=false,stack=false;
};

// Three separate questions: which positions have consumers, which
// values could reach a further call, and which values must be set
// by this particular caller. A result never changes the prototype.
struct WinRegisterUse {
    using Byte=std::uint8_t;
    std::array<Byte,4> bits{};
    Byte count=0,vectors=0,required=0,demanded=0,relayed=0;
    bool valid=false,closed=false,declared=false,precise=false,peers=false;
    bool corroborated=false,receiver=false,partial=false,independent_value=false;
    Byte optional_last=0;

    bool match(const WinRegisterSetup &,bool &check_peers) const;
};

WinRegisterUse win64_register_use(const Image &,std::uint32_t target,
                                  const CallInputs &,const WinEntryReads &);
} // namespace dfa::native
