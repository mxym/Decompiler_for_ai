#pragma once
#include "native_abi_frame.hpp"

namespace dfa::native {

// Physical changes to the stack base. The unwind record, exits and
// validity of any memory uses are separate obligations of the consumer.
struct Win64Prologue {
    using Op=Image::FrameOp;
    Win64PointerFrame frame;
    std::array<Op,20> steps{}; // Eight GPRs, allocation, frame register, ten XMMs.
    unsigned count=0,pushed=0;
    std::span<const Op> proof() const { return std::span(steps).first(count); }

    bool push(unsigned off,ZydisRegister reg);
    bool home(unsigned off,unsigned id,unsigned slot);
    bool allocate(unsigned off,unsigned bytes);
    bool anchor(unsigned off,unsigned bias);
    std::optional<unsigned> bias(const FunctionOp &op) const;
    bool spill(unsigned off,unsigned reg,unsigned slot);
    bool aligned() const { return (frame.bytes+8*frame.count)%16==8; }
    bool based() const { return base!=0; }
    unsigned xmm() const { return vectors; }
    unsigned saved() const { return pushed|homes|(vectors<<16); }
private:
    unsigned base=0,vectors=0,homes=0;
};

unsigned immediate_frame_bytes(const ZydisDecodedInstruction &,const ZydisDecodedOperand *);
bool copy_stack_base(const ZydisDecodedInstruction &,const ZydisDecodedOperand *);
std::optional<unsigned> win64_prepared_saves(const Image &,const FunctionCode &,
                                             std::uint32_t begin,std::uint32_t end);

} // namespace dfa::native
