#pragma once
#include "native_decode.hpp"
#include <vector>

namespace dfa::native {
struct FunctionCode;
struct FunctionOp;

struct ArrayWalk {
    // In a rotated loop the latch falls through to the head, which can
    // have a higher RVA. The two locations do not describe a byte range.
    std::uint32_t head, latch;
    ZydisRegister base;
    std::uint32_t stride;
    std::vector<std::uint32_t> accesses;
    unsigned argument=0; // One-based integer/pointer input, if copied intact.
    // With an index, base stays fixed and each access is at its original
    // displacement + i * stride, including the instruction's address scale.
    ZydisRegister index=ZYDIS_REGISTER_NONE;
};
std::vector<ArrayWalk> array_walks(const Image &image,const FunctionCode &code);
// Return the subset of live GPRs preserved at this ABI boundary.
unsigned preserved_call_registers(const Image &image,std::uint32_t ip,const FunctionOp &op,unsigned live,unsigned &probes);
// Bits relative to RAX for GPRs unchanged along every returning edge of
// a single-entry loop. Unknown transfers discard the whole mask.
// Pass only registers that still hold an input. Across ordinary calls the
// result is restricted to nonvolatile registers under the image's ABI.
unsigned invariant_registers(const Image &image,const FunctionCode &code,std::uint32_t head,
                             unsigned back_edges,unsigned candidates);
} // namespace dfa::native
