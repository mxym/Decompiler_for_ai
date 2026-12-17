#pragma once
#include "native_function.hpp"
#include <array>

namespace dfa::native {
// A short caller's values on return from one directly observed integer leaf.
// Zero means no surviving argument. Register numbers are relative to RAX.
struct CallFrame {
    std::array<unsigned,16> surviving{};
    std::uint32_t first=0,end=0;
    unsigned result_bits=0,caller_bits=0;
};
// Win64 can spill register inputs before the first SUB RSP. Track
// the incoming slots separately from the outgoing call's shadow space.
struct IncomingHomes {
    std::array<unsigned,4> bits{};
    bool save(const FunctionOp &op);
    bool contains(const ZydisDecodedOperand &memory) const;
};
// Exact integer reads before the first definition, and the registers
// actually overwritten by one completely decoded straight-line helper.
struct RegisterLeaf {
    unsigned inputs=0,result=0;
    std::uint32_t written=0;
    std::array<unsigned,6> widths{};
};
std::optional<RegisterLeaf> register_leaf(const Image &image,std::uint32_t target,
                                          std::optional<std::uint64_t> *full_literal=nullptr);
std::optional<std::string> evaluate_call_tail(const FunctionCode &code,const CallFrame &frame,
                                              bool sysv,std::vector<NativeLine> &fields);
std::optional<std::string> call_result(const Image &image,const FunctionCode &code,
                                       std::uint32_t start,std::vector<NativeLine> &fields,unsigned caller_bits);
} // namespace dfa::native
