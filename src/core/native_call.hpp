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
std::optional<std::string> evaluate_call_tail(const FunctionCode &code,const CallFrame &frame,
                                              bool sysv,std::vector<NativeLine> &fields);
std::optional<std::string> call_result(const Image &image,const FunctionCode &code,
                                       std::uint32_t start,std::vector<NativeLine> &fields,unsigned caller_bits);
} // namespace dfa::native
