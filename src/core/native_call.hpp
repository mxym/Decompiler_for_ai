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
// One query can try the short call-result renderer and then the
// structured scalar renderer. Retain the last complete proof only, not
// the child arena. Both modes are represented in the same summary.
class ScalarCalls {
public:
    struct Summary {
        std::optional<RegisterLeaf> direct,framed;
        bool home_only=false;
    };
    static constexpr unsigned allowance=65536;
    const Summary *read(const Image &image,std::uint32_t target,unsigned &remaining);
private:
    static std::optional<RegisterLeaf> straight(const Image &,std::uint32_t,FunctionCode &,unsigned &work);
    static std::optional<RegisterLeaf> frame(const Image &,std::uint32_t,const FunctionCode &,
                                              bool &home_only,unsigned &work);
    struct Saved {
        const Image *image;
        std::uint32_t start,end;
        bool bounded;
        unsigned cost;
        Summary result;
    };
    std::optional<Saved> recent;
};
std::optional<std::string> evaluate_call_tail(const FunctionCode &code,const CallFrame &frame,
                                              const Image &image,std::vector<NativeLine> &fields);
std::optional<std::string> call_result(const Image &image,const FunctionCode &code,
                                       std::uint32_t start,std::vector<NativeLine> &fields,unsigned caller_bits,
                                       ScalarCalls &calls);
} // namespace dfa::native
