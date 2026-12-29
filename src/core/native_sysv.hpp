#pragma once
#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace dfa::native {
struct Image;
struct FunctionCode;
struct FunctionBody;

// KnownCall::count and widths describe only the six integer positions.
// The SSE bank has its own numbering. A stack read is relative to RSP at
// the CALL, before the return address is pushed, regardless of bank use.
struct SysVCall {
    struct StackRead {
        std::uint32_t offset;
        std::uint8_t read_bits,store_bits;
    };
    std::array<std::uint8_t,8> vectors{};
    // AL controls the conditional save area. Only proven physical
    // reads are shown, with the original upper bound kept separately.
    std::optional<std::uint8_t> variadic_al;
    std::vector<StackRead> stack;
    std::string import;
    // One plus the index of the next integer argument, zero for SSE
    // inputs after the integer bank or when the ordering is unknown.
    std::array<std::uint8_t,8> before{};
    bool declaration_only=false;
    // Set only by a verified fixed signature. A pointer has the same
    // physical width as size_t but is not an integer literal position.
    std::uint8_t integer_slots=0;
    struct Constant {
        std::uint64_t value;
        std::array<std::uint32_t,4> sources;
        std::uint8_t slot,size;
    };
    std::vector<Constant> constants;
    std::size_t storage_bytes() const {
        return sizeof(*this)+stack.capacity()*sizeof(StackRead)+constants.capacity()*sizeof(Constant)+
            import.capacity()+1;
    }
    void append_inputs(std::string &text,unsigned position=0) const;
};

bool sysv_import_call(const Image &image,std::uint32_t ip);
void bind_sysv_imports(const Image &image,FunctionCode &code,FunctionBody &body);
void bind_sysv_calls(const Image &image,FunctionCode &code,FunctionBody &body,std::uint32_t entry);
}
