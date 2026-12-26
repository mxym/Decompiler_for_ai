#pragma once

#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>

namespace dfa::native {
// A checked APX or AVX10.2 instruction. No reduced-register surrogate
// or implicit memory effect may escape into the legacy operand walkers.
struct ApxInstruction {
    enum class Transfer : std::uint8_t { None, Call, Jump, AbsoluteJump };
    std::uint8_t length=0;
    Transfer transfer=Transfer::None;
    std::uint8_t transfer_register=32;
    std::uint64_t absolute_target=0;
    bool address=false;
    std::optional<std::uint64_t> reference;
    std::uint32_t flags_written=0,flags_defined=0;
    std::uint32_t possible_flags=UINT32_MAX;
    bool enhanced_compare=false;
    bool terminal() const { return transfer==Transfer::Jump || transfer==Transfer::AbsoluteJump; }
};

struct ApxMove {
    // Only bit-preserving moves. A source is a GPR, a scalar XMM
    // slice, or an immediate. A memory read uses ApxWrites::address.
    unsigned bits=0,source=32,vector=32;
    std::optional<std::uint64_t> immediate;
};

// Only full-width, base-relative memory operands. A GPR index of 32
// means absent. RIP-relative references live in ApxInstruction instead.
struct ApxAddress {
    unsigned base=32,index=32,scale=1;
    std::int64_t displacement=0;
    bool lea64=false;
};

// Physical destinations, including both POP2 results and the implicit RSP
// update. A missing copy source does not imply a literal or a pure operation.
struct ApxWrites {
    std::uint32_t gprs=0,vectors=0;
    unsigned bits=0;
    int stack_adjust=0;
    unsigned memory_bytes=0;
    bool memory=false,conditional=false,zero_upper=false,zero_result=false;
    // Physical operands in increasing memory order, after a push or
    // before a pop. These are not the source of the implicit RSP write.
    unsigned stack_top=32,stack_next=32;
    ApxMove move;
    ApxAddress address;
    bool writes(unsigned id) const { return id<32 && (gprs&(1u<<id)); }
    ApxMove stored_part(unsigned &byte) const {
        if (stack_adjust>=0) return move;
        ApxMove part;
        part.source=byte<8 ? stack_top : stack_next;
        if (byte>=8) byte-=8;
        if (part.source<32) part.bits=bits;
        return part;
    }
};

// Query the low 128 bits of a physical vector register. A lane mask of
// zero asks for the scalar lanes read by the instruction. Otherwise
// describe just the requested output lanes and their physical sources.
struct ApxVector {
    unsigned id,lanes;
    unsigned affected=0,zero=0,memory_lanes=0;
    bool known=false;
    enum class Role { None, Vector, Integer, Base, Index };
    struct Input { Role role; unsigned id,width; }; // lane mask or GPR width
    std::array<Input,4> inputs{};
};

// Stable across calls, including a predecessor query at a later join.
std::string_view apx_gpr_name(unsigned id,unsigned bits);

// Only used after the ordinary decoder failed. A zero length is a stop,
// including for unsupported APX forms and truncated immediates.
ApxInstruction decode_apx(std::span<const std::uint8_t> bytes,std::uint64_t va=0,
                          std::string *text=nullptr,ApxWrites *writes=nullptr,ApxVector *vector=nullptr);
// An established JMPABS edge changes only the instruction pointer.
// Do not propagate a value, saved stack slot or flag across an
// indirect transfer without an independent preservation proof.
inline ApxInstruction decode_apx_data(std::span<const std::uint8_t> bytes,std::uint64_t va=0,
                                     std::string *text=nullptr,ApxWrites *writes=nullptr) {
    const auto op=decode_apx(bytes,va,text,writes);
    return op.transfer==ApxInstruction::Transfer::None || op.transfer==ApxInstruction::Transfer::AbsoluteJump ?
        op : ApxInstruction{};
}
} // namespace dfa::native
