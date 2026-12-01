#pragma once
#include "native_xref_step.hpp"
#include <utility>

namespace dfa::native::xref {
namespace detail {
// Values 1..15 are straight-line lengths. RIP-relative operands also encode
// their complete length and the displacement immediately following ModR/M.
// Zero leaves decoding to common_step, including absolute and variable SIBs.
enum : std::uint8_t {
    RegisterImmediate = 16, NearReturn, NearCall, NearJump, ShortJump, ShortCondition, NearCondition,
    RipMemory = 32, RipAddress = 48
};
constexpr std::uint8_t linear_size(Form form, unsigned mr) {
    unsigned immediate = 0;
    switch (form) {
    case Form::One: return 1;
    case Form::Immediate8: return 2;
    case Form::Immediate32: return 5;
    case Form::RegImmediate: return RegisterImmediate;
    case Form::Return: return NearReturn;
    case Form::Call32: return NearCall;
    case Form::Jump32: return NearJump;
    case Form::Jump8: return ShortJump;
    case Form::Condition8: return ShortCondition;
    case Form::Escape: return (mr & 0xf0) == 0x80 ? NearCondition : 0;
    case Form::Move8:
    case Form::Move32:
        if (mr & 0x38) return 0;
        [[fallthrough]];
    case Form::ModRM8:
    case Form::ModRM32:
        immediate = form == Form::Move8 || form == Form::ModRM8 ? 1 : 4;
        break;
    case Form::Unary8:
    case Form::Unary32:
        if ((mr & 0x38) == 8) return 0;
        if (!(mr & 0x38)) immediate = form == Form::Unary8 ? 1 : 4;
        break;
    case Form::Lea:
        if (mr >= 0xc0) return 0;
        [[fallthrough]];
    case Form::ModRM: break;
    default: return 0;
    }
    const auto mod = mr >> 6, rm = mr & 7;
    if (!mod && rm == 4) return 0;
    if (!mod && rm == 5)
        return static_cast<std::uint8_t>((form == Form::Lea ? RipAddress : RipMemory) + 6 + immediate);
    const unsigned sib = mod != 3 && rm == 4;
    const unsigned disp = mod == 1 ? 1 : mod == 2 ? 4 : 0;
    return static_cast<std::uint8_t>(2 + sib + disp + immediate);
}

using LengthRow = std::array<std::uint8_t, 256>;
inline constexpr auto form_lengths = [] {
    std::array<LengthRow, static_cast<unsigned>(Form::Nop) + 1> rows{};
    for (unsigned form = 0; form < rows.size(); ++form)
        for (unsigned mr = 0; mr < 256; ++mr)
            rows[form][mr] = linear_size(static_cast<Form>(form), mr);
    return rows;
}();
template<std::size_t... Op>
constexpr auto opcode_lengths(std::index_sequence<Op...>) {
    return std::array<LengthRow, 256>{form_lengths[static_cast<unsigned>(forms[Op])]...};
}
inline constexpr auto lengths = opcode_lengths(std::make_index_sequence<256>{});
} // namespace detail

struct TraceOpcode {
    const std::uint8_t *op;
    unsigned rex, form;
    explicit TraceOpcode(const std::uint8_t *bytes) {
        rex = (bytes[0] & 0xf0) == 0x40;
        op = bytes + rex;
        form = detail::lengths[op[0]][op[1]];
    }
    unsigned linear_length() const {
        if (form && form < 16) return form + rex;
        if (form == detail::RegisterImmediate) return 5 + rex + (rex && (op[-1] & 8) ? 4 : 0);
        return 0;
    }
    Step transfer() const {
        if (form >= detail::RipMemory)
            return Step::make((form & 15) + rex, form >= detail::RipAddress ? Address : Memory,
                              detail::signed32(op + 2));
        switch (form) {
        case detail::NearReturn: return Step::make(1 + rex, Return);
        case detail::NearCall: return Step::make(5 + rex, Call, detail::signed32(op + 1));
        case detail::NearJump: return Step::make(5 + rex, Jump, detail::signed32(op + 1));
        case detail::ShortJump: return Step::make(2 + rex, Jump, static_cast<std::int8_t>(op[1]));
        case detail::ShortCondition: return Step::make(2 + rex, Conditional, static_cast<std::int8_t>(op[1]));
        case detail::NearCondition: return Step::make(6 + rex, Conditional, detail::signed32(op + 2));
        default: return {};
        }
    }
};
} // namespace dfa::native::xref
