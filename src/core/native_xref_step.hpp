#pragma once

#include <array>
#include <cstdint>
#include <cstring>
#include <span>

namespace dfa::native::xref {
// The first eight values are part of the on-disk index format.
enum Kind : std::uint8_t { Call, Jump, Conditional, Address, Memory, IndirectCall, IndirectJump, ImportUse, Linear, Return, Trap };
struct Step {
    std::uint8_t length = 0;
    Kind kind = Linear;
    std::int32_t displacement = 0;
    static constexpr Step make(unsigned length, Kind kind = Linear, std::int32_t displacement = 0) {
        return {static_cast<std::uint8_t>(length), kind, displacement};
    }
};
static_assert(sizeof(Step) == 8);

struct Transfer {
    unsigned length = 0;
    int reg = -1; // -1 is [RIP + disp32].
    bool call = false;
};

inline Transfer near_transfer(std::span<const std::uint8_t> bytes) {
    if (bytes.empty()) return {};
    const unsigned rex = (bytes[0] & 0xf0) == 0x40;
    if (bytes.size() < rex + 2 || bytes[rex] != 0xff) return {};
    const auto mr = bytes[rex + 1];
    const bool call = (mr & 0x38) == 0x10;
    if (!call && (mr & 0x38) != 0x20) return {};
    if (mr >= 0xc0) return {rex + 2, (mr & 7) | (rex ? (bytes[0] & 1) << 3 : 0), call};
    if ((mr & 0xc7) == 5 && bytes.size() >= rex + 6) return {rex + 6, -1, call};
    return {};
}

// Effects on general-purpose registers for short, straight-line argument setup.
// A 32-bit destination kills the entire 64-bit value even for MOV reg,reg.
struct RegisterStep {
    unsigned length = 0;
    int destination = -1, copy_from = -1;
};
constexpr unsigned register_window = 7, max_register_step = 6;

inline RegisterStep register_step(std::span<const std::uint8_t> bytes) {
    if (bytes.empty()) return {};
    if (bytes[0] == 0x90) return {1};
    const bool prefix = (bytes[0] & 0xf0) == 0x40;
    if (bytes.size() <= unsigned(prefix)) return {};
    const auto rex = prefix ? bytes[0] : 0;
    const auto opcode = bytes[unsigned(prefix)];
    if ((opcode & 0xf8) == 0xb8 && !(rex & 8)) {
        const unsigned len = 5 + unsigned(prefix);
        if (bytes.size() >= len) return {len, (opcode & 7) | ((rex & 1) << 3)};
        return {};
    }
    const unsigned len = 2 + unsigned(prefix);
    if (bytes.size() < len) return {};
    const auto modrm = bytes[len - 1];
    if (modrm < 0xc0) return {};
    if (opcode == 0x39 || opcode == 0x3b || opcode == 0x85) return {len}; // CMP, TEST
    const bool move = opcode == 0x89 || opcode == 0x8b;
    if (!move && !(opcode < 0x38 && ((opcode & 7) == 1 || (opcode & 7) == 3))) return {};
    const int r = ((modrm >> 3) & 7) | ((rex & 4) << 1);
    const int m = (modrm & 7) | ((rex & 1) << 3);
    const bool to_r = (opcode & 2) != 0;
    return {len, to_r ? r : m, move && (rex & 8) ? (to_r ? m : r) : -1};
}

namespace detail {
enum class Form : std::uint8_t {
    Other, One, Return, RegImmediate, ModRM, ModRM8, ModRM32, Move8, Move32, Lea,
    Call32, Jump32, Jump8, Condition8, Escape, Immediate8, Immediate32, Unary8, Unary32, Nop
};

constexpr auto forms = [] {
    std::array<Form, 256> table{};
    for (unsigned op = 0; op < 0x40; op += 8)
        for (unsigned direction = 0; direction < 4; ++direction)
            table[op + direction] = Form::ModRM; // ADD, OR, ADC, SBB, AND, SUB, XOR, CMP
    for (unsigned op = 0x50; op <= 0x5f; ++op)
        table[op] = Form::One; // register push/pop
    for (unsigned op = 0x70; op <= 0x7f; ++op)
        table[op] = Form::Condition8;
    for (unsigned op = 0x84; op <= 0x8b; ++op)
        table[op] = Form::ModRM; // TEST, XCHG, MOV
    for (unsigned op = 0xb8; op <= 0xbf; ++op)
        table[op] = Form::RegImmediate;
    for (unsigned op = 0; op < 0x40; op += 8) {
        table[op + 4] = Form::Immediate8;
        table[op + 5] = Form::Immediate32;
    }
    table[0xa8] = Form::Immediate8;
    table[0xa9] = Form::Immediate32;
    table[0xc0] = table[0xc1] = Form::ModRM8;
    table[0xd0] = table[0xd1] = table[0xd2] = table[0xd3] = Form::ModRM;
    table[0x63] = Form::ModRM;
    table[0xf6] = Form::Unary8;
    table[0xf7] = Form::Unary32;
    table[0x80] = table[0x83] = Form::ModRM8;
    table[0x81] = Form::ModRM32;
    table[0xc6] = Form::Move8;
    table[0xc7] = Form::Move32;
    table[0x8d] = Form::Lea;
    table[0x90] = Form::One;
    table[0xc3] = Form::Return;
    table[0xe8] = Form::Call32;
    table[0xe9] = Form::Jump32;
    table[0xeb] = Form::Jump8;
    table[0x0f] = Form::Escape;
    return table;
}();

constexpr auto escaped_forms = [] {
    std::array<Form, 256> table{};
    for (unsigned op = 0x40; op <= 0x4f; ++op) table[op] = Form::ModRM; // CMOVcc
    for (unsigned op = 0x90; op <= 0x9f; ++op) table[op] = Form::ModRM; // SETcc
    table[0x1f] = Form::Nop;
    table[0xaf] = table[0xb6] = table[0xb7] = table[0xbe] = table[0xbf] = Form::ModRM;
    return table;
}();

inline std::int32_t signed32(const std::uint8_t *p) {
    std::int32_t value;
    std::memcpy(&value, p, sizeof(value));
    return value;
}

inline Step modrm_step(const std::uint8_t *p, unsigned head, unsigned immediate, unsigned rex, Form form) {
    const unsigned mod = p[head] >> 6, rm = p[head] & 7;
    const auto base = head + 1 + immediate;
    if (mod == 3)
        return form == Form::Lea ? Step{} : Step::make(base);
    if (mod == 0 && rm == 5) {
        if (form == Form::Nop) return Step::make(base + 4);
        return Step::make(base + 4, form == Form::Lea ? Address : Memory, signed32(p + head + 1));
    }
    const unsigned sib = rm == 4 ? 1u : 0u;
    const bool no_base = sib && (p[head + 1] & 7) == 5;
    // A displacement-only SIB can address the image directly.
    if (mod==0 && no_base && (p[head+1]&0x38)==0x20 && !(rex&2) && form!=Form::Nop) return {};
    const unsigned disp = mod == 1 ? 1u : (mod == 2 || no_base ? 4u : 0u);
    return Step::make(base + sib + disp);
}
} // namespace detail

// Only the length and single IP-relative effect are needed to index these
// encodings. Legacy prefixes, uncommon forms and short buffers go to Zydis.
inline Step common_step(std::span<const std::uint8_t, 15> bytes) {
    using detail::Form;
    const auto *p = bytes.data();
    const unsigned rex = (p[0] & 0xf0) == 0x40 ? 1u : 0u;
    auto form = detail::forms[p[rex]];
    unsigned head = rex + 1;
    unsigned immediate = 0;
    switch (form) {
    case Form::One: return Step::make(head);
    case Form::Return: return Step::make(head, Return);
    case Form::Immediate8: return Step::make(head + 1);
    case Form::Immediate32: return Step::make(head + 4);
    case Form::RegImmediate: return Step::make(head + ((rex && (p[0] & 8)) ? 8u : 4u));
    case Form::Call32:
    case Form::Jump32: return Step::make(head + 4, form == Form::Call32 ? Call : Jump, detail::signed32(p + head));
    case Form::Jump8:
    case Form::Condition8:
        return Step::make(head + 1, form == Form::Jump8 ? Jump : Conditional, static_cast<std::int8_t>(p[head]));
    case Form::Escape:
        if ((p[head] & 0xf0) == 0x80)
            return Step::make(head + 5, Conditional, detail::signed32(p + head + 1));
        form = detail::escaped_forms[p[head++]];
        if (form == Form::Other || (form == Form::Nop && (p[head] & 0x38))) return {};
        break;
    case Form::Unary8:
    case Form::Unary32:
        if ((p[head] & 0x38) == 8) return {};
        if (!(p[head] & 0x38)) immediate = form == Form::Unary8 ? 1u : 4u;
        break;
    case Form::Move8:
    case Form::Move32:
        if (p[head] & 0x38) // Other opcode extensions include XBEGIN and XABORT.
            return {};
        [[fallthrough]];
    case Form::ModRM8:
    case Form::ModRM32:
        immediate = (form == Form::Move8 || form == Form::ModRM8) ? 1u : 4u;
        break;
    case Form::ModRM:
    case Form::Lea: break;
    default: return {};
    }
    return detail::modrm_step(p, head, immediate, rex ? p[0] : 0, form);
}

// These encodings occur frequently in compiler output. Their references stay
// literal in v15 indexes, whose source replay reader uses common_step alone.
inline Step extra_step(std::span<const std::uint8_t, 15> bytes) {
    const auto *p=bytes.data();
    unsigned head=0, prefix=0, rex=0, immediate=0;
    if (p[head]==0x66 || p[head]==0xf2 || p[head]==0xf3) prefix=p[head++];
    if ((p[head]&0xf0)==0x40) rex=p[head++];
    const auto op=p[head++];
    if (op==0x0f) {
        const auto second=p[head++];
        switch (second) {
        case 0x0b: return prefix ? Step{} : Step::make(head,Trap); // UD2
        case 0x10: case 0x11: // MOVUPS/UPD/SS/SD
        case 0x58: case 0x59: case 0x5c: case 0x5d: case 0x5e: case 0x5f: // scalar/packed arithmetic
            break;
        case 0x28: case 0x29: case 0x2e: case 0x2f: // aligned moves and comparisons
        case 0x54: case 0x55: case 0x56: case 0x57: // packed logical operations
            if (prefix && prefix!=0x66) return {};
            break;
        case 0x6f: case 0x7f: // MOVDQA/DQU
            if (prefix!=0x66 && prefix!=0xf3) return {};
            break;
        case 0xef: case 0xfe: // PXOR, PADDD
            if (prefix!=0x66) return {};
            break;
        default: return {};
        }
    } else {
        if (prefix && prefix!=0x66) return {};
        const unsigned wide=prefix && !(rex&8) ? 2u : 4u;
        if ((op&0xf8)==0xb0) return Step::make(head+1); // MOV r8, imm8
        switch (op) {
        case 0xcc: return prefix ? Step{} : Step::make(head,Trap);
        case 0x69: immediate=wide; break; // IMUL
        case 0x6b: immediate=1; break;
        case 0xfe: case 0xff:
            if ((p[head]&0x38)>8) return {}; // INC/DEC
            break;
        case 0x89: case 0x8b: case 0x85: case 0x39: case 0x3b:
            if (!prefix) return {};
            break;
        case 0x83: case 0xc7:
            if (!prefix || (op==0xc7 && (p[head]&0x38))) return {};
            immediate=op==0x83 ? 1u : wide;
            break;
        default: return {};
        }
    }
    return detail::modrm_step(p,head,immediate,rex,detail::Form::ModRM);
}
} // namespace dfa::native::xref
