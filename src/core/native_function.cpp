#include "native_function.hpp"
#include "native_decode.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <iterator>

namespace dfa::native {
std::string hex_rva(std::uint64_t value) {
    char buf[16];
    auto end = std::to_chars(buf, buf + sizeof(buf), value, 16);
    return {buf, end.ptr};
}

namespace {
bool terminal(const FunctionOp &op) {
    const auto cat = op.ins.meta.category;
    return cat == ZYDIS_CATEGORY_RET || cat == ZYDIS_CATEGORY_UNCOND_BR || cat == ZYDIS_CATEGORY_SYSRET ||
           op.ins.mnemonic == ZYDIS_MNEMONIC_INT3 || undefined_opcode(op.ins.mnemonic) || op.ins.mnemonic == ZYDIS_MNEMONIC_HLT;
}

void discover(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end, bool operands,
              FunctionCode &code) {
    code.bound = end;
    code.inferred = !end.has_value();
    const auto region = image.at(start, true);
    const auto bound = std::min<std::uint64_t>(std::uint64_t(start) + region.size(),
                                               end ? std::uint64_t(*end) : std::uint64_t(start) + 65536);
    // An overlapping executable section can change which bytes Image::at
    // selects. Ordinary functions stay in one contiguous file-backed span.
    const bool contiguous = std::none_of(image.pe.sections.begin(), image.pe.sections.end(), [&](const auto &section) {
        return (section.characteristics & 0x20000000u) && section.rva > start && section.rva < bound;
    });
    const auto &decoder = intel_decoder();
    std::vector<std::uint32_t> pending{start};
    auto issue = [&](const char *reason) {
        if (code.partial.empty())
            code.partial = reason;
    };
    while (!pending.empty()) {
        auto ip = pending.back();
        pending.pop_back();
        auto next = code.ops.lower_bound(ip);
        while (ip >= start && ip < bound) {
            if (next != code.ops.end() && next->first == ip)
                break;
            if (next != code.ops.begin()) {
                const auto &prev = *std::prev(next);
                if (std::uint64_t(prev.first) + prev.second.ins.length > ip) {
                    issue("overlapping instruction streams");
                    break;
                }
            }
            if (code.ops.size() >= 4096) {
                if (!code.partial.empty())
                    code.partial += ", ";
                code.partial += "4096-instruction budget";
                code.resume_rva = ip;
                return;
            }
            const auto inserted = code.ops.try_emplace(next, ip);
            auto &op = inserted->second;
            const auto bytes = contiguous ? region.subspan(ip - start) : image.at(ip, true);
            if (!decoder.read(bytes.first(std::min<std::size_t>(bytes.size(), bound - ip)), op.ins,
                              operands ? op.ops : nullptr)) {
                code.ops.erase(inserted);
                issue("invalid or truncated instruction");
                break;
            }
            const auto after = std::uint64_t(ip) + op.ins.length;
            if (next != code.ops.end() && next->first < after) {
                code.ops.erase(inserted);
                issue("overlapping instruction streams");
                break;
            }
            const auto cat = op.ins.meta.category;
            const bool branch = cat == ZYDIS_CATEGORY_UNCOND_BR || cat == ZYDIS_CATEGORY_COND_BR;
            if ((branch || cat == ZYDIS_CATEGORY_CALL) && op.ins.raw.imm[0].is_relative) {
                const auto target = std::int64_t(after) + op.ins.raw.imm[0].value.s;
                if (target >= 0 && target < image.pe.image_size) {
                    op.direct = static_cast<std::uint32_t>(target);
                    if (cat == ZYDIS_CATEGORY_CALL && target >= start && std::uint64_t(target) < bound)
                        code.labels.insert(*op.direct);
                    if (branch && target >= start && std::uint64_t(target) < bound &&
                        !(code.inferred && !code.fragment && ip == start && cat == ZYDIS_CATEGORY_UNCOND_BR)) {
                        code.labels.insert(*op.direct);
                        pending.push_back(*op.direct);
                    }
                }
            } else if (cat == ZYDIS_CATEGORY_UNCOND_BR) {
                issue("unresolved indirect jump");
            }
            if (cat == ZYDIS_CATEGORY_INTERRUPT)
                issue("interrupt transfer");
            if (terminal(op))
                break;
            if (after >= bound) {
                issue("extent ends at fall-through");
                break;
            }
            ip = static_cast<std::uint32_t>(after);
        }
    }
}

std::string integer(std::uint64_t n) { return n < 1000 ? std::to_string(n) : "0x" + hex_rva(n); }
std::string reg(ZydisRegister r) {
    const auto *name = ZydisRegisterGetString(r);
    return name ? name : "?";
}
std::string assembly_text(const ZydisFormatter &fmt, const Image &image, std::uint32_t ip, const FunctionOp &op) {
    std::array<char, 320> buf{};
    if (ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&fmt, &op.ins, op.ops, op.ins.operand_count_visible, buf.data(),
                                                     buf.size(), image.pe.image_base + ip, nullptr)))
    {
        std::string line(buf.data());
        if (op.ins.operand_count_visible) {
            const auto name=import_target(image,ip,op.ins,op.ops[0]);
            if (!name.empty()) line.append(" ; ").append(name);
        }
        return line;
    }
    return "(unformatted instruction)";
}

std::string location(const Image &image, std::uint32_t ip, const FunctionOp &op, const ZydisDecodedOperand &v,
                     bool include_segment) {
    const auto &mem = v.mem;
    std::string expr;
    if (mem.base == ZYDIS_REGISTER_RIP || mem.base == ZYDIS_REGISTER_EIP) {
        ZyanU64 va;
        if (!ZYAN_SUCCESS(ZydisCalcAbsoluteAddress(&op.ins, &v, image.pe.image_base + ip, &va)))
            return {};
        const auto rva = image.from_va(va);
        expr = rva ? "image+0x" + hex_rva(*rva) : "0x" + hex_rva(va);
    } else {
        if (mem.base != ZYDIS_REGISTER_NONE)
            expr = reg(mem.base);
        if (mem.index != ZYDIS_REGISTER_NONE) {
            if (!expr.empty())
                expr += "+";
            expr += reg(mem.index);
            if (mem.scale > 1)
                expr += "*" + std::to_string(mem.scale);
        }
        const auto d = mem.disp.value;
        if (!d && expr.empty())
            expr = "0";
        else if (d) {
            if (d < 0)
                expr += "-";
            else if (!expr.empty())
                expr += "+";
            expr += integer(d < 0 ? 0 - static_cast<std::uint64_t>(d) : static_cast<std::uint64_t>(d));
        }
        if (op.ins.address_width == 32)
            expr = "u32(" + expr + ")";
    }
    if (include_segment && (mem.segment == ZYDIS_REGISTER_FS || mem.segment == ZYDIS_REGISTER_GS))
        expr = reg(mem.segment) + ".base+(" + expr + ")";
    return expr;
}

std::string value(const Image &image, std::uint32_t ip, const FunctionOp &op, const ZydisDecodedOperand &v) {
    if (v.type == ZYDIS_OPERAND_TYPE_REGISTER)
        return reg(v.reg.value);
    if (v.type == ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        if (v.imm.is_signed && v.imm.value.s < 0)
            return "-" + integer(0 - v.imm.value.u);
        return integer(v.imm.value.u);
    }
    if (v.type == ZYDIS_OPERAND_TYPE_MEMORY) {
        const auto addr = location(image, ip, op, v, true);
        if (!addr.empty())
            return "mem" + std::to_string(v.size) + "[" + addr + "]";
    }
    return {};
}

const char *flags_test(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_JZ:
        return "ZF";
    case ZYDIS_MNEMONIC_JNZ:
        return "!ZF";
    case ZYDIS_MNEMONIC_JS:
        return "SF";
    case ZYDIS_MNEMONIC_JNS:
        return "!SF";
    case ZYDIS_MNEMONIC_JB:
        return "CF";
    case ZYDIS_MNEMONIC_JNB:
        return "!CF";
    case ZYDIS_MNEMONIC_JBE:
        return "CF || ZF";
    case ZYDIS_MNEMONIC_JNBE:
        return "!(CF || ZF)";
    case ZYDIS_MNEMONIC_JL:
        return "SF != OF";
    case ZYDIS_MNEMONIC_JNL:
        return "SF == OF";
    case ZYDIS_MNEMONIC_JLE:
        return "ZF || SF != OF";
    case ZYDIS_MNEMONIC_JNLE:
        return "!ZF && SF == OF";
    case ZYDIS_MNEMONIC_JO:
        return "OF";
    case ZYDIS_MNEMONIC_JNO:
        return "!OF";
    case ZYDIS_MNEMONIC_JP:
        return "PF";
    case ZYDIS_MNEMONIC_JNP:
        return "!PF";
    default:
        return nullptr;
    }
}

constexpr ZyanU32 arithmetic_flags = ZYDIS_CPUFLAG_CF | ZYDIS_CPUFLAG_PF | ZYDIS_CPUFLAG_AF |
                                     ZYDIS_CPUFLAG_ZF | ZYDIS_CPUFLAG_SF | ZYDIS_CPUFLAG_OF;

ZyanU32 written_flags(const ZydisAccessedFlags &f) {
    return f.modified | f.set_0 | f.set_1 | f.undefined;
}

struct FlagAccess {
    ZyanU32 read = 0, overwritten = 0;
};

FlagAccess flag_access(const ZydisDecodedInstruction &ins) {
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_CALL:
    case ZYDIS_CATEGORY_INTERRUPT:
    case ZYDIS_CATEGORY_SYSCALL:
    case ZYDIS_CATEGORY_SYSRET:
    case ZYDIS_CATEGORY_SYSTEM:
    case ZYDIS_CATEGORY_UINTR:
    case ZYDIS_CATEGORY_VTX:
    case ZYDIS_CATEGORY_SGX:
        return {arithmetic_flags, 0};
    default:
        break;
    }
    if (!ins.cpu_flags)
        return {};
    const auto &f = *ins.cpu_flags;
    FlagAccess result{f.tested & arithmetic_flags, 0};
    // Only unconditional, architecturally defined writes prove that an older
    // value is dead. A shift by CL, for example, can preserve every flag.
    switch (ins.mnemonic) {
    case ZYDIS_MNEMONIC_ADC: case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SBB: case ZYDIS_MNEMONIC_SUB:
    case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
    case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_MUL: case ZYDIS_MNEMONIC_CLC: case ZYDIS_MNEMONIC_STC:
    case ZYDIS_MNEMONIC_CMC: case ZYDIS_MNEMONIC_SAHF:
        result.overwritten = (f.modified | f.set_0 | f.set_1) & arithmetic_flags;
        break;
    default:
        break;
    }
    return result;
}

// Propagate the six live bits backwards over decoded control flow. The sorted
// array gives each instruction at most one fall-through predecessor. Direct
// jumps into it share one linked list. An unknown exit can observe every bit.
void analyze_flags(FunctionCode &code) {
    struct Node {
        std::uint32_t ip;
        FunctionOp &op;
        FlagAccess access;
        ZyanU32 live_in = 0;
        int first_jump = -1, next_jump = -1;
        bool falls_through = false, queued = false;
    };
    std::vector<Node> nodes;
    nodes.reserve(code.ops.size());
    for (auto &[ip, op] : code.ops)
        nodes.push_back({ip, op, flag_access(op.ins)});

    std::vector<int> pending;
    pending.reserve(nodes.size());
    for (int i = 0; i < static_cast<int>(nodes.size()); ++i) {
        auto &n = nodes[i];
        const auto &ins = n.op.ins;
        const auto cat = ins.meta.category;
        ZyanU32 exit = 0;
        if (cat == ZYDIS_CATEGORY_COND_BR || cat == ZYDIS_CATEGORY_UNCOND_BR) {
            const auto direct = n.op.direct;
            auto target = direct ? std::lower_bound(nodes.begin(), nodes.end(), *direct,
                [](const Node &node, std::uint32_t ip) { return node.ip < ip; }) : nodes.end();
            if (target != nodes.end() && target->ip == *direct) {
                n.next_jump = target->first_jump;
                target->first_jump = i;
            } else {
                exit = arithmetic_flags;
            }
        }
        if (!terminal(n.op)) {
            n.falls_through = i + 1 < static_cast<int>(nodes.size()) && nodes[i + 1].ip == n.ip + ins.length;
            if (!n.falls_through)
                exit = arithmetic_flags;
        } else if (cat != ZYDIS_CATEGORY_UNCOND_BR &&
                   (ins.mnemonic != ZYDIS_MNEMONIC_RET || ins.meta.branch_type == ZYDIS_BRANCH_TYPE_FAR)) {
            exit = arithmetic_flags;
        }
        n.op.live_flags_after = exit;
        n.live_in = n.access.read | (exit & ~n.access.overwritten);
        if (n.live_in) {
            n.queued = true;
            pending.push_back(i);
        }
    }
    auto propagate = [&](int i, ZyanU32 bits) {
        auto &n = nodes[i];
        const auto added = bits & ~n.op.live_flags_after;
        n.op.live_flags_after |= added;
        const auto needed = added & ~n.access.overwritten & ~n.live_in;
        if (needed) {
            n.live_in |= needed;
            if (!n.queued) {
                n.queued = true;
                pending.push_back(i);
            }
        }
    };
    while (!pending.empty()) {
        const int i = pending.back();
        pending.pop_back();
        const auto &n = nodes[i];
        nodes[i].queued = false;
        if (i && nodes[i - 1].falls_through)
            propagate(i - 1, n.live_in);
        for (int pred = n.first_jump; pred >= 0; pred = nodes[pred].next_jump)
            propagate(pred, n.live_in);
    }
}
std::string transfer(const FunctionCode &code, std::uint32_t target) {
    return code.ops.contains(target) ? "goto L" + hex_rva(target) + ";" : "jump_to(image+0x" + hex_rva(target) + ");";
}

constexpr auto special_prefix = ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                                ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN;

bool integer_operand(const ZydisDecodedOperand &operand) {
    if (operand.type == ZYDIS_OPERAND_TYPE_MEMORY || operand.type == ZYDIS_OPERAND_TYPE_IMMEDIATE)
        return true;
    if (operand.type != ZYDIS_OPERAND_TYPE_REGISTER)
        return false;
    const auto cls = ZydisRegisterGetClass(operand.reg.value);
    return cls == ZYDIS_REGCLASS_GPR8 || cls == ZYDIS_REGCLASS_GPR16 ||
           cls == ZYDIS_REGCLASS_GPR32 || cls == ZYDIS_REGCLASS_GPR64;
}

const char *compound_operator(ZydisMnemonic mnemonic) {
    switch (mnemonic) {
    case ZYDIS_MNEMONIC_ADD:  return "+";
    case ZYDIS_MNEMONIC_SUB:  return "-";
    case ZYDIS_MNEMONIC_XOR:  return "^";
    case ZYDIS_MNEMONIC_OR:   return "|";
    case ZYDIS_MNEMONIC_AND:  return "&";
    case ZYDIS_MNEMONIC_IMUL: return "*";
    default: return nullptr;
    }
}

// Classify without formatting operands. This also establishes the function-wide
// inline-assembly scope when the caller requests just one page.
bool can_lift(const FunctionOp &op) {
    const auto &ins = op.ins;
    const auto m = ins.mnemonic;
    if ((ins.attributes & special_prefix) || ins.meta.branch_type == ZYDIS_BRANCH_TYPE_FAR)
        return false;
    if (m == ZYDIS_MNEMONIC_RET)
        return !ins.operand_count_visible;
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR)
        return op.direct && flags_test(m);
    if (m == ZYDIS_MNEMONIC_JMP || m == ZYDIS_MNEMONIC_CALL)
        return op.direct || (ins.operand_count_visible == 1 && op.ops[0].type != ZYDIS_OPERAND_TYPE_IMMEDIATE &&
                             integer_operand(op.ops[0]));
    if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP)
        return ins.operand_width == 64 && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER && integer_operand(op.ops[0]);
    if (ins.operand_count_visible != 2 || !integer_operand(op.ops[0]) || !integer_operand(op.ops[1]))
        return false;
    switch (m) {
    case ZYDIS_MNEMONIC_MOV:
    case ZYDIS_MNEMONIC_LEA:
    case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX:
    case ZYDIS_MNEMONIC_CMP:
    case ZYDIS_MNEMONIC_TEST:
        return true;
    default:
        return compound_operator(m) && (!ins.cpu_flags || !(op.live_flags_after & written_flags(*ins.cpu_flags)));
    }
}

std::string statement(const Image &image, const FunctionCode &code, std::uint32_t ip, const FunctionOp &op) {
    const auto &ins = op.ins;
    const auto m = ins.mnemonic;
    if (m == ZYDIS_MNEMONIC_RET)
        return "ret();";
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR)
        return std::string("if (") + flags_test(m) + ") " + transfer(code, *op.direct);
    if (m == ZYDIS_MNEMONIC_JMP && op.direct)
        return transfer(code, *op.direct);
    if (m == ZYDIS_MNEMONIC_CALL && op.direct)
        return "call(sub_" + hex_rva(*op.direct) + ");";
    auto a = value(image, ip, op, op.ops[0]);
    if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP)
        return std::string(m == ZYDIS_MNEMONIC_PUSH ? "push(" : "pop(") + a + ");";
    if (m == ZYDIS_MNEMONIC_CALL || m == ZYDIS_MNEMONIC_JMP) {
        if (const auto name = import_target(image, ip, ins, op.ops[0]); !name.empty())
            a = "iat[" + name + "]";
        return std::string(m == ZYDIS_MNEMONIC_CALL ? "call(" : "jump_to(") + a + ");";
    }
    if (m == ZYDIS_MNEMONIC_LEA)
        return a + " = " + location(image, ip, op, op.ops[1], false) + ";";
    auto b = value(image, ip, op, op.ops[1]);
    const bool same_reg = op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                          op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value == op.ops[1].reg.value;
    if (m == ZYDIS_MNEMONIC_MOV) {
        if (same_reg && op.ops[0].size == 32)
            return reg(ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, op.ops[0].reg.value)) +
                   " = u32(" + b + ");";
        return a + " = " + b + ";";
    }
    if (m == ZYDIS_MNEMONIC_MOVSX || m == ZYDIS_MNEMONIC_MOVSXD || m == ZYDIS_MNEMONIC_MOVZX)
        return a + " = " + (m == ZYDIS_MNEMONIC_MOVZX ? "u" : "i") + std::to_string(op.ops[1].size) + "(" + b + ");";
    if (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST)
        return std::string("flags = ") + (m == ZYDIS_MNEMONIC_CMP ? "cmp" : "test") + std::to_string(op.ops[0].size) +
               "(" + a + ", " + b + ");";
    if (same_reg && (m == ZYDIS_MNEMONIC_XOR || m == ZYDIS_MNEMONIC_SUB))
        return a + " = 0;";
    return a + " " + compound_operator(m) + "= " + b + ";";
}

// A contiguous single-entry loop with one conditional back edge can be
// written as do/while. Other control flow keeps its explicit jump targets.
struct Shapes {
    std::set<std::uint32_t> heads, latches, hidden_labels;
    std::map<std::uint32_t, std::string> predicates;
    std::map<std::uint32_t, NativeLine> guards;
    std::set<std::uint32_t> folded;
};

ZydisMnemonic opposite(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_JZ:   return ZYDIS_MNEMONIC_JNZ;
    case ZYDIS_MNEMONIC_JNZ:  return ZYDIS_MNEMONIC_JZ;
    case ZYDIS_MNEMONIC_JS:   return ZYDIS_MNEMONIC_JNS;
    case ZYDIS_MNEMONIC_JNS:  return ZYDIS_MNEMONIC_JS;
    case ZYDIS_MNEMONIC_JB:   return ZYDIS_MNEMONIC_JNB;
    case ZYDIS_MNEMONIC_JNB:  return ZYDIS_MNEMONIC_JB;
    case ZYDIS_MNEMONIC_JBE:  return ZYDIS_MNEMONIC_JNBE;
    case ZYDIS_MNEMONIC_JNBE: return ZYDIS_MNEMONIC_JBE;
    case ZYDIS_MNEMONIC_JL:   return ZYDIS_MNEMONIC_JNL;
    case ZYDIS_MNEMONIC_JNL:  return ZYDIS_MNEMONIC_JL;
    case ZYDIS_MNEMONIC_JLE:  return ZYDIS_MNEMONIC_JNLE;
    case ZYDIS_MNEMONIC_JNLE: return ZYDIS_MNEMONIC_JLE;
    default: return ZYDIS_MNEMONIC_INVALID;
    }
}

Shapes shapes(const Image &image, const FunctionCode &code) {
    Shapes out;
    std::map<std::uint32_t, unsigned> incoming;
    for (const auto &[ip, op] : code.ops)
        if (op.direct && (op.ins.meta.category == ZYDIS_CATEGORY_COND_BR || op.ins.meta.category == ZYDIS_CATEGORY_UNCOND_BR ||
                          (op.ins.meta.category == ZYDIS_CATEGORY_CALL && code.ops.contains(*op.direct))))
            ++incoming[*op.direct];
    for (auto it = code.ops.begin(); it != code.ops.end(); ++it) {
        const auto &[ip, op] = *it;
        const auto following = std::next(it);
        // The next displayed instruction already is this jump's destination.
        // Keep landing labels that another known transfer can use.
        if (op.ins.mnemonic == ZYDIS_MNEMONIC_JMP && op.direct && following != code.ops.end() &&
            following->first == *op.direct && !(op.ins.attributes & special_prefix) &&
            op.ins.meta.branch_type != ZYDIS_BRANCH_TYPE_FAR) {
            out.folded.insert(ip);
            if (incoming[*op.direct] == 1)
                out.hidden_labels.insert(*op.direct);
            continue;
        }
        if (op.ins.meta.category != ZYDIS_CATEGORY_COND_BR || !op.direct || !flags_test(op.ins.mnemonic) ||
            (op.ins.attributes & special_prefix))
            continue;
        if (it != code.ops.begin() && !code.labels.contains(ip)) {
            const auto &[prev, cmp] = *std::prev(it);
            const auto m = cmp.ins.mnemonic;
            if (prev + cmp.ins.length == ip && (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST) &&
                cmp.ins.cpu_flags && !(cmp.ins.attributes & special_prefix) && integer_operand(cmp.ops[0]) &&
                integer_operand(cmp.ops[1])) {
                const auto &f = *cmp.ins.cpu_flags;
                if (!(op.live_flags_after & written_flags(f))) {
                    auto lhs = value(image, prev, cmp, cmp.ops[0]);
                    auto rhs = value(image, prev, cmp, cmp.ops[1]);
                    if (cmp.ops[1].type == ZYDIS_OPERAND_TYPE_IMMEDIATE && cmp.ops[1].imm.is_signed &&
                        cmp.ops[1].imm.value.s < 0)
                        rhs = "u" + std::to_string(cmp.ops[0].size) + "(" + rhs + ")";
                    // A forward branch over exactly one single-entry statement.
                    // Keep the original transfer if either successor still reads the flags.
                    const auto body = std::next(it);
                    if (code.partial.empty() && body != code.ops.end() && body->first == ip + op.ins.length &&
                        body->first + body->second.ins.length == *op.direct && code.ops.contains(*op.direct) &&
                        !incoming.contains(body->first) && !terminal(body->second) &&
                        body->second.ins.meta.category != ZYDIS_CATEGORY_COND_BR &&
                        can_lift(body->second)) {
                        if (auto pred = comparison_condition(m, opposite(op.ins.mnemonic), cmp.ops[0].size, lhs, rhs)) {
                            out.guards.emplace(ip, NativeLine{prev, "if (" + *pred + ") " +
                                statement(image, code, body->first, body->second)});
                            out.folded.insert(prev);
                            out.folded.insert(body->first);
                            if (incoming[*op.direct] == 1)
                                out.hidden_labels.insert(*op.direct);
                            continue;
                        }
                    }
                    if (auto pred = comparison_condition(m, op.ins.mnemonic, cmp.ops[0].size, lhs, rhs)) {
                        out.folded.insert(prev);
                        out.predicates.emplace(ip, std::move(*pred));
                    }
                }
            }
        }
        const auto target = *op.direct;
        if (target >= ip || ip - target > 2048)
            continue;
        auto body = code.ops.find(target);
        if (body == code.ops.end())
            continue;
        auto expected = target;
        for (; body != it && body->first == expected; ++body) {
            if ((body->first != target && code.labels.contains(body->first)) || terminal(body->second) ||
                body->second.ins.meta.category == ZYDIS_CATEGORY_COND_BR)
                break;
            expected += body->second.ins.length;
        }
        if (body == it && expected == ip && !code.labels.contains(ip)) {
            out.heads.insert(target);
            out.latches.insert(ip);
            if (incoming[target] == 1)
                out.hidden_labels.insert(target);
        }
    }
    return out;
}

std::size_t estimate(std::string_view text) {
    // Decimal groups (including the digits inside hex literals), register
    // names and punctuation runs have different token boundaries in code.
    auto kind = [](char ch) {
        if (ch >= '0' && ch <= '9')
            return 0;
        if ((ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_')
            return 1;
        if (ch == ' ' || ch == '\t')
            return 2;
        return 3;
    };
    std::size_t cost = 0;
    for (std::size_t i = 0; i < text.size();) {
        const auto k = kind(text[i]);
        const auto first = i++;
        while (i < text.size() && kind(text[i]) == k)
            ++i;
        const auto n = i - first;
        if (k == 0)
            cost += (n + 2) / 3;
        else if (k == 1) {
            const auto word = text.substr(first, n);
            cost += (n + 5) / 6;
            if (word == "qword" || word == "rdi" || word == "rsi" || word == "rbp" ||
                (first && text[first - 1] == ' ' && (word == "rax" || word == "rcx" || word == "rdx" || word == "rsp")))
                ++cost;
        } else if (k == 3)
            cost += (n + 1) / 2;
    }
    return cost;
}
std::string instruction_text(const ZydisFormatter &fmt, const Image &image, std::uint32_t ip, const FunctionOp &op) {
    constexpr auto hints = ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                           ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN;
    if (op.direct && op.ins.operand_count_visible == 1 && op.ins.raw.imm[0].is_relative && !(op.ins.attributes & hints))
        return std::string(ZydisMnemonicGetString(op.ins.mnemonic)) + " +0x" + hex_rva(*op.direct);
    return assembly_text(fmt, image, ip, op);
}

NativeAnswer assembly_page(const ZydisFormatter &fmt, const Image &image, const FunctionCode &code, std::string scope,
                           std::size_t limit, std::size_t skip, bool operands, RecentFunction *recent) {
    NativeAnswer answer;
    answer.scope = "assembly" + scope;
    const auto first = std::min(skip, code.ops.size());
    const auto count = std::min(limit, code.ops.size() - first);
    answer.limited = count < code.ops.size() - first;
    if (!count)
        return answer;
    auto it = code.ops.begin();
    // Session pages can seek in either direction. Remember one iterator per
    // 64 instructions so reading every page walks the map only once to index it.
    constexpr std::size_t stride = 64;
    if (recent && first >= stride) {
        auto &checkpoints = recent->assembly_checkpoints;
        if (checkpoints.empty())
            checkpoints.push_back(it);
        while (checkpoints.size() <= first / stride)
            checkpoints.push_back(std::next(checkpoints.back(), stride));
        it = std::next(checkpoints[first / stride], first % stride);
    } else {
        std::advance(it, first);
    }
    bool block = true;
    std::uint32_t after = 0;
    for (std::size_t n = 0; n < count; ++n, ++it) {
        const auto &[ip, op] = *it;
        std::string text;
        if (operands) {
            text = instruction_text(fmt, image, ip, op);
        } else {
            FunctionOp visible;
            visible.direct = op.direct;
            const auto bytes = image.at(ip, true).first(op.ins.length);
            text = intel_decoder().read(bytes, visible.ins, visible.ops) ? instruction_text(fmt, image, ip, visible)
                                                                         : "(unformatted instruction)";
        }
        if (block || ip != after || code.labels.contains(ip))
            answer.lines.push_back({ip, std::move(text)});
        else {
            answer.lines.back().text += '\n';
            answer.lines.back().text += text;
        }
        after = ip + op.ins.length;
        block = terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
    }
    return answer;
}

// A move immediately consumed by an update of the same register. The second
// operand must still mean the same thing before the move, and the update's
// flags must have passed can_lift. A memory source is read exactly once.
bool consumes_move(const BodyRow &row, std::uint32_t ip, const FunctionOp &op) {
    if (row.kind != BodyRowKind::Statement || row.op->ins.mnemonic != ZYDIS_MNEMONIC_MOV ||
        row.rva + row.op->ins.length != ip || !compound_operator(op.ins.mnemonic) ||
        op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER || row.op->ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER ||
        row.op->ops[0].reg.value != op.ops[0].reg.value)
        return false;
    const auto &rhs = op.ops[1];
    return rhs.type == ZYDIS_OPERAND_TYPE_IMMEDIATE ||
           (rhs.type == ZYDIS_OPERAND_TYPE_REGISTER &&
            ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, rhs.reg.value) !=
            ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, op.ops[0].reg.value));
}

FunctionBody plan_body(const Image &image, FunctionCode &code) {
    analyze_flags(code);
    const auto layout = shapes(image, code);
    FunctionBody body;
    body.rows.reserve(code.ops.size());
    bool new_block = true, meaningful = false;
    ZydisMnemonic stack_run = ZYDIS_MNEMONIC_INVALID;
    auto literal = [&](std::uint32_t ip, std::string text) {
        body.rows.push_back({ip, BodyRowKind::Text, nullptr, std::move(text)});
    };
    for (auto it = code.ops.begin(); it != code.ops.end(); ++it) {
        const auto &[ip, op] = *it;
        auto next = std::next(it);
        auto after = ip + op.ins.length;
        unsigned nops = 1;
        if (op.ins.mnemonic == ZYDIS_MNEMONIC_NOP && !(op.ins.attributes & special_prefix)) {
            while (next != code.ops.end() && next->first == after && !code.labels.contains(after) &&
                   next->second.ins.mnemonic == ZYDIS_MNEMONIC_NOP && !(next->second.ins.attributes & special_prefix)) {
                ++nops;
                after += next->second.ins.length;
                it = next++;
            }
        }
        const bool gap = next == code.ops.end() || next->first != after;
        const bool label = code.labels.contains(ip);
        const bool head = new_block || label;
        new_block = gap || terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
        if (head) {
            const auto hex_digits = std::max(1u, (std::bit_width(ip) + 3u) / 4u);
            body.assembly_anchor_cost += 4 + hex_digits / 3;
            stack_run = ZYDIS_MNEMONIC_INVALID;
        }
        if (label && !layout.hidden_labels.contains(ip))
            literal(ip, "L" + hex_rva(ip) + ":");
        if (layout.heads.contains(ip))
            literal(ip, "do {");
        if (layout.folded.contains(ip)) {
            stack_run = ZYDIS_MNEMONIC_INVALID;
            continue;
        }
        if (nops > 1) {
            literal(ip, "/* " + std::to_string(nops) + " NOPs, " + std::to_string(after - ip) + " bytes */");
            meaningful = true;
        } else if (const auto guard = layout.guards.find(ip); guard != layout.guards.end()) {
            literal(guard->second.rva, guard->second.text);
            meaningful = true;
        } else if (layout.latches.contains(ip) || layout.predicates.contains(ip)) {
            const auto p = layout.predicates.find(ip);
            const auto pred = p == layout.predicates.end() ? flags_test(op.ins.mnemonic) : p->second;
            const auto evidence = p == layout.predicates.end() ? ip : std::prev(it)->first;
            literal(evidence, layout.latches.contains(ip) ? "} while (" + pred + ");"
                                                          : "if (" + pred + ") " + transfer(code, *op.direct));
            meaningful = true;
        } else if (can_lift(op)) {
            const auto m = op.ins.mnemonic;
            meaningful |= m != ZYDIS_MNEMONIC_RET;
            if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP) {
                if (m == stack_run && !head && body.rows.back().text.size() < 100) {
                    auto &line = body.rows.back().text;
                    line.resize(line.size() - 2);
                    line += ", " + reg(op.ops[0].reg.value) + ");";
                } else {
                    literal(ip, statement(image, code, ip, op));
                }
                stack_run = gap ? ZYDIS_MNEMONIC_INVALID : m;
                if (!gap)
                    continue;
            } else if (!head && !body.rows.empty() && consumes_move(body.rows.back(), ip, op)) {
                auto &row = body.rows.back();
                row.kind = BodyRowKind::Update;
                row.op = &op;
            } else {
                const bool compare = m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST;
                const bool register_compare = compare && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
                    op.ops[1].type != ZYDIS_OPERAND_TYPE_MEMORY;
                if (register_compare && op.ins.cpu_flags && !(op.live_flags_after & written_flags(*op.ins.cpu_flags))) {
                    // Both operands are registers or an immediate. With no
                    // observable flags this comparison has no side effect.
                    meaningful = true;
                } else {
                    // A bare Jcc states the tested flags and target in one instruction.
                    // Keep this spelling when the condition could not be lifted.
                    const bool short_asm = compare || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR ||
                                           (m == ZYDIS_MNEMONIC_CALL && op.direct);
                    body.has_short_assembly |= short_asm;
                    body.rows.push_back({ip, short_asm ? BodyRowKind::ShortAssembly : BodyRowKind::Statement, &op, {}});
                }
            }
        } else {
            body.inline_assembly = true;
            body.rows.push_back({ip, BodyRowKind::Assembly, &op, {}});
        }
        stack_run = ZYDIS_MNEMONIC_INVALID;
        if (!terminal(op) && gap)
            literal(it->first, "/* falls through to +0x" + hex_rva(after) + " */");
    }
    if (!meaningful)
        body.prefer_assembly = true;
    return body;
}

const std::string &render_row(const Image &image, const FunctionCode &code, BodyRow &row) {
    if (row.text.empty()) {
        if (row.kind == BodyRowKind::Update) {
            const auto &move = code.ops.find(row.rva)->second;
            const auto &op = *row.op;
            row.text = reg(op.ops[0].reg.value) + " = " + value(image, row.rva, move, move.ops[1]) + " " +
                compound_operator(op.ins.mnemonic) + " " + value(image, row.rva + move.ins.length, op, op.ops[1]) + ";";
        } else if (row.kind == BodyRowKind::Assembly || row.kind == BodyRowKind::ShortAssembly) {
            row.text = instruction_text(intel_decoder().formatter, image, row.rva, *row.op);
        } else {
            row.text = statement(image, code, row.rva, *row.op);
        }
    }
    return row.text;
}

// Exact on short bodies. On longer bodies each sampled row represents a
// disjoint interval; the estimate weights all intervals by their actual size.
// Sampling chooses the display form only. It never limits discovery or output.
template <class Iterator, class Cost>
std::size_t sampled_cost(Iterator it, std::size_t size, Cost cost) {
    const auto samples = std::min<std::size_t>(size, 32);
    std::size_t previous = 0, total = 0;
    for (std::size_t i = 0; i < samples; ++i) {
        const auto begin = i * size / samples, end = (i + 1) * size / samples;
        const auto middle = begin + (end - begin) / 2;
        std::advance(it, middle - previous);
        previous = middle;
        total += (end - begin) * cost(*it);
    }
    return total;
}

bool prefer_assembly(const Image &image, const FunctionCode &code, FunctionBody &body) {
    if (!body.prefer_assembly.has_value()) {
        auto pseudo = sampled_cost(body.rows.begin(), body.rows.size(), [&](BodyRow &row) {
            const auto &text = render_row(image, code, row);
            return estimate(text) + !text.ends_with(';');
        });
        if (body.inline_assembly || body.has_short_assembly)
            pseudo += estimate("; inline assembly");
        const auto assembly = body.assembly_anchor_cost + sampled_cost(code.ops.begin(), code.ops.size(), [&](const auto &op) {
            return 1 + estimate(instruction_text(intel_decoder().formatter, image, op.first, op.second));
        });
        body.prefer_assembly = pseudo >= assembly;
    }
    return *body.prefer_assembly;
}

NativeAnswer body_page(const Image &image, const FunctionCode &code, FunctionBody &body, std::string scope,
                       NativeMode mode, std::size_t limit, std::size_t skip) {
    NativeAnswer answer;
    answer.scope = "pseudo-C" + scope;
    if (body.inline_assembly || (mode == NativeMode::Explain && body.has_short_assembly))
        answer.scope += "; inline assembly";
    const auto first = std::min(skip, body.rows.size());
    const auto end = first + std::min(limit, body.rows.size() - first);
    answer.limited = end < body.rows.size();
    if (first == end)
        return answer;
    auto &line = answer.lines.emplace_back(NativeLine{body.rows[first].rva, {}});
    for (auto i = first; i < end; ++i) {
        auto &row = body.rows[i];
        if (i != first)
            line.text += '\n';
        if (mode == NativeMode::Decompile && row.kind == BodyRowKind::ShortAssembly) {
            line.text += statement(image, code, row.rva, *row.op);
            continue;
        }
        const auto &text = render_row(image, code, row);
        if (mode == NativeMode::Decompile && row.kind == BodyRowKind::Assembly)
            line.text.append("asm { ").append(text).append(" }");
        else
            line.text += text;
    }
    return answer;
}
} // namespace

std::string format_flow_instruction(const Image &image, std::uint32_t rva, unsigned length,
                                    std::optional<std::uint32_t> direct) {
    FunctionOp op{};
    op.direct = direct;
    const auto &decoder = intel_decoder();
    const auto bytes = image.at(rva, true);
    if (bytes.size() < length || !decoder.read(bytes.first(length), op.ins, op.ops) || op.ins.length != length)
        return "(unformatted instruction)";
    if (!op.direct && (op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
        op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) && op.ins.raw.imm[0].is_relative) {
        const auto target=std::int64_t(rva)+length+op.ins.raw.imm[0].value.s;
        if (target>=0 && target<image.pe.image_size) op.direct=static_cast<std::uint32_t>(target);
    }
    return instruction_text(decoder.formatter, image, rva, op);
}

NativeAnswer explain_function(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end,
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent, bool fragment) {
    NativeAnswer error;
    if (image.at(start, true).empty()) {
        error.error = "address has no executable file bytes";
        return error;
    }
    std::array<std::byte, 4096> buffer;
    std::pmr::monotonic_buffer_resource storage(buffer.data(), buffer.size());
    FunctionCode local(&storage);
    const bool fresh = !recent || !recent->code || recent->entry != start || recent->code->bound != end ||
                       recent->code->fragment != fragment;
    if (fresh && recent)
        recent->reset(start);
    auto &code = recent ? *recent->code : local;
    if (fresh) {
        code.fragment = fragment;
        discover(image, start, end, recent || mode != NativeMode::FunctionAssembly, code);
    }
    if (code.ops.empty()) {
        error.error = "could not decode function entry";
        return error;
    }
    const auto &fmt = intel_decoder().formatter;
    std::string scope;
    if (fragment)
        scope += "; fragment from +0x" + hex_rva(start);
    if (code.inferred)
        scope += "; inferred extent";
    if (!code.partial.empty())
        scope += "; partial: " + code.partial;
    if (mode == NativeMode::FunctionAssembly)
        return assembly_page(fmt, image, code, std::move(scope), limit, skip, recent != nullptr, recent);
    if (mode == NativeMode::Explain && code.ops.size() <= 2 && terminal(code.ops.rbegin()->second))
        return assembly_page(fmt, image, code, std::move(scope), limit, skip, true, recent);

    std::optional<std::string> local_leaf;
    auto &leaf = recent ? recent->leaf : local_leaf;
    if (!fragment && (!recent || !recent->checked_leaf)) {
        leaf = leaf_return(code, start);
        if (recent)
            recent->checked_leaf = true;
    }
    if (leaf) {
        const std::string expression = "return " + *leaf + ";";
        if (mode == NativeMode::Explain) {
            const auto cost = estimate(expression);
            if (cost >= 2 * code.ops.size() + 4) {
                // Leaf evaluation is bounded at 64 instructions. Resolve close
                // choices exactly, including addresses on assembly block heads.
                std::size_t assembly = 0;
                bool head = true;
                std::uint32_t after = 0;
                for (const auto &[ip, op] : code.ops) {
                    assembly += 1 + estimate(instruction_text(fmt, image, ip, op));
                    if (head || ip != after || code.labels.contains(ip))
                        assembly += 4 + hex_rva(ip).size() / 3;
                    if (assembly > cost)
                        break;
                    head = terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR;
                    after = ip + op.ins.length;
                }
                if (cost >= assembly)
                    return assembly_page(fmt, image, code, std::move(scope), limit, skip, true, recent);
            }
        }
        NativeAnswer answer;
        answer.scope = "pseudo-C" + scope;
        if (mode == NativeMode::Explain) {
            if (!skip && limit)
                answer.lines.push_back({start, expression});
            return answer;
        }
        const std::array<std::string, 3> rows{"fn_" + hex_rva(start) + " {", "  " + expression, "}"};
        const auto first = std::min<std::size_t>(skip, rows.size());
        const auto last = first + std::min<std::size_t>(limit, rows.size() - first);
        answer.limited = last < rows.size();
        if (first < last) {
            auto &line = answer.lines.emplace_back(NativeLine{start, rows[first]});
            for (auto i = first + 1; i < last; ++i)
                line.text.append("\n").append(rows[i]);
        }
        return answer;
    }

    std::optional<FunctionBody> local_body;
    auto &body = recent ? recent->body : local_body;
    if (!body)
        body.emplace(plan_body(image, code));
    auto answer = mode == NativeMode::Explain && prefer_assembly(image, code, *body)
        ? assembly_page(fmt, image, code, std::move(scope), limit, skip, true, recent)
        : body_page(image, code, *body, std::move(scope), mode, limit, skip);
    if (mode == NativeMode::Explain)
        answer.resume_rva = code.resume_rva;
    return answer;
}
} // namespace dfa::native
