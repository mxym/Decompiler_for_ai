#include "native_function.hpp"
#include "native_decode.hpp"
#include <array>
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
           op.ins.mnemonic == ZYDIS_MNEMONIC_INT3 || op.ins.mnemonic == ZYDIS_MNEMONIC_UD2 ||
           op.ins.mnemonic == ZYDIS_MNEMONIC_HLT;
}

void discover(const Image &image, std::uint32_t start, std::optional<std::uint32_t> end, bool operands,
              FunctionCode &code) {
    code.inferred = !end.has_value();
    const auto bound = std::min<std::uint64_t>(std::uint64_t(start) + image.at(start, true).size(),
                                               end ? std::uint64_t(*end) : std::uint64_t(start) + 65536);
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
                issue("4096-instruction budget");
                return;
            }
            const auto inserted = code.ops.try_emplace(next, ip);
            auto &op = inserted->second;
            const auto bytes = image.at(ip, true);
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
                    if (branch && target >= start && std::uint64_t(target) < bound &&
                        !(code.inferred && ip == start && cat == ZYDIS_CATEGORY_UNCOND_BR)) {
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

// Omit a flag write only when a straight-line suffix kills every written bit
// before any consumer. Unknown control flow conservatively keeps the assembly.
bool flags_dead(const FunctionCode &code, std::uint32_t ip, ZyanU32 live) {
    auto it = code.ops.lower_bound(ip);
    for (unsigned n = 0; n < 24 && it != code.ops.end() && it->first == ip; ++n, ++it) {
        const auto &ins = it->second.ins;
        if (ins.meta.category == ZYDIS_CATEGORY_RET)
            return true;
        if (ins.cpu_flags) {
            const auto &f = *ins.cpu_flags;
            if (f.tested & live)
                return false;
            live &= ~(f.modified | f.set_0 | f.set_1 | f.undefined);
            if (!live)
                return true;
        }
        if (ins.meta.category == ZYDIS_CATEGORY_CALL || ins.meta.category == ZYDIS_CATEGORY_COND_BR ||
            terminal(it->second))
            return false;
        ip += ins.length;
    }
    return false;
}
std::string transfer(const FunctionCode &code, std::uint32_t target) {
    return code.ops.contains(target) ? "goto L" + hex_rva(target) + ";" : "jump_to(image+0x" + hex_rva(target) + ");";
}

std::string statement(const Image &image, const FunctionCode &code, std::uint32_t ip, const FunctionOp &op) {
    const auto &ins = op.ins;
    const auto m = ins.mnemonic;
    if (ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK))
        return {};
    if (m == ZYDIS_MNEMONIC_RET && !ins.operand_count_visible)
        return "ret();";
    if (ins.meta.category == ZYDIS_CATEGORY_COND_BR && op.direct) {
        if (auto pred = flags_test(m))
            return std::string("if (") + pred + ") " + transfer(code, *op.direct);
        return {};
    }
    if (m == ZYDIS_MNEMONIC_JMP && op.direct)
        return transfer(code, *op.direct);
    if (m == ZYDIS_MNEMONIC_CALL && op.direct)
        return "call(sub_" + hex_rva(*op.direct) + ");";
    if (!ins.operand_count_visible)
        return {};
    auto a = value(image, ip, op, op.ops[0]);
    if (a.empty())
        return {};
    if (m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP) {
        // The operand size controls the stack increment in long mode.
        if (ins.operand_width != 64 || op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER)
            return {};
        return std::string(m == ZYDIS_MNEMONIC_PUSH ? "push(" : "pop(") + a + ");";
    }
    if (m == ZYDIS_MNEMONIC_CALL || m == ZYDIS_MNEMONIC_JMP) {
        if (op.ops[0].type == ZYDIS_OPERAND_TYPE_IMMEDIATE)
            return {};
        if (const auto name=import_target(image,ip,ins,op.ops[0]); !name.empty())
            a="iat["+name+"]";
        return std::string(m == ZYDIS_MNEMONIC_CALL ? "call(" : "jump_to(") + a + ");";
    }
    if (ins.operand_count_visible != 2)
        return {};
    if (op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
        ZydisRegisterGetClass(op.ops[0].reg.value) != ZYDIS_REGCLASS_GPR8 &&
        ZydisRegisterGetClass(op.ops[0].reg.value) != ZYDIS_REGCLASS_GPR16 &&
        ZydisRegisterGetClass(op.ops[0].reg.value) != ZYDIS_REGCLASS_GPR32 &&
        ZydisRegisterGetClass(op.ops[0].reg.value) != ZYDIS_REGCLASS_GPR64)
        return {};
    auto b = value(image, ip, op, op.ops[1]);
    if (b.empty())
        return {};
    if (m == ZYDIS_MNEMONIC_MOV)
        return a + " = " + b + ";";
    if (m == ZYDIS_MNEMONIC_LEA) {
        const auto addr = location(image, ip, op, op.ops[1], false);
        return addr.empty() ? "" : a + " = " + addr + ";";
    }
    if (m == ZYDIS_MNEMONIC_MOVSX || m == ZYDIS_MNEMONIC_MOVSXD || m == ZYDIS_MNEMONIC_MOVZX)
        return a + " = " + (m == ZYDIS_MNEMONIC_MOVZX ? "u" : "i") + std::to_string(op.ops[1].size) + "(" + b + ");";
    if (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST)
        return std::string("flags = ") + (m == ZYDIS_MNEMONIC_CMP ? "cmp" : "test") + std::to_string(op.ops[0].size) +
               "(" + a + ", " + b + ");";
    const char *symbol;
    switch (m) {
    case ZYDIS_MNEMONIC_ADD:
        symbol = " += ";
        break;
    case ZYDIS_MNEMONIC_SUB:
        symbol = " -= ";
        break;
    case ZYDIS_MNEMONIC_XOR:
        symbol = " ^= ";
        break;
    case ZYDIS_MNEMONIC_OR:
        symbol = " |= ";
        break;
    case ZYDIS_MNEMONIC_AND:
        symbol = " &= ";
        break;
    case ZYDIS_MNEMONIC_IMUL:
        symbol = " *= ";
        break;
    default:
        return {};
    }
    if (ins.cpu_flags) {
        const auto &f = *ins.cpu_flags;
        if (!flags_dead(code, ip + ins.length, f.modified | f.set_0 | f.set_1 | f.undefined))
            return {};
    }
    return a + symbol + b + ";";
}

// A contiguous single-entry loop with one conditional back edge can be
// written as do/while. Other control flow keeps its explicit jump targets.
struct Shapes {
    std::set<std::uint32_t> heads, latches, hidden_labels;
    std::map<std::uint32_t, std::string> predicates;
    std::set<std::uint32_t> folded;
};

Shapes shapes(const Image &image, const FunctionCode &code) {
    Shapes out;
    std::map<std::uint32_t, unsigned> incoming;
    for (const auto &[ip, op] : code.ops)
        if (op.direct &&
            (op.ins.meta.category == ZYDIS_CATEGORY_COND_BR || op.ins.meta.category == ZYDIS_CATEGORY_UNCOND_BR))
            ++incoming[*op.direct];
    for (auto it = code.ops.begin(); it != code.ops.end(); ++it) {
        const auto &[ip, op] = *it;
        if (op.ins.meta.category != ZYDIS_CATEGORY_COND_BR || !op.direct || !flags_test(op.ins.mnemonic))
            continue;
        if (it != code.ops.begin() && !code.labels.contains(ip)) {
            const auto &[prev, cmp] = *std::prev(it);
            const auto m = cmp.ins.mnemonic;
            if (prev + cmp.ins.length == ip && (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST) &&
                cmp.ins.cpu_flags) {
                const auto &f = *cmp.ins.cpu_flags;
                const auto writes = f.modified | f.set_0 | f.set_1 | f.undefined;
                if (flags_dead(code, ip + op.ins.length, writes) && flags_dead(code, *op.direct, writes)) {
                    auto lhs = value(image, prev, cmp, cmp.ops[0]);
                    auto rhs = value(image, prev, cmp, cmp.ops[1]);
                    if (cmp.ops[1].type == ZYDIS_OPERAND_TYPE_IMMEDIATE && cmp.ops[1].imm.is_signed &&
                        cmp.ops[1].imm.value.s < 0)
                        rhs = "u" + std::to_string(cmp.ops[0].size) + "(" + rhs + ")";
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
NativeAnswer page(const std::vector<NativeLine> &rows, std::uint32_t start, std::string scope,
                  const std::set<std::uint32_t> *blocks, std::size_t limit, std::size_t skip) {
    NativeAnswer ans;
    ans.scope = std::move(scope);
    const auto first = std::min(rows.size(), skip), last = std::min(rows.size(), first + limit);
    ans.limited = last < rows.size();
    if (blocks) {
        for (auto i = first; i < last; ++i) {
            if (i == first || blocks->contains(rows[i].rva))
                ans.lines.push_back(rows[i]);
            else
                ans.lines.back().text += "\n" + rows[i].text;
        }
    } else if (first < last) {
        std::string text;
        for (auto i = first; i < last; ++i) {
            if (i != first)
                text += '\n';
            text += rows[i].text;
        }
        ans.lines.push_back({start, std::move(text)});
    }
    return ans;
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
        FunctionOp visible{};
        visible.direct = op.direct;
        const auto bytes = image.at(ip, true).first(op.ins.length);
        auto text = operands ? instruction_text(fmt, image, ip, op) : intel_decoder().read(bytes, visible.ins, visible.ops)
                        ? instruction_text(fmt, image, ip, visible) : "(unformatted instruction)";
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
                              NativeMode mode, std::uint32_t limit, std::uint32_t skip, RecentFunction *recent) {
    NativeAnswer error;
    if (image.at(start, true).empty()) {
        error.error = "address has no executable file bytes";
        return error;
    }
    std::array<std::byte, 4096> buffer;
    std::pmr::monotonic_buffer_resource storage(buffer.data(), buffer.size());
    FunctionCode local(&storage);
    const bool fresh = !recent || !recent->code || recent->entry != start;
    if (fresh && recent)
        recent->reset(start);
    auto &code = recent ? *recent->code : local;
    if (fresh)
        discover(image, start, end, recent || mode != NativeMode::FunctionAssembly, code);
    if (recent && mode == NativeMode::Explain && !recent->explain_scope.empty())
        return page(recent->explanation, start, recent->explain_scope, recent->explain_asm ? &recent->heads : nullptr, limit, skip);
    if (recent && mode == NativeMode::Decompile && !recent->pseudo_scope.empty())
        return page(recent->pseudo, start, recent->pseudo_scope, nullptr, limit, skip);
    if (code.ops.empty()) {
        error.error = "could not decode function entry";
        return error;
    }
    const auto &fmt = intel_decoder().formatter;
    std::string scope;
    if (code.inferred)
        scope += "; inferred extent";
    if (!code.partial.empty())
        scope += "; partial: " + code.partial;
    std::vector<NativeLine> asms, pseudo;
    if (mode == NativeMode::FunctionAssembly)
        return assembly_page(fmt, image, code, std::move(scope), limit, skip, recent != nullptr, recent);
    const bool tiny = code.ops.size() <= 2 && terminal(code.ops.rbegin()->second);
    if (tiny && mode == NativeMode::Explain)
        return assembly_page(fmt, image, code, std::move(scope), limit, skip, true, recent);
    auto finish_pseudo = [&](std::string label) {
        if (recent) {
            if (mode == NativeMode::Decompile) {
                recent->pseudo = std::move(pseudo);
                recent->pseudo_scope = std::move(label);
                return page(recent->pseudo, start, recent->pseudo_scope, nullptr, limit, skip);
            }
            recent->explanation = std::move(pseudo);
            recent->explain_scope = std::move(label);
            return page(recent->explanation, start, recent->explain_scope, nullptr, limit, skip);
        }
        return page(pseudo, start, std::move(label), nullptr, limit, skip);
    };
    auto leaf = leaf_return(code, start);
    if (leaf) {
        if (mode == NativeMode::Explain) {
            pseudo.push_back({start, "return " + *leaf + ";"});
        } else {
            pseudo.push_back({start, "fn_" + hex_rva(start) + " {"});
            pseudo.push_back({start, "  return " + *leaf + ";"});
            pseudo.push_back({start, "}"});
        }
        // Each instruction contributes at least its mnemonic and row separator.
        // The first block also carries an address. This bound certifies the
        // same choice as rendering and scoring every assembly instruction.
        std::size_t leaf_cost = 0;
        for (const auto &row : pseudo)
            leaf_cost += estimate(row.text) + (row.text.ends_with(';') ? 0 : 1);
        if (mode == NativeMode::Decompile || leaf_cost < 2 * code.ops.size() + 4)
            return finish_pseudo("pseudo-C" + scope);
    }
    const auto layout = leaf ? Shapes{} : shapes(image, code);
    std::set<std::uint32_t> block_heads = code.labels;
    bool new_block = true;
    ZydisMnemonic stack_run = ZYDIS_MNEMONIC_INVALID;
    std::size_t asm_cost = 0, c_cost = 0;
    bool inline_asm = false;
    for (const auto &[ip, op] : code.ops) {
        if (new_block)
            block_heads.insert(ip);
        new_block =
            terminal(op) || op.ins.meta.category == ZYDIS_CATEGORY_COND_BR || !code.ops.contains(ip + op.ins.length);
        if (mode == NativeMode::Explain) {
            auto text = instruction_text(fmt, image, ip, op);
            asm_cost += estimate(text) + 1;
            if (block_heads.contains(ip))
                asm_cost += 4 + hex_rva(ip).size() / 3;
            asms.push_back({ip, std::move(text)});
        }
        if (leaf)
            continue;
        if (code.labels.contains(ip) && !layout.hidden_labels.contains(ip))
            pseudo.push_back({ip, "L" + hex_rva(ip) + ":"});
        if (layout.heads.contains(ip))
            pseudo.push_back({ip, "do {"});
        if (layout.folded.contains(ip))
            continue;
        std::string expr;
        if (layout.latches.contains(ip) || layout.predicates.contains(ip)) {
            auto it = layout.predicates.find(ip);
            const std::string pred = it == layout.predicates.end() ? flags_test(op.ins.mnemonic) : it->second;
            expr = layout.latches.contains(ip) ? "} while (" + pred + ");"
                                               : "if (" + pred + ") " + transfer(code, *op.direct);
        } else {
            expr = statement(image, code, ip, op);
        }
        if (expr.empty()) {
            expr = "asm { " + (mode == NativeMode::Explain ? asms.back().text : instruction_text(fmt, image, ip, op)) + " }";
            inline_asm = true;
        }
        const auto m = op.ins.mnemonic;
        if ((m == ZYDIS_MNEMONIC_PUSH || m == ZYDIS_MNEMONIC_POP) && op.ops[0].type == ZYDIS_OPERAND_TYPE_REGISTER &&
            op.ins.operand_width == 64 && (expr.starts_with("push(") || expr.starts_with("pop("))) {
            if (m == stack_run && !block_heads.contains(ip) && !pseudo.empty()) {
                auto &line = pseudo.back().text;
                if (line.size() < 100 && code.ops.contains(ip + op.ins.length)) {
                    line.resize(line.size() - 2);
                    line += ", " + reg(op.ops[0].reg.value) + ");";
                    continue;
                }
            }
            stack_run = m;
        } else
            stack_run = ZYDIS_MNEMONIC_INVALID;
        pseudo.push_back({ip, std::move(expr)});
        const auto next = ip + op.ins.length;
        if (!terminal(op) && !code.ops.contains(next))
            pseudo.push_back({ip, transfer(code, next)});
    }
    if (mode == NativeMode::Explain)
        for (const auto &row : pseudo)
            c_cost += estimate(row.text) + (row.text.ends_with(';') ? 0 : 1);
    if (inline_asm)
        c_cost += estimate("; inline assembly");
    if (mode == NativeMode::Explain && c_cost >= asm_cost) {
        if (recent) {
            recent->heads = std::move(block_heads);
            recent->explanation = std::move(asms);
            recent->explain_asm = true;
            recent->explain_scope = "assembly" + scope;
            return page(recent->explanation, start, recent->explain_scope, &recent->heads, limit, skip);
        }
        return page(asms, start, "assembly" + scope, &block_heads, limit, skip);
    }
    if (inline_asm)
        scope += "; inline assembly";
    return finish_pseudo("pseudo-C" + scope);
}
} // namespace dfa::native
