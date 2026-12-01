#include "native_function.hpp"
#include <array>
#include <charconv>

namespace dfa::native {
namespace {
// Fold volatile integer values. A single ordinary load may move into the return
// expression only when it remains unconditional and is evaluated exactly once.
enum Precedence : unsigned { BitOr=1, BitXor, BitAnd, Shift, Sum, Product, Atom };
struct Value {
    std::string text;
    unsigned width = 64;
    // Dropping a truncation is valid only inside another operation that
    // discards at least the same high bits. Widening and right shifts use text.
    std::string low_expression;
    unsigned low_width = 0;
    Precedence precedence = Atom;
};

std::string cast(unsigned bits, const std::string &v, bool sign = false) {
    return (sign ? "i" : "u") + std::to_string(bits) + "(" + v + ")";
}
std::string low_term(const Value &v,unsigned bits,unsigned precedence) {
    if (bits>v.low_width) return v.text;
    return v.precedence<precedence ? "("+v.low_expression+")" : v.low_expression;
}
Value modular(unsigned bits,std::string expr,Precedence precedence) {
    return {cast(bits,expr),bits,std::move(expr),bits,precedence};
}
Value narrow(Value v, unsigned bits) {
    if (v.width > bits) {
        const auto precedence=bits<=v.low_width ? v.precedence : Atom;
        return modular(bits,low_term(v,bits,0),precedence);
    }
    // In C the enclosing cast happens after a shift, addition or product.
    // Preserve a zero-extended input before a wider machine operation.
    if (bits == 64 && v.width < bits) return {cast(bits,v.text),bits};
    v.width = bits;
    return v;
}
std::optional<unsigned> slot(ZydisRegister r) {
    switch (ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64, r)) {
    case ZYDIS_REGISTER_RAX:
        return 0;
    case ZYDIS_REGISTER_RCX:
        return 1;
    case ZYDIS_REGISTER_RDX:
        return 2;
    case ZYDIS_REGISTER_R8:
        return 3;
    case ZYDIS_REGISTER_R9:
        return 4;
    case ZYDIS_REGISTER_R10:
        return 5;
    case ZYDIS_REGISTER_R11:
        return 6;
    default:
        return {};
    }
}
bool high_byte(ZydisRegister r) {
    return r == ZYDIS_REGISTER_AH || r == ZYDIS_REGISTER_CH || r == ZYDIS_REGISTER_DH || r == ZYDIS_REGISTER_BH;
}
struct Comparison {
    Value left, right;
    bool test;
};
struct State {
    std::array<Value, 7> regs{{{"", 64}, {"arg1", 64}, {"arg2", 64}, {"arg3", 64}, {"arg4", 64}, {"", 64}, {"", 64}}};
    std::optional<Comparison> cmp;
    std::string memory_read;
};
std::optional<Value> read_reg(const State &s, ZydisRegister reg) {
    const auto id = slot(reg);
    if (!id || high_byte(reg) || s.regs[*id].text.empty())
        return {};
    return narrow(s.regs[*id], ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64, reg));
}
std::optional<Value> operand(const State &s, const ZydisDecodedOperand &op, unsigned bits) {
    if (op.type == ZYDIS_OPERAND_TYPE_REGISTER)
        return read_reg(s, op.reg.value);
    // This evaluator rejects calls, stores and instructions that modify RSP.
    // The Win64 home area is not an input argument and a subslot is not a slot.
    if (op.type == ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type == ZYDIS_MEMOP_TYPE_MEM &&
        op.mem.base == ZYDIS_REGISTER_RSP && op.mem.index == ZYDIS_REGISTER_NONE &&
        op.mem.segment == ZYDIS_REGISTER_SS && op.mem.disp.value >= 40 && !(op.mem.disp.value % 8) &&
        op.size && op.size <= 64) {
        return narrow({"arg" + std::to_string(op.mem.disp.value / 8),64}, op.size);
    }
    if (op.type == ZYDIS_OPERAND_TYPE_IMMEDIATE) {
        auto n = op.imm.value.u;
        if (bits < 64)
            n &= (UINT64_C(1) << bits) - 1;
        return Value{n < 1000 ? std::to_string(n) : "0x" + hex_rva(n), bits};
    }
    return {};
}
struct Relation {
    const char *op;
    bool signed_operands = false;
};
Relation relation(bool test, ZydisMnemonic branch) {
    switch (branch) {
    case ZYDIS_MNEMONIC_JZ:   return {" == "};
    case ZYDIS_MNEMONIC_JNZ:  return {" != "};
    case ZYDIS_MNEMONIC_JB:   return {" < "};
    case ZYDIS_MNEMONIC_JNB:  return {" >= "};
    case ZYDIS_MNEMONIC_JBE:  return {" <= "};
    case ZYDIS_MNEMONIC_JNBE: return {" > "};
    case ZYDIS_MNEMONIC_JL:   return {" < ", true};
    case ZYDIS_MNEMONIC_JNL:  return {" >= ", true};
    case ZYDIS_MNEMONIC_JLE:  return {" <= ", true};
    case ZYDIS_MNEMONIC_JNLE: return {" > ", true};
    case ZYDIS_MNEMONIC_JS:   return {test ? " < " : nullptr, true};
    case ZYDIS_MNEMONIC_JNS:  return {test ? " >= " : nullptr, true};
    default: return {nullptr};
    }
}
std::optional<std::string> condition(const Comparison &c, ZydisMnemonic branch) {
    const auto rel = relation(c.test, branch);
    if (!rel.op)
        return {};
    auto left = c.left.text, right = c.right.text;
    if (c.test) {
        if (left != right)
            left = "(" + left + " & " + right + ")";
        // TEST clears CF and OF. Unsigned comparisons against zero implement
        // JB/JAE/JBE/JA even when the tested operands differ.
        right = "0";
    }
    if (rel.signed_operands) {
        left = cast(c.left.width, left, true);
        if (branch != ZYDIS_MNEMONIC_JS && branch != ZYDIS_MNEMONIC_JNS)
            right = cast(c.left.width, right, true);
    }
    return left + rel.op + right;
}

std::string select_value(const Comparison &cmp,ZydisMnemonic branch,const std::string &predicate,
                         const std::string &yes,const std::string &no) {
    if (yes==no) return yes;
    if (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ) {
        const Value *tested=nullptr;
        if (cmp.test && cmp.left.text==cmp.right.text) tested=&cmp.left;
        else if (!cmp.test && cmp.right.text=="0") tested=&cmp.left;
        else if (!cmp.test && cmp.left.text=="0") tested=&cmp.right;
        const auto &nonzero=branch==ZYDIS_MNEMONIC_JNZ ? yes : no;
        // The GNU conditional evaluates a compound value once and keeps the
        // fallback lazy. A narrower flag test cannot stand for the full value.
        if (tested && tested->precedence!=Atom && tested->text==nonzero)
            return "("+nonzero+" ?: "+(branch==ZYDIS_MNEMONIC_JNZ ? no : yes)+")";
    }
    // Match the compared values, not the register names. A MOV between CMP
    // and CMOV may have replaced either register without disturbing flags.
    const bool forward=yes==cmp.left.text && no==cmp.right.text;
    const bool reverse=yes==cmp.right.text && no==cmp.left.text;
    if (!cmp.test && (forward || reverse) && cmp.left.width==cmp.right.width &&
        (cmp.left.width==32 || cmp.left.width==64)) {
        const bool less=branch==ZYDIS_MNEMONIC_JB || branch==ZYDIS_MNEMONIC_JBE ||
                        branch==ZYDIS_MNEMONIC_JL || branch==ZYDIS_MNEMONIC_JLE;
        const bool greater=branch==ZYDIS_MNEMONIC_JNB || branch==ZYDIS_MNEMONIC_JNBE ||
                           branch==ZYDIS_MNEMONIC_JNL || branch==ZYDIS_MNEMONIC_JNLE;
        if (less || greater) {
            const auto signed_order=relation(false,branch).signed_operands;
            const auto bits=cmp.left.width;
            auto argument=[&](const Value &v) {
                return signed_order || bits==64 ? cast(bits,low_term(v,bits,0),signed_order) : v.text;
            };
            auto expr=std::string(less==forward ? "min(" : "max(")+argument(cmp.left)+", "+argument(cmp.right)+")";
            // A signed comparison still selects the original register bits.
            return signed_order ? cast(bits,expr) : expr;
        }
    }
    return "("+predicate+" ? "+yes+" : "+no+")";
}

ZydisMnemonic branch_for_select(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_CMOVB:
    case ZYDIS_MNEMONIC_SETB:
        return ZYDIS_MNEMONIC_JB;
    case ZYDIS_MNEMONIC_CMOVBE:
    case ZYDIS_MNEMONIC_SETBE:
        return ZYDIS_MNEMONIC_JBE;
    case ZYDIS_MNEMONIC_CMOVL:
    case ZYDIS_MNEMONIC_SETL:
        return ZYDIS_MNEMONIC_JL;
    case ZYDIS_MNEMONIC_CMOVLE:
    case ZYDIS_MNEMONIC_SETLE:
        return ZYDIS_MNEMONIC_JLE;
    case ZYDIS_MNEMONIC_CMOVNB:
    case ZYDIS_MNEMONIC_SETNB:
        return ZYDIS_MNEMONIC_JNB;
    case ZYDIS_MNEMONIC_CMOVNBE:
    case ZYDIS_MNEMONIC_SETNBE:
        return ZYDIS_MNEMONIC_JNBE;
    case ZYDIS_MNEMONIC_CMOVNL:
    case ZYDIS_MNEMONIC_SETNL:
        return ZYDIS_MNEMONIC_JNL;
    case ZYDIS_MNEMONIC_CMOVNLE:
    case ZYDIS_MNEMONIC_SETNLE:
        return ZYDIS_MNEMONIC_JNLE;
    case ZYDIS_MNEMONIC_CMOVNS:
    case ZYDIS_MNEMONIC_SETNS:
        return ZYDIS_MNEMONIC_JNS;
    case ZYDIS_MNEMONIC_CMOVNZ:
    case ZYDIS_MNEMONIC_SETNZ:
        return ZYDIS_MNEMONIC_JNZ;
    case ZYDIS_MNEMONIC_CMOVS:
    case ZYDIS_MNEMONIC_SETS:
        return ZYDIS_MNEMONIC_JS;
    case ZYDIS_MNEMONIC_CMOVZ:
    case ZYDIS_MNEMONIC_SETZ:
        return ZYDIS_MNEMONIC_JZ;
    default:
        return ZYDIS_MNEMONIC_INVALID;
    }
}

std::optional<Value> address(const State &s, const FunctionOp &op, bool load = false) {
    const auto &mem = op.ops[1].mem;
    const auto width = load ? unsigned(op.ins.address_width) : std::min<unsigned>(op.ins.address_width, op.ops[0].size);
    std::string expr;
    if (mem.base != ZYDIS_REGISTER_NONE) {
        const auto base = read_reg(s, mem.base);
        if (!base)
            return {};
        expr = load && mem.index==ZYDIS_REGISTER_NONE && !mem.disp.value ? base->text : low_term(*base,width,Sum);
    }
    if (mem.index != ZYDIS_REGISTER_NONE) {
        const auto idx = read_reg(s, mem.index);
        if (!idx)
            return {};
        if (!expr.empty())
            expr += " + ";
        expr += low_term(*idx,width,mem.scale>1 ? Product : Sum);
        if (mem.scale > 1)
            expr += " * " + std::to_string(mem.scale);
    }
    const auto d = mem.disp.value;
    if (d && !expr.empty()) {
        const auto magnitude = d < 0 ? 0 - static_cast<std::uint64_t>(d) : static_cast<std::uint64_t>(d);
        expr += (d < 0 ? " - " : " + ") + std::to_string(magnitude);
    } else if (expr.empty()) {
        expr = std::to_string(d);
    }
    if (load && mem.index == ZYDIS_REGISTER_NONE && !d && width == 64)
        return Value{expr, width};
    return modular(width,std::move(expr),Sum);
}

std::optional<Value> compute(const FunctionOp &op, State &s) {
    const auto m = op.ins.mnemonic;
    const auto width = op.ops[0].size;
    if (m == ZYDIS_MNEMONIC_LEA && op.ops[1].type == ZYDIS_OPERAND_TYPE_MEMORY)
        return address(s, op);
    if (m == ZYDIS_MNEMONIC_MOV || m == ZYDIS_MNEMONIC_MOVZX || m == ZYDIS_MNEMONIC_MOVSX ||
        m == ZYDIS_MNEMONIC_MOVSXD) {
        auto v = operand(s, op.ops[1], width);
        if (!v && op.ops[1].type == ZYDIS_OPERAND_TYPE_MEMORY) {
            const auto &mem = op.ops[1].mem;
            if (!s.memory_read.empty() || mem.segment == ZYDIS_REGISTER_FS || mem.segment == ZYDIS_REGISTER_GS)
                return {};
            auto addr = address(s, op, true);
            if (!addr)
                return {};
            s.memory_read = "mem" + std::to_string(op.ops[1].size) + "[" + addr->text + "]";
            v = Value{"@read@", op.ops[1].size};
        }
        if (!v)
            return {};
        if (m == ZYDIS_MNEMONIC_MOVSX || m == ZYDIS_MNEMONIC_MOVSXD)
            return Value{cast(width, cast(op.ops[1].size, v->text, true)), width};
        return narrow(*v, width);
    }
    // A write to flags invalidates the saved comparison for subsequent Jcc.
    if (m != ZYDIS_MNEMONIC_NOT)
        s.cmp.reset();
    if ((m == ZYDIS_MNEMONIC_XOR || m == ZYDIS_MNEMONIC_SUB) && op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[0].reg.value == op.ops[1].reg.value)
        return Value{"0", width};
    auto a = operand(s, op.ops[0], width);
    if (m == ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible == 3)
        a = operand(s, op.ops[1], width);
    if (!a)
        return {};
    if (m == ZYDIS_MNEMONIC_NEG || m == ZYDIS_MNEMONIC_NOT || m == ZYDIS_MNEMONIC_INC || m == ZYDIS_MNEMONIC_DEC) {
        auto expr = m == ZYDIS_MNEMONIC_NEG   ? "-" + a->text
                    : m == ZYDIS_MNEMONIC_NOT ? "~" + a->text
                                              : a->text + (m == ZYDIS_MNEMONIC_INC ? " + 1" : " - 1");
        return Value{cast(width, expr), width};
    }
    if (op.ins.operand_count_visible < 2)
        return {};
    const auto b = operand(s, op.ops[op.ins.operand_count_visible - 1], width);
    if (!b)
        return {};
    const char *symbol;
    Precedence precedence;
    switch (m) {
    case ZYDIS_MNEMONIC_ADD:
        symbol = " + "; precedence=Sum;
        break;
    case ZYDIS_MNEMONIC_SUB:
        symbol = " - "; precedence=Sum;
        break;
    case ZYDIS_MNEMONIC_IMUL:
        symbol = " * "; precedence=Product;
        break;
    case ZYDIS_MNEMONIC_AND:
        symbol = " & "; precedence=BitAnd;
        break;
    case ZYDIS_MNEMONIC_OR:
        symbol = " | "; precedence=BitOr;
        break;
    case ZYDIS_MNEMONIC_XOR:
        symbol = " ^ "; precedence=BitXor;
        break;
    case ZYDIS_MNEMONIC_SHL:
    case ZYDIS_MNEMONIC_SHR:
    case ZYDIS_MNEMONIC_SAR: {
        const auto source = m == ZYDIS_MNEMONIC_SAR ? cast(width, a->text, true) : a->text;
        const auto &count=op.ops[1];
        const unsigned mask=width==64 ? 63 : 31;
        const auto amount=count.type==ZYDIS_OPERAND_TYPE_IMMEDIATE ? std::to_string(count.imm.value.u & mask) :
            "("+b->text+" & "+std::to_string(mask)+")";
        auto expr=source+(m==ZYDIS_MNEMONIC_SHL ? " << " : " >> ")+amount;
        if (m==ZYDIS_MNEMONIC_SHR) return Value{"("+expr+")",width};
        return modular(width,std::move(expr),Shift);
    }
    default:
        return {};
    }
    return modular(width,low_term(*a,width,precedence)+symbol+
        low_term(*b,width,precedence+unsigned(m==ZYDIS_MNEMONIC_SUB)),precedence);
}

std::optional<std::string> evaluate(const FunctionCode &code, std::uint32_t ip, State s, unsigned &fuel,
                                    unsigned depth) {
    if (depth > 6)
        return {};
    while (fuel) {
        --fuel;
        const auto it = code.ops.find(ip);
        if (it == code.ops.end())
            return {};
        const auto &op = it->second;
        const auto &ins = op.ins;
        const auto m = ins.mnemonic;
        const auto next = ip + ins.length;
        if ((ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                               ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN)) ||
            ins.meta.branch_type == ZYDIS_BRANCH_TYPE_FAR)
            return {};
        if (m == ZYDIS_MNEMONIC_RET && !ins.operand_count_visible) {
            auto result = s.regs[0].text;
            if (result.empty())
                return {};
            if (!s.memory_read.empty()) {
                const auto pos = result.find("@read@");
                if (pos == result.npos || result.find("@read@", pos + 6) != result.npos)
                    return {};
                result.replace(pos, 6, s.memory_read);
            }
            return result;
        }
        if (ins.meta.category == ZYDIS_CATEGORY_COND_BR || m == ZYDIS_MNEMONIC_JMP) {
            if (!op.direct || *op.direct < next)
                return {};
            if (m == ZYDIS_MNEMONIC_JMP) {
                ip = *op.direct;
                continue;
            }
            if (!s.cmp || !s.memory_read.empty())
                return {};
            const auto pred = condition(*s.cmp, m);
            if (!pred)
                return {};
            auto yes = evaluate(code, *op.direct, s, fuel, depth + 1);
            auto no = evaluate(code, next, s, fuel, depth + 1);
            if (!yes || !no || yes->size() + no->size() + pred->size() > 500)
                return {};
            return select_value(*s.cmp,m,*pred,*yes,*no);
        }
        if (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST) {
            auto a = operand(s, op.ops[0], op.ops[0].size), b = operand(s, op.ops[1], op.ops[0].size);
            if (!a || !b)
                return {};
            s.cmp = Comparison{*a, *b, m == ZYDIS_MNEMONIC_TEST};
        } else if (const auto cc = branch_for_select(m); cc != ZYDIS_MNEMONIC_INVALID) {
            if (!s.cmp || !s.memory_read.empty() || op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER ||
                high_byte(op.ops[0].reg.value))
                return {};
            const auto id = slot(op.ops[0].reg.value);
            const auto pred = condition(*s.cmp, cc);
            if (!id || !pred)
                return {};
            const auto old = read_reg(s, op.ops[0].reg.value);
            if (ins.operand_count_visible == 2) {
                auto rhs = operand(s, op.ops[1], op.ops[0].size);
                if (!old || !rhs || op.ops[0].size < 32)
                    return {};
                s.regs[*id] = {select_value(*s.cmp,cc,*pred,rhs->text,old->text),op.ops[0].size};
            } else {
                if (s.regs[*id].text != "0")
                    return {};
                s.regs[*id] = {"(" + *pred + ")", 8};
            }
            if (s.regs[*id].text.size() > 240)
                return {};
        } else if (m != ZYDIS_MNEMONIC_NOP && m != ZYDIS_MNEMONIC_ENDBR64) {
            if (!ins.operand_count_visible || op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER ||
                (op.ops[0].size != 32 && op.ops[0].size != 64))
                return {};
            auto reg = slot(op.ops[0].reg.value);
            if (!reg)
                return {};
            auto v = compute(op, s);
            if (!v || v->text.size() > 240)
                return {};
            s.regs[*reg] = *v;
        }
        ip = next;
    }
    return {};
}
} // namespace

bool comparison_supported(ZydisMnemonic operation, ZydisMnemonic branch) {
    return relation(operation == ZYDIS_MNEMONIC_TEST, branch).op != nullptr;
}

std::optional<std::string> comparison_condition(ZydisMnemonic operation, ZydisMnemonic branch, unsigned bits,
                                                std::string left, std::string right) {
    return condition({{std::move(left), bits}, {std::move(right), bits}, operation == ZYDIS_MNEMONIC_TEST}, branch);
}

std::optional<std::string> leaf_return(const FunctionCode &code, std::uint32_t entry) {
    if (!code.partial.empty() || code.ops.size() > 64)
        return {};
    // Some native ABIs return a pair in RAX and RDX. Retain independent
    // writes to RDX even when the compiler computes RAX afterwards.
    const auto is_rdx=[](ZydisRegister r) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RDX;
    };
    for (auto it=code.ops.begin(); it!=code.ops.end(); ++it) {
        if (it->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET || it==code.ops.begin()) continue;
        auto prior=it;
        while (prior!=code.ops.begin()) {
            const auto next=prior--;
            const auto &op=prior->second;
            if (prior->first+op.ins.length!=next->first) break;
            const auto category=op.ins.meta.category;
            if (category==ZYDIS_CATEGORY_RET || category==ZYDIS_CATEGORY_CALL ||
                category==ZYDIS_CATEGORY_COND_BR || category==ZYDIS_CATEGORY_UNCOND_BR) break;
            bool read=false;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && is_rdx(v.reg.value)) {
                    if (v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) return {};
                    read |= (v.actions & ZYDIS_OPERAND_ACTION_MASK_READ)!=0;
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY)
                    read |= is_rdx(v.mem.base) || is_rdx(v.mem.index);
            }
            if (read || op.incoming) break;
        }
    }
    unsigned fuel = 128;
    return evaluate(code, entry, {}, fuel, 0);
}
} // namespace dfa::native
