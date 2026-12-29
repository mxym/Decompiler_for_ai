#include "native_function.hpp"
#include "native_stored_bytes.hpp"
#include "native_leaf_slots.hpp"
#include "native_call.hpp"
#include "native_decode.hpp"
#include "native_guard_range.hpp"
#include "native_integer.hpp"
#include "native_known_query.hpp"
#include "native_project.hpp"
#include "native_quotient.hpp"
#include "native_value_bits.hpp"
#include "native_xmm.hpp"
#include "native_xref_decode.hpp"
#include <array>
#include <bit>
#include <charconv>
#include <iterator>

namespace dfa::native {
namespace {
// Fold volatile integer values. Ordinary loads retain their order and count.
// A quotient inside a product needs grouping: a * (b / c) rounds before MUL.
enum Precedence : unsigned { BitOr=1, BitXor, BitAnd, Shift, Sum, Quotient, Product, Atom };
constexpr std::uint64_t width_mask(unsigned bits) {
    return bits==64 ? UINT64_MAX : (UINT64_C(1)<<bits)-1;
}
std::uint64_t upper_sum(std::uint64_t a,std::uint64_t b) {
    return a>UINT64_MAX-b ? UINT64_MAX : a+b;
}
std::uint64_t upper_product(std::uint64_t a,std::uint64_t b) {
    return a && b>UINT64_MAX/a ? UINT64_MAX : a*b;
}
// Keep the ordinary expression until every step of a division
// is proved. In particular the signed high half still needs a correction.
struct Division {
    enum Step { SignExtended, SignMask, SignBit, UnsignedProduct, SignedProduct, SignedHigh,
                PreShift, ScaledInput, HalfSign, BiasedHalf, SignedMultiple, ModularProduct,
                UnsignedPre, UnsignedHigh, UnsignedGap, UnsignedHalf, UnsignedAverage, UnsignedMultiple } step;
    unsigned shift;
    std::string dividend;
    std::uint64_t maximum=0, multiplier=0;
    // ModularProduct represents rotr(dividend * multiplier + maximum, shift).
    // Here maximum holds a modular offset, never an inferred value bound.
    bool negative=false; // sign of a signed product's scale, separate from its magnitude
};
enum class Predicate : unsigned char { None, Comparison, And, Or, Bitwise };
struct Choice {
    std::string condition;
    std::uint64_t yes,no;
};
struct Value {
    std::string text;
    unsigned width = 64;
    // Dropping a truncation is valid only inside another operation that
    // discards at least the same high bits. Widening and right shifts use text.
    std::string low_expression;
    unsigned low_width = 0;
    Precedence precedence = Atom;
    std::uint64_t maximum = width_mask(width);
    bool exact = false;
    // Partial writes can establish a low slice of an otherwise unknown GPR.
    unsigned available = 64;
    bool literal = false; // maximum is the immediate itself, not just a bound
    Predicate predicate = Predicate::None; // 0 or 1 within the known low slice
    // Original width of an input that may acquire a signed name.
    // Only copies/zero extensions keep this; arithmetic builds a new Value.
    unsigned char input_bits=0, pending_bits=0;
    // A narrower declaration says nothing about the other bits in an
    // ABI slot. Wait for the machine to select a covered slice.
    void mark_input(unsigned bits) {
        if (width<=bits) input_bits=static_cast<unsigned char>(width);
        else pending_bits=static_cast<unsigned char>(bits);
    }
    std::optional<Division> division;
    std::optional<Choice> choice;
    // Comparisons within one leaf are numbered in execution order. Two
    // SETcc operations can share flags even across a register copy.
    unsigned comparison=0;
    ZydisMnemonic branch=ZYDIS_MNEMONIC_INVALID;
    ByteStorage byte=ByteStorage::None;
    bool high_only=false;
};

std::string cast(unsigned bits, const std::string &v, bool sign = false) {
    return (sign ? "i" : "u") + std::to_string(bits) + "(" + v + ")";
}
std::string number(std::uint64_t n) { return n<1000 ? std::to_string(n) : "0x"+hex_rva(n); }
Value literal_value(unsigned bits,std::uint64_t n) {
    n&=width_mask(bits);
    return Value{number(n),bits,{},0,Atom,n,false,64,true};
}
Value choice(unsigned bits,std::string condition,std::uint64_t yes,std::uint64_t no) {
    yes&=width_mask(bits);
    no&=width_mask(bits);
    auto text="("+condition+" ? "+number(yes)+" : "+number(no)+")";
    if (bits==64) text="u64"+text;
    Value result{std::move(text),bits,{},0,Atom,std::max(yes,no)};
    result.choice=Choice{std::move(condition),yes,no};
    return result;
}
std::string low_term(const Value &v,unsigned bits,unsigned precedence) {
    if (bits>v.low_width) return v.text;
    return v.precedence<precedence ? "("+v.low_expression+")" : v.low_expression;
}
std::string signed_term(const Value &v) {
    // The sign cast itself consumes the low bits. Preserve narrower inputs
    // when a wider signed operation observes their zero extension.
    if (v.width==64 && v.low_width==32 && v.maximum<=UINT32_MAX)
        return cast(64,cast(32,low_term(v,32,0)),true);
    return cast(v.width,low_term(v,v.width,0),true);
}
Value modular(unsigned bits,std::string expr,Precedence precedence,std::uint64_t maximum=UINT64_MAX) {
    maximum=std::min(maximum,width_mask(bits));
    // This expression fits even the signed type of a promoted byte or word.
    // Its grouping still matters when embedded under a different operator.
    const bool exact=bits>=32 && maximum<=INT32_MAX;
    auto text=exact ? "("+expr+")" : cast(bits,expr);
    return {std::move(text),bits,std::move(expr),bits,precedence,maximum,exact};
}
const std::string &expression(const Value &v) {
    return v.exact ? v.low_expression : v.text;
}
Value narrow(Value v, unsigned bits) {
    if (v.width > bits) {
        if (v.literal) return literal_value(bits,v.maximum);
        if (v.maximum<=width_mask(bits)) {
            v.width=bits;
            // A logical high-half shift can also fit in a dword. The
            // following signed correction still needs its product proof.
            if (bits!=32 || !v.division || (v.division->step!=Division::SignBit &&
                v.division->step!=Division::SignedHigh && v.division->step!=Division::UnsignedMultiple &&
                v.division->step!=Division::UnsignedHigh))
                v.division.reset();
            return v;
        }
        if (v.choice) return choice(bits,std::move(v.choice->condition),v.choice->yes,v.choice->no);
        const auto precedence=bits<=v.low_width ? v.precedence : Atom;
        auto low=modular(bits,low_term(v,bits,0),precedence);
        if (v.input_bits || v.pending_bits) low.mark_input(v.input_bits ? v.input_bits : v.pending_bits);
        if (bits==32 && v.division && v.division->step==Division::SignedHigh)
            low.division=std::move(v.division);
        return low;
    }
    // In C the enclosing cast happens after a shift, addition or product.
    // Preserve a zero-extended input before a wider machine operation.
    if (bits == 64 && v.width < bits) {
        const bool unwrap=v.low_width>=v.width;
        // If a narrower cast stays inside v.text it already makes the
        // input unsigned, so a later shift need not repeat it.
        const auto input=unwrap || !v.low_width ? v.input_bits : static_cast<unsigned char>(0);
        Value wide{cast(bits,v.text),bits,unwrap ? std::move(v.low_expression) : std::move(v.text),
                v.width,unwrap ? v.precedence : Atom,v.maximum,false,64,v.literal,v.predicate,input};
        if (v.width==32 && v.division && v.division->step==Division::UnsignedPre)
            wide.division=std::move(v.division);
        wide.comparison=v.comparison;
        wide.branch=v.branch;
        wide.byte=v.byte;
        return wide;
    }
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
    case ZYDIS_REGISTER_RDI:
        return 7;
    case ZYDIS_REGISTER_RSI:
        return 8;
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
    bool result_flags = false;
    // SUB and NEG produce CMP's ordering flags. JS/JNS inspect the
    // truncated result instead, since signed subtraction can overflow.
    std::optional<Value> difference;
    // For ADD, left is the truncated sum and right is one original addend.
    bool sum=false;
    unsigned id=0;
};

// A balanced frame with no stack references is bookkeeping. Check the
// original instructions in place so all evidence and jump RVAs stay intact.
struct LeafFrame {
    std::uint32_t body;
    std::size_t count;
    const FunctionOp *restore=nullptr;
    const FunctionOp *early_restore=nullptr;
};

// A second POP RBP; RET requires a complete forward graph. The caller
// verifies the unique prologue, both adjacent pairs and every visible
// RBP/RSP use. No body instruction may change the saved word or the
// stack pointer. Thus each reachable RET restores the same entry RBP
// and reaches the same entry RSP, never skipping or repeating a POP.
bool split_exits(const Image &image,const FunctionCode &code,std::uint32_t entry,const LeafFrame &frame) {
    if (!image.is_elf() || !image.sysv_abi() || (image.bytes[7]!=0 && image.bytes[7]!=3) ||
        (image.has_entry() && image.pe.entry_rva==entry) || code.inferred || code.fragment || code.windowed ||
        !code.bound || !code.partial.empty() || !code.switches.empty() || !code.jumps.empty()) return false;
    const auto home=image.function_home(entry);
    if (!home || home->first!=entry || home->second!=*code.bound) return false;
    auto next=std::uint64_t{entry};
    bool fall=true;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (ip!=next || (!fall && !op.incoming) || op.non_branch_entry || op.no_return ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                               ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BRANCH_TAKEN |
                               ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN))) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.early_restore || &op==frame.restore) {
            fall=true;
            continue;
        }
        fall=m!=ZYDIS_MNEMONIC_RET && m!=ZYDIS_MNEMONIC_JMP;
        if (m==ZYDIS_MNEMONIC_RET) {
            if (op.incoming || ins.length!=1 || ins.operand_count_visible ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            continue;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || m==ZYDIS_MNEMONIC_JMP) {
            if (!visible_data(ins) || !op.direct || *op.direct<next) return false;
            const auto target=code.ops.find(*op.direct);
            if (target==code.ops.end() || op.destination!=&target->second ||
                (m==ZYDIS_MNEMONIC_JMP && target->second.ins.mnemonic==ZYDIS_MNEMONIC_POP)) return false;
        } else if (!visible_data(ins)) return false;
        for (unsigned i=0;i<ins.operand_count_visible;++i)
            if (op.ops[i].type==ZYDIS_OPERAND_TYPE_MEMORY && m!=ZYDIS_MNEMONIC_LEA) return false;
    }
    return next==*code.bound;
}

// One named word, immediately consumed through its actual high-byte
// alias. Leave partial updates and values used on other paths alone.
bool high_word_result(const FunctionCode &code,const LeafFrame &frame,std::uint32_t entry,unsigned bits,
                      const Project &types,bool sysv) {
    if (!bits || frame.count<3 || frame.count>5 || frame.early_restore || !code.bound ||
        code.inferred || code.fragment || code.windowed || code.overlap || code.has_targets ||
        code.back_edge || !code.jumps.empty() || !code.switches.empty()) return false;
    std::array<const FunctionOp*,5> ops{};
    std::size_t n=0;
    std::uint64_t next=entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return || ins.address_width!=64 ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (n>=ops.size() || ins.raw.prefix_count>1) return false;
        if (ins.raw.prefix_count) {
            const auto p=ins.raw.prefixes[0].value;
            if (n || ((p&0xf0)!=0x40 && !(p==0x66 && ins.mnemonic==ZYDIS_MNEMONIC_MOV))) return false;
        }
        ops[n++]=&op;
    }
    if (next!=*code.bound || n!=frame.count || ops[n-1]->ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
        ops[n-1]->ins.length!=1 || ops[n-1]->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
    const auto &load=*ops[0], &use=*ops[1];
    if (load.ins.operand_count_visible!=2 || use.ins.operand_count_visible!=2 ||
        (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV && load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX) ||
        !load.names || load.names->field.empty() || load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        load.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || load.ops[1].size!=16) return false;
    const auto reg=[](const auto &v,ZydisRegister r) {
        return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
    };
    const bool cmp=use.ins.mnemonic==ZYDIS_MNEMONIC_CMP;
    const auto &high=use.ops[cmp ? 0 : 1];
    if (high.type!=ZYDIS_OPERAND_TYPE_REGISTER || !high_byte(high.reg.value) ||
        !slot(high.reg.value) || slot(high.reg.value)!=slot(load.ops[0].reg.value)) return false;
    if (cmp) {
        if (use.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || ops[2]->ins.operand_count_visible!=1 ||
            !reg(ops[2]->ops[0],ZYDIS_REGISTER_AL)) return false;
        if (n==4) {
            // SETcc writes only AL. The compared byte remains in AH,
            // so without MOVZX EAX,AL this proves only a byte return.
            const bool dword=load.ins.mnemonic==ZYDIS_MNEMONIC_MOVZX &&
                !load.ins.raw.prefix_count && reg(load.ops[0],ZYDIS_REGISTER_EAX);
            // MOV AX also proves bits 15:8; it does not define any higher
            // accumulator bits. Admit only a complete frameless leaf.
            const bool word=code.ops.size()==4 && frame.body==entry && !frame.restore &&
                code.transfers.empty() && !code.resume_rva &&
                load.ins.mnemonic==ZYDIS_MNEMONIC_MOV && load.ins.raw.prefix_count==1 &&
                load.ins.raw.prefixes[0].value==0x66 && reg(load.ops[0],ZYDIS_REGISTER_AX) &&
                reg(high,ZYDIS_REGISTER_AH) && use.ops[1].size==8;
            if (bits!=8 || !types.typed(entry) || types.return_width(entry)!=8 ||
                (!dword && !word) || !code.field_casts.empty() ||
                load.names->floating_bits || types.mixed_read_names()) return false;
            const auto arg=types.parameter(entry,0);
            const auto &v=load.ops[1];
            const std::string_view field=load.names->field;
            if (arg.bits!=64 || arg.reference || arg.name.empty() || arg.name=="u16" ||
                !types.parameter(entry,1).name.empty() || !field.starts_with(arg.name) ||
                !field.substr(arg.name.size()).starts_with("->") || field.find_first_of("[]().")!=field.npos ||
                v.actions!=ZYDIS_OPERAND_ACTION_READ || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base!=(sysv ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RCX) ||
                v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.disp.value<0) return false;
        } else if (n!=5 || ops[3]->ins.operand_count_visible!=2 ||
                   ops[3]->ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || !reg(ops[3]->ops[0],ZYDIS_REGISTER_EAX) ||
                   !reg(ops[3]->ops[1],ZYDIS_REGISTER_AL)) return false;
        const auto m=ops[2]->ins.mnemonic;
        return m==ZYDIS_MNEMONIC_SETB || m==ZYDIS_MNEMONIC_SETNB ||
               m==ZYDIS_MNEMONIC_SETBE || m==ZYDIS_MNEMONIC_SETNBE;
    }
    if (bits<=8 || use.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || !reg(use.ops[0],ZYDIS_REGISTER_EAX))
        return false;
    // A scale of the extracted byte (at most 9 * 255) is exact.
    if (n==3) return true;
    const auto &scale=*ops[2];
    return n==4 && scale.ins.mnemonic==ZYDIS_MNEMONIC_LEA && scale.ins.operand_count_visible==2 &&
           reg(scale.ops[0],ZYDIS_REGISTER_EAX) &&
           scale.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && scale.ops[1].mem.base==ZYDIS_REGISTER_RAX &&
           scale.ops[1].mem.index==ZYDIS_REGISTER_RAX && !scale.ops[1].mem.disp.value;
}

LeafFrame leaf_frame(const FunctionCode &code,std::uint32_t entry,const Image *integer_image=nullptr) {
    LeafFrame plain{entry,code.ops.size()};
    if (!plain.count || code.overlap || code.back_edge) return plain;
    auto head=code.ops.begin();
    if (head->first!=entry) return plain;
    if (head->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) {
        if (plain.count<2 || head->second.ins.length!=4 || std::next(head)->first!=entry+4) return plain;
        ++head;
        plain.body=head->first;
        --plain.count;
    }
    if (plain.count<5) return plain;
    auto reg=[](const ZydisDecodedOperand &v,ZydisRegister r) {
        return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
    };
    const auto &push=head->second;
    // A nonvolatile is scratch only between a proved save and restore.
    // Require a register-only path: even a load through a different base
    // may observe the saved word.
    if (integer_image && push.ins.mnemonic==ZYDIS_MNEMONIC_PUSH && push.ins.length==1 &&
        reg(push.ops[0],ZYDIS_REGISTER_RBX)) {
        const auto ret=std::prev(code.ops.end()),pop=std::prev(ret),body=std::next(head);
        if (ret->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET || ret->second.incoming ||
            pop->second.ins.mnemonic!=ZYDIS_MNEMONIC_POP || pop->second.ins.length!=1 ||
            !reg(pop->second.ops[0],ZYDIS_REGISTER_RBX) || pop->first+1!=ret->first ||
            code.fragment || code.windowed || !code.transfers.empty() || code.resume_rva) return plain;
        auto next=head->first+1;
        for (auto it=body;it!=pop;++it) {
            const auto &[ip,op]=*it;
            if (ip!=next || op.incoming || op.non_branch_entry ||
                op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE ||
                op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH || op.ins.mnemonic==ZYDIS_MNEMONIC_POP) return plain;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_MEMORY || (v.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,v.reg.value)==ZYDIS_REGISTER_RSP))
                    return plain;
            }
            next+=op.ins.length;
        }
        if (next!=pop->first || pop->second.incoming || pop->second.non_branch_entry) return plain;
        return {body->first,plain.count-2,&pop->second};
    }
    if (push.ins.mnemonic!=ZYDIS_MNEMONIC_PUSH || push.ins.length!=1 || !reg(push.ops[0],ZYDIS_REGISTER_RBP))
        return plain;
    const auto setup=std::next(head),body=std::next(setup),ret=std::prev(code.ops.end()),pop=std::prev(ret);
    const auto &mov=setup->second;
    if (setup->first!=head->first+1 || mov.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || mov.ins.length!=3 ||
        !reg(mov.ops[0],ZYDIS_REGISTER_RBP) || !reg(mov.ops[1],ZYDIS_REGISTER_RSP) ||
        body->first!=setup->first+3 || pop->second.ins.mnemonic!=ZYDIS_MNEMONIC_POP ||
        pop->second.ins.length!=1 || !reg(pop->second.ops[0],ZYDIS_REGISTER_RBP) ||
        ret->first!=pop->first+1 || ret->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET || ret->second.incoming)
        return plain;
    auto stack=[](ZydisRegister r) {
        const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
        return full==ZYDIS_REGISTER_RSP || full==ZYDIS_REGISTER_RBP;
    };
    const FunctionOp *early=nullptr;
    for (auto it=body;it!=pop;++it) {
        const auto &op=it->second;
        if (integer_image && !early && op.ins.mnemonic==ZYDIS_MNEMONIC_POP && op.ins.length==1 &&
            reg(op.ops[0],ZYDIS_REGISTER_RBP)) {
            early=&op;
            if (++it==pop || it->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET) return plain;
            continue;
        }
        if (op.ins.meta.category==ZYDIS_CATEGORY_RET) return plain;
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if ((v.type==ZYDIS_OPERAND_TYPE_REGISTER && stack(v.reg.value)) ||
                (v.type==ZYDIS_OPERAND_TYPE_MEMORY && (stack(v.mem.base) || stack(v.mem.index)))) return plain;
        }
    }
    LeafFrame frame{body->first,plain.count-3-(early!=nullptr),&pop->second,early};
    if (early && !split_exits(*integer_image,code,entry,frame)) return plain;
    return frame;
}

// Only a whole scalar getter, not one arm or a substring of a larger
// routine. leaf_frame accounts for the entry marker and balanced RBP
// bookkeeping; the two remaining instructions must be the load and RET.
bool direct_zero_extension(const FunctionCode &code,const LeafFrame &frame,
                           std::uint32_t entry,unsigned result_bits) {
    if (result_bits<=8 || frame.count!=2 || frame.early_restore || code.inferred ||
        code.fragment || code.windowed || code.overlap || !code.bound || code.has_targets ||
        code.back_edge || !code.jumps.empty() || !code.switches.empty()) return false;
    std::uint64_t next=entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (ip!=frame.body) {
            if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.length!=1 ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            continue;
        }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || ins.operand_count_visible!=2 ||
            !op.names || op.names->field.empty() || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (op.ops[0].reg.value!=ZYDIS_REGISTER_EAX && op.ops[0].reg.value!=ZYDIS_REGISTER_RAX) ||
            op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY || op.ops[1].size>=result_bits ||
            (ins.raw.prefix_count && (ins.raw.prefix_count!=1 ||
                                     (ins.raw.prefixes[0].value&0xf0)!=0x40))) return false;
    }
    return next==*code.bound;
}

// Preserve a dead EAX load only in a small, complete Win64 integer leaf.
// The second read must be from the same intact incoming DWORD slot.
// Reject a frame, extra memory, a discovered alternate entry, a call,
// an alias, or a partial definition.
bool dead_win64_stack_read(const Image &image,const FunctionCode &code,std::uint32_t entry,const Project &types) {
    if (image.sysv_abi() || !windows_user_subsystem(image.pe.subsystem) ||
        (image.has_entry() && image.pe.entry_rva==entry) || code.ops.size()<3 || code.ops.size()>12 ||
        !types.typed(entry) || types.mixed_read_names() || types.return_width(entry)!=32 ||
        code.ops.begin()->first!=entry || code.fragment || code.windowed || code.overlap || code.has_targets ||
        code.back_edge || code.resume_rva || !code.partial.empty() || !code.transfers.empty() ||
        !code.jumps.empty() || !code.switches.empty()) return false;
    const auto reg32=[](ZydisRegister r) {
        const auto s=slot(r);
        return s && *s<7 && ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,r)==32;
    };
    const auto eax=[](ZydisRegister r) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RAX;
    };
    const auto address_reg=[](ZydisRegister r) {
        if (r==ZYDIS_REGISTER_NONE) return true;
        const auto s=slot(r);
        return s && *s<7;
    };
    std::uint64_t next=entry;
    std::int64_t incoming=0;
    unsigned reads=0;
    bool live_eax=false;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.raw.prefix_count && (ins.raw.prefix_count!=1 ||
                                      (ins.raw.prefixes[0].value&0xf0)!=0x40))) return false;
        next+=ins.length;
        if (m==ZYDIS_MNEMONIC_RET)
            return ip==code.ops.rbegin()->first && ins.length==1 && !ins.operand_count_visible &&
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && (!code.bound || next==*code.bound) &&
                   reads==2 && !live_eax;
        if (ins.operand_count_visible!=2 ||
            (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA &&
             m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_XOR)) return false;
        const auto &dst=op.ops[0], &src=op.ops[1];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || !reg32(dst.reg.value)) return false;
        bool sees_eax=false;
        if (m==ZYDIS_MNEMONIC_LEA) {
            if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.type!=ZYDIS_MEMOP_TYPE_AGEN ||
                !address_reg(src.mem.base) || !address_reg(src.mem.index)) return false;
            sees_eax=eax(src.mem.base) || eax(src.mem.index);
        } else if (src.type==ZYDIS_OPERAND_TYPE_REGISTER && reg32(src.reg.value)) {
            sees_eax=eax(src.reg.value);
        } else {
            if ((m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_ADD) ||
                !frame_slot(src,ins.address_width) || src.mem.base!=ZYDIS_REGISTER_RSP ||
                src.actions!=ZYDIS_OPERAND_ACTION_READ || src.size!=32) return false;
            const auto offset=src.mem.disp.value;
            if (offset<40 || offset>64*8 || offset%8) return false;
            if (!reads) {
                if (ip!=entry || m!=ZYDIS_MNEMONIC_MOV || dst.reg.value!=ZYDIS_REGISTER_EAX) return false;
                const auto arg=types.parameter(entry,static_cast<unsigned>(offset/8-1));
                if (arg.name.empty() || arg.bits!=32 || arg.reference || image.vectorcall_entry(entry)) return false;
                // A stack-neutral export may legitimately lack unwind data.
                // Do not infer the incoming RSP from a declaration alone.
                if (!code.bound && image.export_aliases(entry).empty()) return false;
                for (unsigned i=0;;++i) {
                    const auto name=types.parameter(entry,i).name;
                    if (name.empty()) break;
                    if (name=="entry_rsp") return false; // Reserved by the physical read below.
                }
                incoming=offset;
            } else if (offset!=incoming || reads!=1) return false;
            ++reads;
        }
        if (ip==entry) {
            if (reads!=1) return false;
            live_eax=true;
        } else if (live_eax) {
            if (sees_eax || (eax(dst.reg.value) && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA))
                return false;
            if (eax(dst.reg.value)) live_eax=false;
        }
    }
    return false;
}

// A fixed incoming read is an observation, even when no value from it
// survives. Keep the decoded site separate from its symbolic argument.
struct FixedStackRead {
    std::uint32_t ip;
    unsigned operand,bits;
    std::int64_t offset;
};

struct FixedStackTrace {
    static constexpr unsigned none=UINT32_MAX;
    const Project *types=nullptr;
    std::optional<FixedStackRead> first,second;
    std::uint32_t next=0,end=0;
    unsigned awaited=none,full_write=none,pending=none;
    bool enabled=false,killed=false;

    bool step(const FunctionOp &op,std::uint32_t ip,std::uint16_t subsystem) {
        const auto &ins=op.ins;
        const auto after=std::uint64_t(ip)+ins.length;
        if (awaited!=none || ip!=next || after>end || op.incoming || op.non_branch_entry ||
            op.no_return || op.remote_label ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next=static_cast<std::uint32_t>(after);
        full_write=none;
        // The decoder identifies architectural NOPs, including WIDENOP.
        // Its memory-shaped operand does not evaluate an address or read data.
        if (ins.mnemonic==ZYDIS_MNEMONIC_NOP &&
            (ins.meta.category==ZYDIS_CATEGORY_NOP || ins.meta.category==ZYDIS_CATEGORY_WIDENOP) &&
            op.as_flow(ip,subsystem).flow==Flow::Next &&
            ins.meta.exception_class==ZYDIS_EXCEPTION_CLASS_NONE &&
            !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_IS_PRIVILEGED)))
            return true;
        if (ins.address_width!=64) return false;
        if (ins.raw.prefix_count && (ins.raw.prefix_count!=1 ||
                                    (ins.raw.prefixes[0].value&0xf0)!=0x40)) return false;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET)
            return next==end && ins.length==1 && !ins.operand_count_visible &&
                   ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
        // Use the transfer the normal leaf already models. Unknown hidden
        // data effects, transfers, and flag consumers are not a no-use proof.
        if (op.as_flow(ip,subsystem).flow!=Flow::Next || !visible_data(ins) ||
            ins.meta.exception_class!=ZYDIS_EXCEPTION_CLASS_NONE ||
            (ins.attributes & ZYDIS_ATTRIB_IS_PRIVILEGED) ||
            (ins.cpu_flags && ins.cpu_flags->tested)) return false;
        const auto old=[&](ZydisRegister r) {return pending!=none && slot(r).value_or(none)==pending;};
        bool read_old=false;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                read_old|=old(v.mem.base)||old(v.mem.index);
                if (v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) return false;
                // An address-generation operand is not a memory read.
                if (v.mem.type==ZYDIS_MEMOP_TYPE_AGEN || !v.actions) continue;
                if (!frame_slot(v,ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP ||
                    v.size!=32 || v.actions!=ZYDIS_OPERAND_ACTION_READ ||
                    v.mem.disp.value<40 || v.mem.disp.value>64*8 || v.mem.disp.value%8 ||
                    awaited!=none || second) return false;
                awaited=i;
            } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                read_old|=old(v.reg.value) && (v.actions & ZYDIS_OPERAND_ACTION_MASK_READ);
                if (!(v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto reg=slot(v.reg.value);
                if (!reg || *reg>=7) return false;
                // A true 32-bit GPR write also defines its upper half.
                // A conditional, partial, or read-modify-write cannot
                // establish an independent first definition or full kill.
                if (v.actions==ZYDIS_OPERAND_ACTION_WRITE && (v.size==32 || v.size==64)) {
                    if (full_write!=none) return false;
                    full_write=*reg;
                }
            }
        }
        if (read_old) return false; // Even a copied value no longer qualifies as unused.
        if (pending!=none && full_write==pending) {
            pending=none;
            killed=true;
        }
        return true;
    }

    bool read(std::uint32_t entry,std::uint32_t ip,unsigned index,const ZydisDecodedOperand &v) {
        if (awaited!=index) {enabled=false;return false;}
        awaited=none;
        const auto offset=v.mem.disp.value;
        if (!first) {
            if (full_write==none) {enabled=false;return false;}
            if (types) {
                const auto arg=types->parameter(entry,static_cast<unsigned>(offset/8-1));
                if (arg.name.empty() || arg.bits!=32 || arg.reference) {enabled=false;return false;}
            }
            first=FixedStackRead{ip,index,v.size,offset};
            pending=full_write;
            return false;
        }
        if (!killed || second || ip<=first->ip || v.size!=first->bits || offset!=first->offset) {
            enabled=false;
            return false;
        }
        second=FixedStackRead{ip,index,v.size,offset};
        return true;
    }
};

bool trace_fixed_win64_reads(const Image &image,const FunctionCode &code,std::uint32_t entry) {
    if (image.sysv_abi() || !windows_user_subsystem(image.pe.subsystem) ||
        (image.has_entry() && image.pe.entry_rva==entry) || image.vectorcall_entry(entry) ||
        !code.bound || *code.bound<=entry || code.inferred || code.fragment || code.windowed ||
        code.overlap || code.has_targets || code.back_edge || code.resume_rva || code.separate_cleanup ||
        !code.partial.empty() || !code.transfers.empty() || !code.jumps.empty() || !code.switches.empty())
        return false;
    const auto piece=image.runtime_piece(entry);
    return piece && !piece->handler && !piece->handler_flags && piece->entry==entry &&
           piece->begin==entry && piece->end==*code.bound && piece->entry_end==*code.bound &&
           image.contiguous_code(entry,*code.bound-entry);
}

struct State {
    // SysV numbers integer/pointer slots independently of the SSE inputs.
    // Stack offsets alone cannot determine a source argument ordinal.
    bool sysv;
    bool return_order=false;
    unsigned stack_reads=0;
    bool dead_stack_read=false; // Only the first of two verified Win64 incoming reads can be unused.
    FixedStackTrace fixed_stack;
    std::array<Value, 10> regs;
    std::optional<Comparison> cmp;
    unsigned comparisons=0;
    // Once a scalar operation's flag result is not represented, do not
    // use flags from that execution path to synthesize a later value.
    bool unmodeled_flags=false;
    bool guarded_bytes=false; // whole-leaf proof: unsigned guard and optional byte fallback
    std::vector<NativeLine> reads;
    std::size_t bound_reads=0; // reads that dominate both arms of a branch
    std::size_t eager_reads=0; // CMOV's source is read even when not selected
    std::array<std::uint32_t,6> backward{};
    unsigned backward_count=0;
    bool high_word=false;
    const FunctionOp *restore=nullptr;
    const FunctionOp *early_restore=nullptr;
    const CallFrame *call=nullptr;
    const Image *image=nullptr;
    FunctionCode *address_facts=nullptr;
    const Project *sysv_inputs=nullptr;
    const Project *input_names=nullptr;
    const Project *shift_names=nullptr;
    std::uint32_t entry=0;
    unsigned narrow_result=0;
    bool direct_zx=false;
    explicit State(bool sysv_abi,const Project *types=nullptr,std::uint32_t start=0)
        : sysv(sysv_abi),shift_names(types),entry(start) {
        static constexpr unsigned sysv_slots[]={7,8,2,1,3,4};
        for (unsigned i=0;i<(sysv ? 6u : 4u);++i) {
            auto &arg=regs[sysv ? sysv_slots[i] : i+1];
            arg.text="arg"+std::to_string(i+1);
            if (types) arg.mark_input(types->parameter(entry,i).bits);
        }
    }
    std::optional<unsigned> index(ZydisRegister reg) const {
        if (restore && restore->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
            restore->ops[0].reg.value==ZYDIS_REGISTER_RBX &&
            ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg)==ZYDIS_REGISTER_RBX) return 9;
        return slot(reg);
    }
    bool writable(unsigned id) const { return sysv || id<7 || id==9; }
};
std::optional<Value> read_reg(const State &s, ZydisRegister reg) {
    const auto id = s.index(reg);
    const auto bits = ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64, reg);
    if (!id && s.call && !high_byte(reg)) {
        const auto full=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,reg);
        if (full>=ZYDIS_REGISTER_RAX && full<=ZYDIS_REGISTER_R15)
            if (auto arg=s.call->surviving[full-ZYDIS_REGISTER_RAX])
                return narrow({"arg"+std::to_string(arg),64},bits);
    }
    if (!id || s.regs[*id].text.empty()) return {};
    if (s.regs[*id].high_only) {
        if (!high_byte(reg)) return {};
        auto lane=s.regs[*id];
        lane.high_only=false;
        lane.available=64;
        return lane;
    }
    if (bits>s.regs[*id].available) return {};
    if (high_byte(reg)) {
        // AH..BH select bits 8..15, even when the preceding instruction
        // wrote only a low byte. Consume the already materialized word
        // so a wider memory read is neither narrowed nor repeated.
        const auto &src=s.regs[*id];
        if (src.available<16) return {};
        if (src.literal) {
            const auto n=(src.maximum>>8)&255;
            return Value{number(n),8,{},0,Atom,n,false,64,true};
        }
        auto word=narrow(src,16);
        // AH, CH and DH extract bits 15:8, not a signed right shift.
        // The name replacing a single read can denote a signed short.
        if (s.high_word) word.text=cast(16,low_term(word,16,0));
        return Value{"("+word.text+" >> 8)",8,{},0,Atom,word.maximum>>8};
    }
    auto value = narrow(s.regs[*id], bits);
    value.available = 64;
    return value;
}
// A high byte is not a zero extension. Keep an isolated definition
// usable by AH/CH/DH/BH even when not one bit of the low byte is known.
void write_high(Value &old,Value value) {
    if (old.text.empty() || old.high_only || old.available<8) {
        value.high_only=true;
        value.available=0;
        value.predicate=Predicate::None;
        old=std::move(value);
        return;
    }
    const auto availability=std::max(old.available,16u);
    const auto width=std::max(16u,old.width);
    if (old.literal && value.literal) {
        old=literal_value(width,(old.maximum&~UINT64_C(0xff00))|((value.maximum&255)<<8));
        old.available=availability;
        return;
    }
    // Use an interval bound for the untouched low byte. Its maximum
    // need not be the low byte of the old maximum.
    const auto maximum=(old.maximum&~UINT64_C(0xffff)) |
        (std::min<std::uint64_t>(255,value.maximum)<<8) | std::min<std::uint64_t>(255,old.maximum);
    auto text=old.text;
    if (old.maximum>255) text+=" & ~0xff00";
    if (value.literal) {
        if (value.maximum) text+=" | "+number((value.maximum&255)<<8);
    } else {
        const auto high=value.input_bits ? cast(8,low_term(value,8,0)) : value.text;
        text+=" | ("+high+" << 8)";
    }
    auto low=narrow(old,8);
    old={"("+text+")",width,low_term(low,8,0),8,low.precedence,maximum,false,availability};
}

void write_reg(Value &old, Value value, unsigned bits) {
    if (old.high_only && bits==8) {
        old.high_only=false;
        old.available=64;
        value.available=8;
        write_high(value,std::move(old));
        old=std::move(value);
        return;
    }
    if (bits < 32) {
        // An AND on AL can be updating just the low byte of an SBB mask.
        // The other bits retain their previous value in each alternative.
        if (old.width>=32 && old.available==64 && old.choice && value.choice &&
            old.choice->condition==value.choice->condition) {
            const auto keep=width_mask(old.width)&~width_mask(bits);
            old=choice(old.width,std::move(value.choice->condition),(old.choice->yes&keep)|value.choice->yes,
                       (old.choice->no&keep)|value.choice->no);
            return;
        }
        if (old.text.empty() || old.available <= bits) value.available = bits;
        else if (old.maximum <= width_mask(bits)) value.available = old.available;
        else {
            // Preserve the untouched bits for a later wider read. When only
            // the low byte/word is used it can use its own expression directly.
            const auto keep = width_mask(old.width) & ~width_mask(bits);
            const auto maximum = (old.maximum & keep) | value.maximum;
            auto text = "(" + old.text + " & 0x" + hex_rva(keep);
            // The preserved high bits already contain zero in the
            // overwritten slice. Do not reinsert a proven zero value.
            if (!value.literal || value.maximum) {
                const auto low=value.input_bits ? cast(value.input_bits,low_term(value,value.input_bits,0)) : value.text;
                text += " | " + low;
            }
            text += ')';
            const auto precedence = bits <= value.low_width ? value.precedence : Atom;
            // A partial copy owns only its low slice. Retain the input
            // width as pending until a later read actually selects it.
            const unsigned source=value.input_bits ? value.input_bits : value.pending_bits;
            value = {std::move(text), old.width, low_term(value, bits, 0), bits,
                     precedence, maximum, false, old.available};
            if (source) value.mark_input(std::min(bits,source));
        }
    }
    old = std::move(value);
}
// Each load has its own identity, even when two operands use the same address.
// Keep the marker short until the final expression and its ordering are known.
std::string read_marker(std::size_t i) { return "@read@"+std::to_string(i); }
std::optional<Value> operand(const State &s, const ZydisDecodedOperand &op, unsigned bits,
                             std::optional<std::size_t> stack_marker={}) {
    if (op.type == ZYDIS_OPERAND_TYPE_REGISTER)
        return read_reg(s, op.reg.value);
    // This evaluator rejects calls, stores and instructions that modify RSP.
    // The Win64 home area is not an input argument and a subslot is not a slot.
    if (!s.sysv && op.type == ZYDIS_OPERAND_TYPE_MEMORY && op.mem.type == ZYDIS_MEMOP_TYPE_MEM &&
        op.mem.base == ZYDIS_REGISTER_RSP && op.mem.index == ZYDIS_REGISTER_NONE &&
        op.mem.segment == ZYDIS_REGISTER_SS && op.mem.disp.value >= 40 && !(op.mem.disp.value % 8) &&
        op.size && op.size <= 64) {
        const auto index=op.mem.disp.value/8;
        // Replace the atom, not the narrowed value: an i32 input may
        // still need its u32 cast when the result is returned directly.
        Value arg{stack_marker ? read_marker(*stack_marker) :
                  s.dead_stack_read ? read_marker(s.reads.size()) : "arg"+std::to_string(index),64};
        if (s.shift_names && index<=UINT32_MAX)
            arg.mark_input(s.shift_names->parameter(s.entry,static_cast<unsigned>(index-1)).bits);
        return narrow(std::move(arg),op.size);
    }
    if (op.type == ZYDIS_OPERAND_TYPE_IMMEDIATE) return literal_value(bits,op.imm.value.u);
    return {};
}
struct Relation {
    const char *op,*inverse;
    bool signed_operands = false;
};
Relation relation(bool test, ZydisMnemonic branch) {
    switch (branch) {
    case ZYDIS_MNEMONIC_JZ:   return {" == ", " != "};
    case ZYDIS_MNEMONIC_JNZ:  return {" != ", " == "};
    case ZYDIS_MNEMONIC_JB:   return {" < ", " >= "};
    case ZYDIS_MNEMONIC_JNB:  return {" >= ", " < "};
    case ZYDIS_MNEMONIC_JBE:  return {" <= ", " > "};
    case ZYDIS_MNEMONIC_JNBE: return {" > ", " <= "};
    case ZYDIS_MNEMONIC_JL:   return {" < ", " >= ", true};
    case ZYDIS_MNEMONIC_JNL:  return {" >= ", " < ", true};
    case ZYDIS_MNEMONIC_JLE:  return {" <= ", " > ", true};
    case ZYDIS_MNEMONIC_JNLE: return {" > ", " <= ", true};
    case ZYDIS_MNEMONIC_JS:   return {test ? " < " : nullptr, " >= ", true};
    case ZYDIS_MNEMONIC_JNS:  return {test ? " >= " : nullptr, " < ", true};
    default: return {};
    }
}
std::optional<std::string> remainder_condition(const Comparison &c,ZydisMnemonic branch,bool inverse) {
    const bool swapped=c.left.literal;
    const auto &x=swapped ? c.right : c.left;
    const auto &limit=swapped ? c.left : c.right;
    if (!limit.literal || !x.division || x.division->step!=Division::ModularProduct ||
        x.width!=limit.width) return {};
    const bool lt=branch==ZYDIS_MNEMONIC_JB || branch==ZYDIS_MNEMONIC_JNB;
    if (!lt && branch!=ZYDIS_MNEMONIC_JBE && branch!=ZYDIS_MNEMONIC_JNBE) return {};
    const bool strict=lt!=swapped;
    if (strict && !limit.maximum) return {};
    const auto &p=*x.division;
    const auto proof=remainder_class(x.width,p.multiplier,p.maximum,p.shift,limit.maximum-strict);
    if (!proof) return {};
    const bool negate=(branch==ZYDIS_MNEMONIC_JNB || branch==ZYDIS_MNEMONIC_JNBE)^swapped^inverse;
    return cast(x.width,p.dividend,proof->signed_input)+" % "+std::to_string(proof->divisor)+
        (negate ? " != " : " == ")+(proof->negative ? "-" : "")+std::to_string(proof->residue);
}
std::optional<std::string> condition(const Comparison &c, ZydisMnemonic branch,bool raw_operands=false,
                                     bool inverse=false) {
    if (c.difference && (branch==ZYDIS_MNEMONIC_JS || branch==ZYDIS_MNEMONIC_JNS))
        return condition({*c.difference,{},true,true},branch,raw_operands,inverse);
    if (c.sum && (branch==ZYDIS_MNEMONIC_JB || branch==ZYDIS_MNEMONIC_JNB))
        return condition({c.left,c.right,false},branch,raw_operands,inverse);
    if (c.result_flags && branch!=ZYDIS_MNEMONIC_JZ && branch!=ZYDIS_MNEMONIC_JNZ &&
        branch!=ZYDIS_MNEMONIC_JS && branch!=ZYDIS_MNEMONIC_JNS) return {};
    if (!c.test && !c.sum && !raw_operands && (c.left.division || c.right.division))
        if (auto pred=remainder_condition(c,branch,inverse)) return pred;
    // SF alone gives the sign of a subtraction, not signed ordering when
    // overflow is possible. Subtracting the literal zero cannot overflow.
    auto rel = relation(c.test || (c.right.literal && !c.right.maximum), branch);
    if (!rel.op)
        return {};
    auto left = c.left.text, right = c.right.text;
    // A copy or MOVZX of a named byte retains its storage pattern.
    // The immediate still has the width of CMP, which can be wider.
    if (c.id && (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ)) {
        const auto a=c.left.byte,b=c.right.byte;
        if (c.left.maximum<=UINT8_MAX && c.right.literal && raw_byte_equality(a,c.right.maximum)) {
            left="bits8("+left+")";
            right="0x"+hex_rva(c.right.maximum);
        } else if (!c.left.literal && !c.right.literal && c.left.maximum<=UINT8_MAX &&
                   c.right.maximum<=UINT8_MAX && (a!=b || a==ByteStorage::Boolean)) {
            // Mixed declarations can promote the very same stored 0xff
            // to -1 on one side and 255 on the other. Keep both reads.
            left="bits8("+left+")";
            right="bits8("+right+")";
        }
    }
    const bool masked=c.test && !c.result_flags && left!=right;
    if (c.test) {
        if (masked && !rel.signed_operands)
            left = "(" + left + " & " + right + ")";
        // TEST clears CF and OF. Unsigned comparisons against zero implement
        // JB/JAE/JBE/JA even when the tested operands differ.
        right = "0";
        if (branch==ZYDIS_MNEMONIC_JBE) rel=relation(true,ZYDIS_MNEMONIC_JZ);
        if (branch==ZYDIS_MNEMONIC_JNBE) rel=relation(true,ZYDIS_MNEMONIC_JNZ);
    }
    if (rel.signed_operands) {
        left = masked ? cast(c.left.width,low_term(c.left,c.left.width,BitAnd)+" & "+
                                           low_term(c.right,c.left.width,BitAnd),true) : signed_term(c.left);
        if (!masked && (c.test || (c.right.literal && !c.right.maximum)) &&
            c.left.division && c.left.division->step==Division::SignExtended)
            left=c.left.division->dividend;
        if (!c.test) {
            const auto mask=width_mask(c.left.width);
            const auto n=c.right.maximum;
            if (raw_operands && c.right.literal) right=n<=mask/2 ? number(n) : "-"+number(mask-n+1);
            else if (c.right.literal && n<=mask/2 && n<1000) right=std::to_string(n);
            else if (c.right.literal && n>mask/2 && mask-n<999) right="-"+std::to_string(mask-n+1);
            else right=signed_term(c.right);
        }
    } else if (branch==ZYDIS_MNEMONIC_JB || branch==ZYDIS_MNEMONIC_JNB ||
               (!c.test && (branch==ZYDIS_MNEMONIC_JBE || branch==ZYDIS_MNEMONIC_JNBE))) {
        auto typed=[&](std::string &text,const Value &v) {
            if (raw_operands || (v.width==64 && v.maximum>INT32_MAX)) {
                auto prefix="u"+std::to_string(v.width)+"(";
                if (!text.starts_with(prefix)) text=prefix+text+")";
            }
        };
        typed(left,c.left);
        if (!c.test) {
            if (raw_operands && c.right.literal) right=number(c.right.maximum);
            else typed(right,c.right);
        }
    }
    return left + (inverse ? rel.inverse : rel.op) + right;
}

std::optional<std::string> extremum(const Comparison &cmp,ZydisMnemonic branch,const std::string &yes,
                                    const std::string &no,bool registers=false) {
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
                return registers || signed_order || bits==64 ? cast(bits,low_term(v,bits,0),signed_order) : expression(v);
            };
            auto expr=std::string(less==forward ? "min(" : "max(")+argument(cmp.left)+", "+argument(cmp.right)+")";
            // A signed comparison still selects the original register bits.
            return signed_order && !registers ? cast(bits,expr) : expr;
        }
    }
    return {};
}
std::optional<std::string> select_value(const Comparison &cmp,ZydisMnemonic branch,const std::string &predicate,
                                        const std::string &yes,const std::string &no,bool prior_load=false,
                                        bool *zero_arm=nullptr) {
    if (yes==no) return yes;
    if (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ) {
        const Value *tested=nullptr;
        if (cmp.difference) tested=&*cmp.difference;
        else if (cmp.test && (cmp.result_flags || cmp.left.text==cmp.right.text)) tested=&cmp.left;
        else if (!cmp.test && cmp.right.text=="0") tested=&cmp.left;
        else if (!cmp.test && cmp.left.text=="0") tested=&cmp.right;
        const auto &nonzero=branch==ZYDIS_MNEMONIC_JNZ ? yes : no;
        // The GNU conditional evaluates a compound value once and keeps the
        // fallback lazy. A narrower flag test cannot stand for the full value.
        const auto &fallback=branch==ZYDIS_MNEMONIC_JNZ ? no : yes;
        if (tested && tested->text==fallback && (!prior_load || nonzero.find("@read@")==nonzero.npos)) {
            if (zero_arm) *zero_arm=true;
            return branch==ZYDIS_MNEMONIC_JNZ ? "("+predicate+" ? "+nonzero+" : 0)" :
                                                 "("+predicate+" ? 0 : "+nonzero+")";
        }
        if (tested && tested->precedence!=Atom && tested->text==nonzero &&
            (!prior_load || fallback.find("@read@")==fallback.npos))
            return "("+nonzero+" ?: "+fallback+")";
    }
    if (auto selected=extremum(cmp,branch,yes,no)) return selected;
    // CMOV selects a register value after the load already took place. A
    // ternary with the only copy of that load in a lazy arm changes its effect.
    if (prior_load && (yes.find("@read@")!=yes.npos || no.find("@read@")!=no.npos)) return {};
    return "("+predicate+" ? "+yes+" : "+no+")";
}
} // namespace

std::optional<std::string> register_extremum(ZydisMnemonic branch,unsigned bits,std::string left,std::string right,
                                             const std::string &yes,const std::string &no) {
    return extremum({{std::move(left),bits},{std::move(right),bits},false},branch,yes,no,true);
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

namespace {
// Keep a quotient available to the remainder proof through register
// copies and modular products. For this step, maximum is the
// positive divisor and multiplier is the coefficient of trunc(x / d).
const Division *multiple(const Value &v) {
    return v.division && ((v.width==32 && v.division->step==Division::SignedMultiple) ||
        (v.width>=32 && v.division->step==Division::UnsignedMultiple)) ? &*v.division : nullptr;
}
std::optional<Division> linear_multiple(const Value *a,const Value *b,unsigned scale) {
    const auto *x=a ? multiple(*a) : nullptr, *y=b ? multiple(*b) : nullptr;
    if ((a && !x) || (b && !y) || (!x && !y)) return {};
    if (x && y && (x->step!=y->step || x->maximum!=y->maximum || x->dividend!=y->dividend)) return {};
    auto r=x ? *x : *y;
    r.multiplier=static_cast<std::uint32_t>((x ? x->multiplier : 0)+(y ? y->multiplier*scale : 0));
    return r;
}

// Track exact multiples at one machine width. Equality is between value
// expressions (including individual load IDs), never between register names.
Division scaled_input(const Value &v,unsigned width,std::uint64_t factor) {
    if (v.division && v.division->step==Division::ScaledInput && v.division->shift==width)
        return {Division::ScaledInput,width,v.division->dividend,0,(factor*v.division->multiplier)&width_mask(width)};
    return {Division::ScaledInput,width,low_term(v,width,Product),0,factor};
}
std::optional<Value> address(const State &s, const FunctionOp &op, bool load = false, unsigned operand_index = 1,
                             std::uint32_t ip=0) {
    const auto &mem = op.ops[operand_index].mem;
    const auto width = load ? unsigned(op.ins.address_width) : std::min<unsigned>(op.ins.address_width, op.ops[0].size);
    // Keep a reference to the table, never substitute a value read from a
    // writable or relocated page. Narrow LEAs need different wrap semantics.
    if (mem.base==ZYDIS_REGISTER_RIP && s.image && width==64 && mem.index==ZYDIS_REGISTER_NONE) {
        const auto target=xref::static_address(*s.image,ip,op.ins,op.ops[operand_index]);
        if (!target || s.image->at(*target).size()<(load ? op.ops[operand_index].size/8u : 1u)) return {};
        auto base=s.image->data_operand(*target);
        if (load || base.starts_with('&')) return Value{std::move(base),64};
        // Give image + offset its real precedence when an address feeds
        // multiplication, subtraction or a shift, not only a subscript.
        return Value{"("+base+")",64,std::move(base),64,Sum,UINT64_MAX,true};
    }
    std::string expr;
    std::uint64_t maximum=0;
    std::optional<Division> scaled;
    const bool shared=mem.base!=ZYDIS_REGISTER_NONE && mem.base==mem.index;
    auto d=mem.disp.value;
    if (mem.base != ZYDIS_REGISTER_NONE) {
        const auto base = load && s.sysv && mem.base==ZYDIS_REGISTER_RSP ? Value{"rsp",64} : read_reg(s, mem.base);
        if (!base)
            return {};
        if (base->literal && (shared || mem.index==ZYDIS_REGISTER_NONE))
            return literal_value(width,base->maximum*(shared ? 1+mem.scale : 1)+std::uint64_t(d));
        if (shared) {
            expr=low_term(*base,width,Product)+" * "+std::to_string(1+mem.scale);
            maximum=upper_product(base->maximum,1+mem.scale);
        } else {
            expr=load && mem.index==ZYDIS_REGISTER_NONE && !mem.disp.value ? base->text : low_term(*base,width,Sum);
            maximum=base->maximum;
        }
        if (!load && width>=32 && mem.index!=ZYDIS_REGISTER_NONE)
            scaled=scaled_input(*base,width,shared ? 1+mem.scale : 1);
    }
    if (!shared && mem.index != ZYDIS_REGISTER_NONE) {
        const auto idx = read_reg(s, mem.index);
        if (!idx)
            return {};
        // Masks and edge conditions can fix an otherwise symbolic
        // index here. Keep the original branch and all observable reads.
        if (!idx->literal && width==64 && s.address_facts && !op.index_checked) {
            auto &code=*s.address_facts;
            const auto it=code.ops.find(ip);
            if (it!=code.ops.end() && &it->second==&op) resolve_index(*s.image,code,it);
        }
        const auto offset=std::bit_cast<std::int64_t>(idx->maximum*mem.scale+std::uint64_t(d));
        if (idx->literal && expr.empty()) return literal_value(width,std::uint64_t(offset));
        const bool fixed=!idx->literal && s.address_facts && op.fixed_index;
        if (width==64 && (fixed || (idx->literal && offset>=INT32_MIN && offset<=INT32_MAX))) {
            d=fixed ? op.index_displacement : offset;
            scaled.reset();
        } else {
            if (!expr.empty()) expr += " + ";
            expr += low_term(*idx,width,mem.scale>1 ? Product : Sum);
            if (mem.scale > 1) expr += " * " + std::to_string(mem.scale);
            maximum=upper_sum(maximum,upper_product(idx->maximum,mem.scale));
            if (scaled) {
                auto other=scaled_input(*idx,width,mem.scale);
                if (other.dividend!=scaled->dividend) scaled.reset();
                else scaled->multiplier=(scaled->multiplier+other.multiplier)&width_mask(width);
            }
        }
    }
    if (scaled && scaled->multiplier>1 && scaled->multiplier<=INT32_MAX) {
        auto compact=scaled->dividend+" * "+std::to_string(scaled->multiplier);
        if (compact.size()<expr.size()) expr=std::move(compact);
    }
    if (d && !expr.empty()) {
        const auto magnitude = d < 0 ? 0 - static_cast<std::uint64_t>(d) : static_cast<std::uint64_t>(d);
        expr += (d < 0 ? " - " : " + ") + std::to_string(magnitude);
    } else if (expr.empty()) {
        expr = std::to_string(d);
    }
    // A memory subscript already uses a 64-bit machine address. Address-size
    // overrides still need an explicit wrap before adding the segment base.
    if (load && width == 64)
        return Value{expr, width};
    maximum=d<0 ? UINT64_MAX : upper_sum(maximum,static_cast<std::uint64_t>(d));
    auto result=modular(width,std::move(expr),shared && !d ? Product : Sum,maximum);
    if (!d && scaled) result.division=std::move(scaled);
    if (!load && width==32 && !d) {
        // A dword LEA observes only the low halves of its GPRs.
        auto input=[&](ZydisRegister reg)->const Value * {
            const auto id=slot(reg);
            return id ? &s.regs[*id] : nullptr;
        };
        const auto *base=input(mem.base), *index=input(mem.index);
        if ((!base && mem.base!=ZYDIS_REGISTER_NONE) || (!index && mem.index!=ZYDIS_REGISTER_NONE))
            return result;
        if (auto q=linear_multiple(base,index,mem.scale))
            result.division=std::move(q);
    }
    return result;
}

// Both factors must fit half a register so the product is exact.
std::optional<Division> wide_product(const Value &x,const Value &multiplier,unsigned width) {
    const auto bits=width/2;
    if (!multiplier.literal || !multiplier.maximum) return {};
    if (width==64 && x.division && x.division->step==Division::SignExtended) {
        // A sign-extended input has |x| <= 2^31. Only accept actual 64-bit
        // constants +/-m, 0 < m < 2^31, so |x*m| < 2^62. A zero-extended
        // dword with its top bit set is NOT a negative multiplier.
        const bool negative=multiplier.maximum>INT64_MAX;
        const auto m=negative ? UINT64_MAX-multiplier.maximum+1 : multiplier.maximum;
        if (m<=INT32_MAX)
            return Division{Division::SignedProduct,0,x.division->dividend,UINT64_C(1)<<31,m,negative};
    }
    if (multiplier.maximum>width_mask(bits) || x.maximum>width_mask(bits)) {
        if ((multiplier.maximum&1) && !x.literal)
            return Division{Division::ModularProduct,0,low_term(x,width,0),0,multiplier.maximum};
        return {};
    }
    if (bits==32 && x.division && x.division->step==Division::UnsignedPre)
        return Division{Division::UnsignedProduct,x.division->shift,x.division->dividend,
                        x.maximum,multiplier.maximum};
    return Division{Division::UnsignedProduct,0,cast(bits,low_term(x,bits,0)),x.maximum,multiplier.maximum};
}
std::optional<Value> quotient(const Division &v,unsigned width,unsigned shift,bool reverse=false) {
    if (v.step==Division::SignedHigh) {
        const auto d=signed_high_divisor(v.multiplier,shift,v.negative);
        if (!d) return {};
        const bool neg=v.negative!=reverse;
        auto result=modular(width,v.dividend+(neg ? " / -" : " / ")+std::to_string(*d),Quotient);
        result.division=Division{Division::SignedMultiple,0,v.dividend,*d,neg ? UINT32_MAX : 1u};
        return result;
    }
    const bool average=v.step==Division::UnsignedAverage;
    const auto divisor=unsigned_divisor(v.multiplier,shift,v.maximum,average);
    if (!divisor) return {};
    // floor(floor(x/2^p)/d) = floor(x/(d*2^p)). The reduced input
    // bound above also proves that d*2^p still fits the original type.
    const auto d=std::uint64_t(*divisor)<<v.shift;
    auto expr=v.dividend+" / "+std::to_string(d);
    // Retain the widened type before subsequent wide shifts and products.
    Value q{cast(width,expr),width,std::move(expr),average ? 32u : width/2,Quotient,v.maximum/(*divisor),true};
    if (width==64 || average)
        q.division=Division{Division::UnsignedMultiple,0,v.dividend,d,1};
    return q;
}

Value predicate_value(std::string expression,unsigned width,unsigned available,Predicate form) {
    Value value{"("+expression+")",width,std::move(expression),0,Atom,1};
    value.exact=form!=Predicate::Comparison;
    value.available=available;
    value.predicate=form;
    return value;
}

// Truth tables over the three possible outcomes of a single integer
// CMP. A mixed signed/unsigned ordering cannot share this domain.
unsigned outcomes(ZydisMnemonic cc) {
    switch (cc) {
    case ZYDIS_MNEMONIC_JB:case ZYDIS_MNEMONIC_JL:return 1;
    case ZYDIS_MNEMONIC_JZ:return 2;
    case ZYDIS_MNEMONIC_JBE:case ZYDIS_MNEMONIC_JLE:return 3;
    case ZYDIS_MNEMONIC_JNBE:case ZYDIS_MNEMONIC_JNLE:return 4;
    case ZYDIS_MNEMONIC_JNZ:return 5;
    case ZYDIS_MNEMONIC_JNB:case ZYDIS_MNEMONIC_JNL:return 6;
    default:return 0;
    }
}
std::optional<Value> paired_test(const Comparison &c,ZydisMnemonic a,ZydisMnemonic b,
                                 ZydisMnemonic op,unsigned width) {
    const auto x=outcomes(a),y=outcomes(b);
    if (!x || !y || !c.id || width<32 || c.left.width!=c.right.width) return {};
    const auto ordered=[](unsigned mask){return mask!=2 && mask!=5;};
    const bool sa=relation(false,a).signed_operands,sb=relation(false,b).signed_operands;
    if (ordered(x) && ordered(y) && sa!=sb) return {};
    const bool sign=sa || sb;
    if (op==ZYDIS_MNEMONIC_SUB) {
        if (!ordered(x) || !ordered(y) || ((x^y)&5)!=5) return {};
        if (x==(y^7)) {
            if (auto pred=condition(c,a)) return Value{cast(width,*pred+" ? 1 : -1"),width};
            return {};
        }
        const auto arg=[&](const Value &v) {
            return sign ? signed_term(v) : cast(v.width,low_term(v,v.width,0));
        };
        const bool reverse=x&1;
        return Value{cast(width,arg(reverse ? c.right : c.left)+" <=> "+arg(reverse ? c.left : c.right)),width};
    }
    const auto mask=op==ZYDIS_MNEMONIC_AND ? x&y : op==ZYDIS_MNEMONIC_OR ? x|y : x^y;
    // Keep both reads represented if the result is independent of them.
    if (!mask || mask==7) return {};
    constexpr ZydisMnemonic cc[][7]={
        {ZYDIS_MNEMONIC_INVALID,ZYDIS_MNEMONIC_JB,ZYDIS_MNEMONIC_JZ,ZYDIS_MNEMONIC_JBE,
         ZYDIS_MNEMONIC_JNBE,ZYDIS_MNEMONIC_JNZ,ZYDIS_MNEMONIC_JNB},
        {ZYDIS_MNEMONIC_INVALID,ZYDIS_MNEMONIC_JL,ZYDIS_MNEMONIC_JZ,ZYDIS_MNEMONIC_JLE,
         ZYDIS_MNEMONIC_JNLE,ZYDIS_MNEMONIC_JNZ,ZYDIS_MNEMONIC_JNL}};
    if (auto pred=condition(c,cc[sign][mask]))
        return predicate_value(*pred,width,64,Predicate::Comparison);
    return {};
}

// A shared SETcc tail can test a different constant in each predecessor.
// Resolve the flag before merging, without erasing an actual memory read
// merely because its upper bound happens to be zero.
std::optional<Value> constant_set(const Comparison &c,ZydisMnemonic cc,unsigned available) {
    if (c.result_flags || c.difference || c.sum || c.left.width!=c.right.width ||
        (cc!=ZYDIS_MNEMONIC_JZ && cc!=ZYDIS_MNEMONIC_JNZ)) return {};
    const auto known=[](const Value &v) { return v.literal || (!v.maximum && v.text=="0"); };
    if (!known(c.left) || !known(c.right)) return {};
    const bool z=c.test ? !(c.left.maximum&c.right.maximum) : c.left.maximum==c.right.maximum;
    const unsigned n=z==(cc==ZYDIS_MNEMONIC_JZ);
    return Value{std::to_string(n),8,{},0,Atom,n,false,available,true};
}

// Compilers often combine two SETcc results in full registers and zero
// extend just the final byte. AND needs only one clean input to clear every
// upper bit. OR and XOR need two. Keep any load eager in the printed form.
std::optional<Value> combine_predicates(const FunctionOp &op,const State &s) {
    const auto width=op.ops[0].size;
    if (op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(op.ops[0].reg.value) ||
        high_byte(op.ops[1].reg.value)) return {};
    const auto lhs=slot(op.ops[0].reg.value), rhs=slot(op.ops[1].reg.value);
    if (!lhs || !rhs) return {};
    const auto &a=s.regs[*lhs], &b=s.regs[*rhs];
    if (a.predicate==Predicate::None || b.predicate==Predicate::None) return {};
    const auto m=op.ins.mnemonic;
    const bool complete=m==ZYDIS_MNEMONIC_AND ? a.available>=width || b.available>=width :
                                                a.available>=width && b.available>=width;
    // Partial-register writes merge with existing bits in write_reg.
    if (!complete && width<32) return {};
    const bool lazy=s.reads.empty() && m!=ZYDIS_MNEMONIC_XOR;
    const auto form=!lazy ? Predicate::Bitwise : m==ZYDIS_MNEMONIC_AND ? Predicate::And : Predicate::Or;
    const char *symbol=m==ZYDIS_MNEMONIC_AND ? (lazy ? " && " : " & ") :
                       m==ZYDIS_MNEMONIC_OR ? (lazy ? " || " : " | ") : " ^ ";
    auto term=[&](const Value &v) -> const std::string & {
        if (lazy && (v.predicate==Predicate::Comparison || v.predicate==form))
            return v.low_expression;
        return v.text;
    };
    return predicate_value(term(a)+symbol+term(b),width,complete ? 64u : 8u,form);
}

// Recover the byte interpretation only as a unit. Correcting MOVZX on
// its own can expose a wrong signed guard (and an unexecuted load).
//   [constant] CMP [constant] JA tail; load; tail: [POP RBP;] RET
//   CMP JA taken; load; RET; [padding]; taken: constant; RET
// A constant is a full MOV EAX,imm32; it preserves both CF and ZF.
bool guarded_byte_return(const FunctionCode &code,const Image &image,const Project &types,
                         const LeafFrame &frame,std::uint32_t entry) {
    const bool split=frame.count==6;
    if ((!split && frame.count!=5) || frame.early_restore || (split && frame.restore) ||
        !code.has_targets || code.inferred || code.fragment || code.windowed || code.back_edge ||
        code.overlap || !code.bound || *code.bound<=entry || !code.jumps.empty() ||
        !code.switches.empty() || !code.field_casts.empty() || types.mixed_read_names()) return false;
    // Avoid an ambiguous cast spelling; keep the established local
    // allocator for parameter names such as v1.
    const auto arg=types.parameter(entry,0);
    if (arg.bits!=64 || arg.reference || arg.name.empty() || arg.name=="u8" ||
        !types.parameter(entry,1).name.empty()) return false;
    const auto home=image.function_home(entry);
    if (!home || home->first!=entry || home->second!=*code.bound ||
        !image.contiguous_code(entry,*code.bound-entry)) return false;

    std::array<const FunctionOp *,6> body{};
    std::size_t n=0;
    auto next=std::uint64_t{entry};
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (op.non_branch_entry || op.no_return || ins.address_width!=64 ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        if (ip!=next) {
            // Discovery omits unreachable alignment after the first RET.
            // Prove a single padding instruction, not an arbitrary gap.
            if (!split || n!=4 || ip<next || ip-next>ZYDIS_MAX_INSTRUCTION_LENGTH) return false;
            ZydisDecodedInstruction pad;
            if (!intel_decoder().read(image.at(static_cast<std::uint32_t>(next),true),pad,nullptr) ||
                pad.mnemonic!=ZYDIS_MNEMONIC_NOP || pad.raw.prefix_count || pad.length!=ip-next) return false;
        }
        next=std::uint64_t{ip}+ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (n>=frame.count || ins.raw.prefix_count) return false;
        body[n++]=&op;
    }
    if (n!=frame.count || next!=*code.bound) return false;

    auto *cmp=body[0], *constant=body[split ? 4 : 1];
    if (!split && cmp->ins.mnemonic==ZYDIS_MNEMONIC_MOV) std::swap(cmp,constant);
    const auto &jump=*body[split ? 1 : 2], &load=*body[split ? 2 : 3];
    const auto *target=split ? constant : (frame.restore ? frame.restore : body[n-1]);
    if (jump.ins.mnemonic!=ZYDIS_MNEMONIC_JNBE || !jump.direct || jump.destination!=target ||
        target->incoming!=1) return false;
    for (const auto &[ip,op]:code.ops)
        if (op.incoming && (&op!=target || ip!=*jump.direct)) return false;
    const auto ret=[](const FunctionOp *op) {
        return op->ins.mnemonic==ZYDIS_MNEMONIC_RET && op->ins.length==1 &&
               !op->ins.operand_count_visible && op->ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
    };
    const auto eax=[](const FunctionOp &op) {
        return op.ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
               op.ops[0].reg.value==ZYDIS_REGISTER_EAX;
    };
    if (!ret(body[n-1]) || (split && !ret(body[3])) ||
        constant->ins.mnemonic!=ZYDIS_MNEMONIC_MOV || !eax(*constant) ||
        constant->ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || constant->ops[1].size!=32 ||
        cmp->ins.mnemonic!=ZYDIS_MNEMONIC_CMP || cmp->ins.operand_count_visible!=2 ||
        cmp->ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || cmp->ops[1].size!=8 || !eax(load)) return false;

    // Two distinct named fields, respectively read once before and once
    // strictly below the guard. No intervening operation redefines arg1.
    const auto base=image.sysv_abi() ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RCX;
    const auto member=[&](const FunctionOp &op,unsigned i,unsigned width) {
        const auto &v=op.ops[i];
        return op.names && !op.names->floating_bits && op.names->field.starts_with(arg.name) &&
               std::string_view(op.names->field).substr(arg.name.size()).starts_with("->") &&
               v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==width && v.actions==ZYDIS_OPERAND_ACTION_READ &&
               v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.base==base && v.mem.index==ZYDIS_REGISTER_NONE &&
               v.mem.segment==ZYDIS_REGISTER_DS && v.mem.disp.value>=0;
    };
    if (!member(*cmp,0,8) ||
        !((load.ins.mnemonic==ZYDIS_MNEMONIC_MOVZX && member(load,1,8)) ||
          (load.ins.mnemonic==ZYDIS_MNEMONIC_MOV && member(load,1,32)))) return false;
    const auto g=cmp->ops[0].mem.disp.value, h=load.ops[1].mem.disp.value;
    return g<h || g-h>=load.ops[1].size/8;
}

std::optional<Value> read_value(State &s,const FunctionOp &op,unsigned index,unsigned width,std::uint32_t ip) {
    const auto &v=op.ops[index];
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) return operand(s,v,width);
    if (s.fixed_stack.second) return {}; // No third or repeated observation in this projection.
    if (auto arg=operand(s,v,width)) {
        ++s.stack_reads;
        if (s.dead_stack_read) {
            const auto offset=v.mem.disp.value;
            s.reads.push_back({ip,s.reads.empty() ? "mem32[entry_rsp + "+std::to_string(offset)+"]" :
                                                   "arg"+std::to_string(offset/8)});
        } else if (s.fixed_stack.enabled && s.fixed_stack.read(s.entry,ip,index,v)) {
            if (!s.reads.empty()) return {};
            const auto &first=*s.fixed_stack.first;
            const auto &second=*s.fixed_stack.second;
            const auto raw=[](const FixedStackRead &r,bool typed) {
                return "mem"+std::to_string(r.bits)+(typed ? "[entry_rsp + " : "[rsp + ")+
                       std::to_string(r.offset)+"]";
            };
            const bool typed=s.fixed_stack.types!=nullptr;
            s.reads.push_back({first.ip,raw(first,typed)});
            s.reads.push_back({second.ip,typed ? "arg"+std::to_string(second.offset/8) : raw(second,false)});
            s.eager_reads=1;
            // Use the usual narrowing/name rules on the sole returned read,
            // but its identity is now the actual second observation.
            return operand(s,v,width,std::size_t{1});
        }
        return arg;
    }
    if (s.reads.size()>=8 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64) ||
        v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS) return {};
    // Here RSP is still the entry value. The typed physical sequence
    // excludes XMM arguments. Its seventh integer/pointer starts at
    // RSP+8. Keep the read marker, including for repeated slot loads.
    const auto offset=v.mem.disp.value;
    if (s.sysv_inputs && op.ins.address_width==64 && v.mem.base==ZYDIS_REGISTER_RSP &&
        v.mem.segment==ZYDIS_REGISTER_SS && v.mem.index==ZYDIS_REGISTER_NONE &&
        v.actions==ZYDIS_OPERAND_ACTION_READ && offset>=8 && offset<=64*8 && offset%8==0) {
        const auto arg=6u+static_cast<unsigned>(offset/8);
        if (s.sysv_inputs->parameter(s.entry,arg-1).bits==v.size) {
            auto token=read_marker(s.reads.size());
            s.reads.push_back({ip,"arg"+std::to_string(arg)});
            Value value{std::move(token),v.size};
            if (s.shift_names) value.mark_input(v.size);
            return value;
        }
    }
    auto addr=address(s,op,true,index,ip);
    if (!addr || addr->text.size()>200) return {};
    auto token=read_marker(s.reads.size());
    s.reads.push_back({ip,"mem"+std::to_string(v.size)+"["+addr->text+"]"});
    // Keep the exact read marker. Only the first is bound eagerly;
    // the second remains inside the lazy arm through name substitution.
    if (s.guarded_bytes && v.size==8) token=cast(8,token);
    Value value{std::move(token),v.size};
    if (s.shift_names && op.names && !op.names->field.empty()) value.mark_input(v.size);
    if (op.names && v.size==8) value.byte=op.names->byte;
    return value;
}

// Materialize only the prefix belonging to this guard. Reads inherited
// from its parent keep their identities until that parent is emitted.
bool bind_prefix(const State &s,std::size_t first,std::size_t count,std::vector<NativeLine> &rows) {
    if (first==count) return true;
    // Project::name_values will rewrite argN after the reads are bound.
    // Only mixed signatures need a pre-projection mask. Keep the full
    // contiguous list for explicit and automatic integer signatures.
    const auto mixed=s.input_names ? s.input_names->mixed_read_names() : std::nullopt;
    // An unrepresented name cannot collide: never allocate past the mask.
    if (mixed && count>static_cast<unsigned>(std::popcount(~*mixed))) return false;
    std::vector<std::string_view> reserved;
    if (!mixed && s.input_names) {
        for (unsigned i=0;;++i) {
            const auto name=s.input_names->parameter(s.entry,i).name;
            if (name.empty()) break;
            if (name.starts_with('v')) reserved.push_back(name);
        }
    }
    // Use the absolute read ordinal: a guarded body can be materialized
    // before the prefix that dominates it.
    const auto local=[&](std::size_t index) {
        if (mixed) {
            auto available=~*mixed;
            for (std::size_t i=0;i<index;++i) available&=available-1;
            return "v"+std::to_string(std::countr_zero(available)+1);
        }
        if (reserved.empty()) return "v"+std::to_string(index+1);
        for (unsigned n=1;;++n) {
            auto name="v"+std::to_string(n);
            if (std::find(reserved.begin(),reserved.end(),name)!=reserved.end()) continue;
            if (!index) return name;
            --index;
        }
    };
    rows.insert(rows.begin(),count-first,NativeLine{});
    for (auto i=first;i<count;++i)
        rows[i-first]={s.reads[i].rva,local(i)+" = "+s.reads[i].text};
    for (auto i=first;i<count;++i) {
        const auto key=read_marker(i);
        const auto name=local(i);
        bool used=false;
        for (auto j=i-first+1;j<rows.size();++j) {
            auto &text=rows[j].text;
            for (auto p=text.find(key);p!=text.npos;p=text.find(key,p+name.size())) {
                text.replace(p,key.size(),name);
                used=true;
            }
        }
        if (!used && !(i==0 && (s.dead_stack_read || s.fixed_stack.second))) return false;
    }
    return true;
}
std::optional<std::string> finish_reads(State &s,std::string result,std::uint32_t ip,
                                        std::vector<NativeLine> *fields) {
    auto count=s.reads.size();
    // Expand the rightmost load first. A pointer used as a later address
    // will expose its own marker only after expanding that dereference.
    auto prefix=std::max(s.bound_reads,s.eager_reads);
    while (count>prefix) {
        const auto key=read_marker(count-1);
        const auto pos=result.find(key);
        if (pos==result.npos) return {};
        if (pos!=result.rfind(key)) break;
        // An earlier read used on the right of this one must be bound
        // first. Keep the shortest such prefix in instruction order.
        for (auto i=prefix;i<count-1;++i)
            if (result.find(read_marker(i),pos+key.size())!=result.npos) prefix=i+1;
        result.replace(pos,key.size(),s.reads[--count].text);
        if (result.size()>400) return {};
    }
    if (count==s.bound_reads) return result;
    if (!fields) return {};

    // A shared pointer, a reordered operand or a read dominating a branch
    // needs an explicit, addressable local. Never discard an unused read.
    std::vector<NativeLine> rows;
    rows.push_back({count<s.reads.size() ? s.reads[count].rva : ip,"return "+result});
    if (!bind_prefix(s,s.bound_reads,count,rows)) return {};
    result=rows.back().text.substr(7);
    *fields=std::move(rows);
    return result;
}

// GCC can encode a reciprocal larger than INT32_MAX as a negative
// multiplier, then add the dividend to the high dword. With B = 2^32,
// floor(-x*m/B) + x = floor(x*(B-m)/B). This fits int32 for the whole
// input range. A later SAR composes with the floor before rounding.
std::optional<Division> adjusted_high(const Value &high,const Value &input) {
    if (!high.division || high.division->step!=Division::SignedHigh ||
        !high.division->negative || high.division->shift!=32 ||
        high.division->multiplier>INT32_MAX || high.division->dividend!=signed_term(input)) return {};
    auto d=*high.division;
    d.negative=false;
    d.multiplier=(UINT64_C(1)<<32)-d.multiplier;
    return d;
}
Value sign_mask(const Value &v) {
    const auto term=signed_term(v);
    auto result=modular(v.width,term+" >> "+std::to_string(v.width-1),Shift);
    result.division=Division{Division::SignMask,v.width-1,term};
    return result;
}
// Lower both implicit results together. An unknown high word, zero or
// signed -1 can fault and must keep the original divide visible. IDIV
// needs an adjacent matching CDQ/CQO, DIV a proved zero high word.
bool constant_division(State &s,const FunctionOp &op,unsigned extension=0) {
    const auto &ins=op.ins;
    const bool sign=ins.mnemonic==ZYDIS_MNEMONIC_IDIV;
    const auto bits=ins.operand_width;
    if ((!sign && ins.mnemonic!=ZYDIS_MNEMONIC_DIV) || (bits!=32 && bits!=64) ||
        (sign ? extension!=bits : extension!=0) || ins.operand_count_visible!=1 ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].size!=bits ||
        (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK)) ||
        slot(op.ops[0].reg.value)==2 || s.call) return false;
    const auto x=read_reg(s,bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX);
    const auto divisor=read_reg(s,op.ops[0].reg.value);
    if (!x || !divisor || !divisor->literal) return false;
    const auto proof=safe_divisor(bits,divisor->maximum,sign);
    if (!proof) return false;
    if (!sign) {
        const auto hi=read_reg(s,bits==32 ? ZYDIS_REGISTER_EDX : ZYDIS_REGISTER_RDX);
        if (!hi || hi->maximum) return false;
    }
    const auto arg=sign ? signed_term(*x) : cast(bits,low_term(*x,bits,0));
    const auto [magnitude,negative]=*proof;
    const auto d=(negative ? "-" : "")+std::to_string(magnitude);
    if (arg.size()+d.size()>220) return false;
    const auto result=[&](bool rem) {
        auto expr=arg+(rem ? " % " : " / ")+d;
        if (sign) return modular(bits,std::move(expr),Quotient);
        const auto bound=rem ? magnitude-1 : width_mask(bits)/magnitude;
        return Value{cast(bits,expr),bits,std::move(expr),bits,Quotient,bound,true};
    };
    s.regs[0]=result(false);
    s.regs[2]=result(true);
    s.cmp.reset();
    return true;
}

// CDQ also occurs outside division and destroys the previous pointer in
// RDX. Accept it here only with a matching, already proved high product.
bool division_cdq(State &s) {
    const auto source=read_reg(s,ZYDIS_REGISTER_EAX);
    if (!source) return false;
    auto sign=sign_mask(*source);
    for (const auto &v:s.regs) {
        if (&v==&s.regs[2] || !v.division) continue;
        const auto &high=*v.division;
        if (high.step!=Division::SignedHigh || high.negative || high.dividend!=sign.division->dividend ||
            !signed_high_divisor(high.multiplier,high.shift,false)) continue;
        s.regs[2]=std::move(sign);
        return true;
    }
    return false;
}
Value sign_extend(const Value &v,unsigned width) {
    if (v.literal) {
        const auto sign=UINT64_C(1)<<(v.width-1);
        return literal_value(width,(v.maximum^sign)-sign);
    }
    auto input=signed_term(v);
    Value result{cast(width,input),width};
    // Reading EAX after MOVSXD sees the original dword. Keep the signed
    // extension for address arithmetic or any other full-width use.
    if (width==64 && v.width==32) {
        result.low_expression=low_term(v,32,0);
        result.low_width=32;
        result.precedence=v.low_width>=32 ? v.precedence : Atom;
    }
    if (width>=32 && width>v.width)
        result.division=Division{Division::SignExtended,0,std::move(input)};
    return result;
}
std::optional<Value> compute(const FunctionOp &op, State &s,std::uint32_t ip=0,const Value *stack=nullptr) {
    const auto m = op.ins.mnemonic;
    const auto width = op.ops[0].size;
    const auto source=[&](unsigned i) -> std::optional<Value> {
        if (stack && op.ops[i].type==ZYDIS_OPERAND_TYPE_MEMORY) return *stack;
        return read_value(s,op,i,width,ip);
    };
    if (m == ZYDIS_MNEMONIC_LEA && op.ops[1].type == ZYDIS_OPERAND_TYPE_MEMORY)
        return address(s,op,false,1,ip);
    if (m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BTR) {
        const auto &ins=op.ins;
        const auto &dst=op.ops[0],&index=op.ops[1];
        const auto *code=s.address_facts;
        // This proves only the data result of a register update. Keep the
        // old path for memory, unverified inputs, call tails and unknown code.
        if (!code || !code->bound || code->inferred || code->fragment || code->windowed ||
            code->resume_rva || code->overlap || code->back_edge || !code->partial.empty() ||
            !code->jumps.empty() || !code->switches.empty() || s.call || s.input_names ||
            s.shift_names || (s.image && s.image->project) ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.address_width!=64 ||
            (ins.raw.prefix_count && (ins.raw.prefix_count!=1 || (ins.raw.prefixes[0].value&0xf0)!=0x40)) ||
            !ins.cpu_flags || ins.cpu_flags->tested || !(ins.cpu_flags->modified&ZYDIS_CPUFLAG_CF) ||
            ins.operand_count_visible!=2 || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            dst.actions!=ZYDIS_OPERAND_ACTION_READWRITE || index.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
            index.size!=8 || ins.raw.imm[0].size!=8) return {};
        const auto edit=fixed_width::bit_update(m,width,index.imm.value.u);
        const auto before=read_reg(s,dst.reg.value);
        if (!edit || !before || before->width!=width) return {};
        s.cmp.reset();
        s.unmodeled_flags=true;
        if (before->literal)
            if (const auto value=fixed_width::fold(edit->operation,width,before->maximum,edit->mask))
                return literal_value(width,*value);
        const bool clear=edit->operation==ZYDIS_MNEMONIC_AND;
        const auto precedence=clear ? BitAnd : BitOr;
        return modular(width,low_term(*before,width,precedence)+(clear ? " & " : " | ")+number(edit->mask),
                       precedence,clear ? std::min(before->maximum,edit->mask) : width_mask(width));
    }
    if (m == ZYDIS_MNEMONIC_MOV || m == ZYDIS_MNEMONIC_MOVZX || m == ZYDIS_MNEMONIC_MOVSX ||
        m == ZYDIS_MNEMONIC_MOVSXD) {
        auto v=source(1);
        if (!v)
            return {};
        if (m == ZYDIS_MNEMONIC_MOVSX || m == ZYDIS_MNEMONIC_MOVSXD)
            return sign_extend(*v,width);
        // A signed field name must not sign-extend a returned byte or word.
        if (s.direct_zx && m==ZYDIS_MNEMONIC_MOVZX)
            return narrow(modular(v->width,std::move(v->text),Atom),width);
        return narrow(*v, width);
    }
    // CMP/SUB/NEG establish unsigned borrow. ADD carries when its truncated
    // sum is below one original addend. SBB r,r produces exactly -CF, even
    // when the prior value of r is unknown.
    if ((m==ZYDIS_MNEMONIC_SBB || m==ZYDIS_MNEMONIC_ADC) && width>=32 && s.cmp &&
        (!s.cmp->test || s.cmp->sum)) {
        auto previous=std::move(*s.cmp);
        s.cmp.reset();
        auto carry=condition(previous,ZYDIS_MNEMONIC_JB);
        if (!carry) return {};
        const bool subtract=m==ZYDIS_MNEMONIC_SBB;
        if (subtract && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==op.ops[1].reg.value)
            return choice(width,std::move(*carry),width_mask(width),0);
        const auto a=operand(s,op.ops[0],width);
        if (!a) return {};
        if (op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto b=operand(s,op.ops[1],width);
            if (!b) return {};
            const auto sign=subtract ? " - " : " + ";
            return modular(width,low_term(*a,width,Sum)+sign+low_term(*b,width,Sum+unsigned(subtract))+
                           sign+"("+*carry+")",Sum);
        }
        if (op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        const auto imm=op.ops[1].imm.value.u&width_mask(width);
        if (previous.id && a->comparison==previous.id &&
            ((subtract && !imm) || (!subtract && imm==width_mask(width)))) {
            const auto rhs=subtract ? ZYDIS_MNEMONIC_JB : ZYDIS_MNEMONIC_JNB;
            if (auto result=paired_test(previous,a->branch,rhs,ZYDIS_MNEMONIC_SUB,width)) return result;
        }
        if (a->literal) {
            const auto n=subtract ? a->maximum-imm : a->maximum+imm;
            return choice(width,std::move(*carry),subtract ? n-1 : n+1,n);
        }
        // SBB a,-1 adds one precisely on the no-borrow arm. ADC a,-1
        // subtracts one on that arm. Both wrap at the destination width.
        const bool complement=imm==width_mask(width);
        auto lhs=low_term(*a,width,Sum);
        if (imm && !complement) lhs+=(subtract ? " - " : " + ")+number(imm);
        if (complement) carry=condition(previous,ZYDIS_MNEMONIC_JNB);
        if (!carry) return {};
        return modular(width,lhs+(subtract!=complement ? " - (" : " + (")+*carry+")",Sum);
    }
    if (s.cmp && s.cmp->id && width>=32 && op.ins.operand_count_visible==2 &&
        (m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR) &&
        op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
        const auto x=slot(op.ops[0].reg.value),y=slot(op.ops[1].reg.value);
        if (x && y && s.regs[*x].comparison==s.cmp->id && s.regs[*y].comparison==s.cmp->id &&
            s.regs[*x].available>=width && s.regs[*y].available>=width) {
            if (auto value=paired_test(*s.cmp,s.regs[*x].branch,s.regs[*y].branch,m,width)) {
                if (m==ZYDIS_MNEMONIC_SUB) {
                    auto a=source(0),b=source(1);
                    if (!a || !b) return {};
                    s.cmp=Comparison{*a,*b,false};
                } else s.cmp.reset();
                return value;
            }
        }
    }
    // A write to flags invalidates the saved comparison for subsequent Jcc.
    if (m != ZYDIS_MNEMONIC_NOT)
        s.cmp.reset();
    const bool reg_dst=op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
    if (reg_dst && (m == ZYDIS_MNEMONIC_XOR || m == ZYDIS_MNEMONIC_SUB) && op.ops[1].type == ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[0].reg.value == op.ops[1].reg.value)
        return literal_value(width,0);
    if (reg_dst && (m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)) {
        if (auto value=combine_predicates(op,s)) return value;
    }
    auto a = source(0);
    if (m == ZYDIS_MNEMONIC_IMUL && op.ins.operand_count_visible == 3)
        a = source(1);
    if (!a)
        return {};
    if (a->literal && (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC))
        return literal_value(width,m==ZYDIS_MNEMONIC_INC ? a->maximum+1 : a->maximum-1);
    if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC)
        return modular(width,low_term(*a,width,Sum)+(m==ZYDIS_MNEMONIC_INC ? " + 1" : " - 1"),Sum,
                       m==ZYDIS_MNEMONIC_INC ? upper_sum(a->maximum,1) : UINT64_MAX);
    if (m==ZYDIS_MNEMONIC_NEG)
        s.cmp=Comparison{{"0",width,{},0,Atom,0,false,64,true},*a,false};
    if (m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT) {
        if (a->literal) return literal_value(width,m==ZYDIS_MNEMONIC_NEG ? 0-a->maximum : ~a->maximum);
        return Value{cast(width,(m==ZYDIS_MNEMONIC_NEG ? "-" : "~")+a->text),width};
    }
    if (op.ins.operand_count_visible < 2)
        return {};
    const auto b=source(op.ins.operand_count_visible-1);
    if (!b)
        return {};
    if (a->literal && b->literal) {
        if (const auto result=fixed_width::fold(m,width,a->maximum,b->maximum)) {
            if (m==ZYDIS_MNEMONIC_SUB) s.cmp=Comparison{*a,*b,false};
            return literal_value(width,*result);
        }
    }
    // maximum is an upper bound, not a bit mask. Every bit up to
    // the highest possible bit must survive. A later field-name
    // substitution can introduce a signed C type, even after MOVZX.
    // Keep the mask unless the expression is free of such substitutions.
    if (m==ZYDIS_MNEMONIC_AND && b->literal && !a->pending_bits &&
        !s.shift_names && !s.input_names && !(s.image && s.image->project) &&
        std::bit_width(a->maximum)<=static_cast<unsigned>(std::countr_one(b->maximum)))
        return a;
    // Compilers often construct a fee or status by masking a borrow
    // and adding a base. Compute both alternatives at each written width.
    if (a->choice && b->literal && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB ||
        m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)) {
        auto apply=[&](std::uint64_t x) {
            const auto n=b->maximum;
            switch (m) {
            case ZYDIS_MNEMONIC_ADD: return x+n;
            case ZYDIS_MNEMONIC_SUB: return x-n;
            case ZYDIS_MNEMONIC_AND: return x&n;
            case ZYDIS_MNEMONIC_OR: return x|n;
            default: return x^n;
            }
        };
        if (m==ZYDIS_MNEMONIC_SUB) s.cmp=Comparison{*a,*b,false};
        return choice(width,a->choice->condition,apply(a->choice->yes),apply(a->choice->no));
    }
    const bool rotate = m == ZYDIS_MNEMONIC_ROL || m == ZYDIS_MNEMONIC_ROR;
    const bool funnel = m == ZYDIS_MNEMONIC_SHLD || m == ZYDIS_MNEMONIC_SHRD;
    if (rotate || funnel) {
        const auto &count = op.ops[op.ins.operand_count_visible - 1];
        const bool fixed = count.type == ZYDIS_OPERAND_TYPE_IMMEDIATE;
        unsigned masked = fixed ? static_cast<unsigned>(count.imm.value.u) & (width == 64 ? 63u : 31u) : 0;
        if (rotate) masked %= width;
        if (fixed && !masked) return a;
        // On a word-sized SHLD/SHRD the masked count can exceed the width.
        // Only a known 0..16 has defined value semantics in that case.
        if (funnel && width == 16 && (fixed ? masked > width : b->maximum >= width)) return {};
        const auto amount = fixed ? std::to_string(masked) : low_term(*b, std::countr_zero(unsigned(width)), 0);
        const char *name = m == ZYDIS_MNEMONIC_ROL ? "rotl" : m == ZYDIS_MNEMONIC_ROR ? "rotr" :
                           m == ZYDIS_MNEMONIC_SHLD ? "fshl" : "fshr";
        const auto lhs = low_term(*a, width, 0);
        std::string args = lhs;
        if (funnel) {
            const auto shifted_in = operand(s, op.ops[1], width);
            if (!shifted_in) return {};
            if (fixed && masked == width) return shifted_in;
            const auto rhs = low_term(*shifted_in, width, 0);
            args = m == ZYDIS_MNEMONIC_SHLD ? lhs + ", " + rhs : rhs + ", " + lhs;
        }
        Value result{std::string(name) + std::to_string(width) + "(" + args + ", " + amount + ")", width};
        if (rotate && fixed && a->division && a->division->step==Division::ModularProduct) {
            result.division=std::move(a->division);
            auto &r=result.division->shift;
            r=(r+(m==ZYDIS_MNEMONIC_ROR ? masked : width-masked))%width;
        }
        return result;
    }
    const char *symbol;
    Precedence precedence;
    switch (m) {
    case ZYDIS_MNEMONIC_ADD:
        if (width==32 && a->division && b->division && a->division->dividend==b->division->dividend) {
            const auto &x=*a->division,&y=*b->division;
            const auto &high=x.step==Division::SignedHigh ? x : y;
            const auto &sign=x.step==Division::SignedHigh ? y : x;
            if (high.step==Division::SignedHigh &&
                ((sign.step==Division::SignBit && sign.negative==high.negative &&
                  (!high.negative || sign.multiplier==high.multiplier)) ||
                 (sign.step==Division::HalfSign && sign.shift==31 && !high.negative)))
                if (auto value=quotient(high,width,high.shift)) return value;
        }
        symbol = " + "; precedence=Sum;
        break;
    case ZYDIS_MNEMONIC_SUB:
        s.cmp=Comparison{*a,*b,false};
        if (const auto *q=multiple(*b); width==32 && q && q->multiplier==q->maximum) {
            if (q->step==Division::SignedMultiple && signed_term(*a)==q->dividend)
                return modular(32,q->dividend+" % "+std::to_string(q->maximum),Quotient);
            if (q->step==Division::UnsignedMultiple && cast(32,low_term(*a,32,0))==q->dividend)
                return modular(32,q->dividend+" % "+std::to_string(q->maximum),Quotient,q->maximum-1);
        }
        if (width==32 && a->division && b->division && a->division->dividend==b->division->dividend) {
            const bool reverse=a->division->step==Division::SignMask;
            const auto &high=reverse ? *b->division : *a->division;
            const auto &sign=reverse ? *a->division : *b->division;
            if (high.step==Division::SignedHigh && !high.negative && sign.step==Division::SignMask)
                if (auto value=quotient(high,width,high.shift,reverse)) return value;
        }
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
        // Project::name_values can turn a raw register or read into a
        // signed argument/field. SHR and SHL consume its unsigned bits
        // *before* shifting. Keep any preceding MOVZX/EAX zero extension.
        // Exact unsigned atoms lose the redundant inner cast at naming.
        auto source=m==ZYDIS_MNEMONIC_SAR ? signed_term(*a) : a->text;
        if (m!=ZYDIS_MNEMONIC_SAR) {
            if (a->input_bits) {
                source=cast(a->input_bits,low_term(*a,a->input_bits,0));
            }
            // Byte/word left shifts would otherwise promote to signed int.
            if (m==ZYDIS_MNEMONIC_SHL && (width<32 || (width==32 && a->input_bits && a->input_bits<32)))
                source=cast(32,source);
        }
        const auto &count=op.ops[1];
        const unsigned mask=width==64 ? 63 : 31;
        const bool fixed=count.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
        const unsigned shift=fixed ? count.imm.value.u & mask : 0;
        if (m==ZYDIS_MNEMONIC_SHR && width>=32 && shift==width-1u) {
            const auto term=a->input_bits && a->input_bits<width ? cast(width,source,true) : signed_term(*a);
            auto result=predicate_value(term+" < 0",width,64,Predicate::Comparison);
            // The correction uses the product's sign, not necessarily
            // the input's. Retain its scale through the low dword read.
            if (a->division && ((width==64 && a->division->step==Division::SignedProduct) ||
                (width==32 && a->division->step==Division::SignedHigh && !a->division->negative)))
                result.division=Division{Division::SignBit,0,a->division->dividend,0,
                                         a->division->multiplier,a->division->negative};
            else result.division=Division{Division::HalfSign,shift,signed_term(*a)};
            return result;
        }
        // A bias of one on negative inputs changes the arithmetic shift
        // to signed division rounded toward zero. Retain the unsigned
        // result width so subsequent additions still wrap.
        if (m==ZYDIS_MNEMONIC_SAR && shift==1 && a->division &&
            a->division->step==Division::BiasedHalf && a->division->shift==width-1u)
            return Value{cast(width,a->division->dividend+" / 2"),width};
        if (m==ZYDIS_MNEMONIC_SHR && shift && a->division && (a->division->step==Division::UnsignedProduct ||
            (width==32 && a->division->step==Division::UnsignedAverage))) {
            if (auto value=quotient(*a->division,width,shift)) return value;
        }
        if (m!=ZYDIS_MNEMONIC_SAR && width==64 && a->input_bits && a->input_bits<64)
            source=cast(64,source);
        const auto amount=fixed ? std::to_string(shift) :
            "("+b->text+" & "+std::to_string(mask)+")";
        auto expr=source+(m==ZYDIS_MNEMONIC_SHL ? " << " : " >> ")+amount;
        auto result=m==ZYDIS_MNEMONIC_SHR ? Value{"("+expr+")",width} : modular(width,std::move(expr),Shift);
        if (m==ZYDIS_MNEMONIC_SHR && shift) result.maximum=a->maximum>>shift;
        if (m==ZYDIS_MNEMONIC_SHL && width==32 && shift && multiple(*a))
            result.division=linear_multiple(nullptr,&*a,1u<<shift);
        else if (m==ZYDIS_MNEMONIC_SHL && width>=32 && shift)
            result.division=scaled_input(*a,width,UINT64_C(1)<<shift);
        if (m==ZYDIS_MNEMONIC_SAR && width>=32 && shift==width-1) return sign_mask(*a);
        if (m==ZYDIS_MNEMONIC_SAR && width==32 && fixed && a->division &&
            a->division->step==Division::SignedHigh && shift<64-a->division->shift) {
            result.division=a->division;
            result.division->shift+=shift;
        }
        // SHR and SAR by 32 have identical low halves. A larger shift
        // needs sign fill, and only the low 32 bits may consume this proof.
        if (width==64 && a->division && a->division->step==Division::UnsignedProduct && !a->division->shift &&
            m==ZYDIS_MNEMONIC_SHR && shift==32) {
            result.division=std::move(a->division);
            result.division->step=Division::UnsignedHigh;
            result.maximum=UINT32_MAX;
        } else if (width==32 && m==ZYDIS_MNEMONIC_SHR && shift==1 &&
                   a->division && a->division->step==Division::UnsignedGap) {
            result.division=std::move(a->division);
            result.division->step=Division::UnsignedHalf;
        } else if (width==32 && m==ZYDIS_MNEMONIC_SHR && shift) {
            result.division=Division{Division::UnsignedPre,shift,cast(32,low_term(*a,32,0))};
        } else if (width==64 && a->division && a->division->step==Division::SignedProduct &&
            ((m==ZYDIS_MNEMONIC_SAR && shift>=32) || (m==ZYDIS_MNEMONIC_SHR && shift==32))) {
            result.division=std::move(a->division);
            result.division->step=Division::SignedHigh;
            result.division->shift=shift;
        } else if (width==64 && m==ZYDIS_MNEMONIC_SHR && shift)
            result.division=Division{Division::PreShift,shift,a->text};
        return result;
    }
    default:
        return {};
    }
    const auto maximum=m==ZYDIS_MNEMONIC_ADD ? upper_sum(a->maximum,b->maximum) :
        m==ZYDIS_MNEMONIC_IMUL ? upper_product(a->maximum,b->maximum) :
        m==ZYDIS_MNEMONIC_AND ? std::min(a->maximum,b->maximum) : UINT64_MAX;
    auto result=modular(width,low_term(*a,width,precedence)+symbol+
        low_term(*b,width,precedence+unsigned(m==ZYDIS_MNEMONIC_SUB)),precedence,maximum);
    if (m==ZYDIS_MNEMONIC_ADD && width>=32 && s.stack_reads<2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
        // Accept either operand order. Exact value identity retains the
        // distinct read markers even for two loads from the same address.
        const bool left=a->division && a->division->step==Division::HalfSign;
        const auto &sign=left ? a->division : b->division;
        const auto &x=left ? *b : *a;
        if (sign && sign->step==Division::HalfSign && sign->shift==width-1u && sign->dividend==signed_term(x))
            result.division=Division{Division::BiasedHalf,sign->shift,signed_term(x)};
    }
    if (m==ZYDIS_MNEMONIC_IMUL && width>=32)
        result.division=a->literal ? wide_product(*b,*a,width) : wide_product(*a,*b,width);
    if (width==32 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
        if (m==ZYDIS_MNEMONIC_SUB && b->division && b->division->step==Division::UnsignedHigh &&
            b->division->dividend==cast(32,low_term(*a,32,0))) {
            result.division=b->division;
            result.division->step=Division::UnsignedGap;
        } else if (m==ZYDIS_MNEMONIC_ADD && a->division && b->division &&
            a->division->dividend==b->division->dividend && a->division->multiplier==b->division->multiplier &&
            ((a->division->step==Division::UnsignedHigh && b->division->step==Division::UnsignedHalf) ||
             (b->division->step==Division::UnsignedHigh && a->division->step==Division::UnsignedHalf))) {
            result.division=a->division;
            result.division->step=Division::UnsignedAverage;
        } else if (auto q=linear_multiple(&*a,&*b,m==ZYDIS_MNEMONIC_ADD ? 1u : UINT32_MAX))
            result.division=std::move(q);
        else if (m==ZYDIS_MNEMONIC_ADD && (a->division || b->division)) {
            if (auto high=adjusted_high(*a,*b)) result.division=std::move(high);
            else if (auto other=adjusted_high(*b,*a)) result.division=std::move(other);
        }
    }
    if (m==ZYDIS_MNEMONIC_IMUL && width==32 && b->literal && multiple(*a))
        result.division=linear_multiple(nullptr,&*a,static_cast<unsigned>(b->maximum));
    if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && width>=32) {
        const auto &x=a->literal ? *b : *a;
        const auto &amount=a->literal ? *a : *b;
        if (amount.literal && x.division && x.division->step==Division::ModularProduct &&
            !x.division->shift && (m==ZYDIS_MNEMONIC_ADD || b->literal)) {
            result.division=x.division;
            auto &offset=result.division->maximum;
            offset=(offset+(m==ZYDIS_MNEMONIC_ADD ? amount.maximum : 0-amount.maximum))&width_mask(width);
        }
    }
    return result;
}

// A separate, all-or-nothing evaluator for a small integer leaf with private
// scalar stores. Ordinary pointer accesses, escapes, calls and unproved flags
// stay in the instruction-backed rendering. Each definition keeps its own
// instruction RVA; no statement is published until the entire leaf succeeds.
struct ScalarSlots {
    struct Slot { std::int64_t offset; unsigned bits; ZydisRegister base; Value value; bool read=false; };
    const ScalarFrame &frame;
    const Project *types;
    std::uint32_t entry;
    State state;
    std::vector<Slot> slots;
    std::vector<NativeLine> rows;
    unsigned written=0;
    bool unnamed_input=false, arithmetic=false;
    ScalarFrame::Definitions source_names;

    std::string bind(std::uint32_t ip, std::string value) {
        const auto found=source_names.find(ip);
        const auto name=found!=source_names.end() ? std::string(found->second) :
                        "local"+std::to_string(rows.size()+1);
        rows.push_back({ip,name+" = "+std::move(value)});
        return name;
    }

    std::optional<Value> load(const ZydisDecodedOperand &v,std::uint32_t ip) {
        const auto at=frame.offset(v);
        if (!at || v.actions!=ZYDIS_OPERAND_ACTION_READ) return {};
        // Later definitions shadow earlier ones. A value already in a
        // register continues to name the particular version it read.
        for (auto cell=slots.rbegin();cell!=slots.rend();++cell) {
            if (cell->offset!=*at) continue;
            if (cell->bits!=v.size || cell->base!=v.mem.base) return {};
            cell->read=true;
            return cell->value;
        }
        // Preserve each incoming read, even when a compiler fetches the
        // same argument twice. A SysV stack offset does not establish a
        // source ordinal without a complete integer/pointer signature.
        const auto first=state.sysv ? 8 : 40;
        if (*at<first || *at-first>=64*8 || *at%8) return {};
        const unsigned arg=(state.sysv ? 7u : 5u)+static_cast<unsigned>((*at-first)/8);
        if (types && types->parameter(entry,arg-1).bits==v.size) {
            auto text=narrow({"arg"+std::to_string(arg),64},v.size).text;
            Value value{bind(ip,std::move(text)),v.size};
            if (state.shift_names && v.size==64) value.input_bits=64;
            return value;
        }
        unnamed_input=true;
        return Value{bind(ip,"mem"+std::to_string(v.size)+"[entry_rsp + "+std::to_string(*at)+"]"),v.size};
    }

    bool store(const FunctionOp &op,std::uint32_t ip,bool branch) {
        const auto &v=op.ops[0];
        const auto at=frame.offset(v);
        if (!at) return false;
        const bool home=*at>0;
        if (home) {
            // Win64's four home slots are not initialized by the ABI.
            // Admit only an actual spill of the corresponding argument.
            // No address-taking or call is permitted by this evaluator.
            if (state.sysv || branch || *at>32 || (*at&7) || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
                op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(op.ops[1].reg.value) ||
                slot(op.ops[1].reg.value)!=static_cast<unsigned>(*at/8) || (written&(1u<<(*at/8)))) return false;
        } else if (*at<frame.bottom || *at+v.size/8>frame.top) return false;
        // Compare both frame bases in entry-RSP coordinates. Only a
        // full-width update through the original base can start a new
        // version. Even a one-byte partial overlap rejects the pass.
        auto prior=std::find_if(slots.rbegin(),slots.rend(),[&](const Slot &cell) {
            return *at<cell.offset+cell.bits/8 && *at+v.size/8>cell.offset;
        });
        const bool initial=prior==slots.rend();
        if (home && !initial) return false;
        if (!initial && (prior->offset!=*at || prior->bits!=v.size || prior->base!=v.mem.base)) return false;
        bool spill=false;
        std::optional<Value> value;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
            if (v.actions!=ZYDIS_OPERAND_ACTION_WRITE || (!initial && !prior->read)) return false;
            const auto &src=op.ops[1];
            value=operand(state,src,v.size);
            // Only an initial spill of an intact argument is a copy.
            const auto from=src.type==ZYDIS_OPERAND_TYPE_REGISTER ? slot(src.reg.value) : std::nullopt;
            spill=initial && from && !(written & (1u<<*from));
        } else {
            // A read/modify/write consumes exactly the previous definition.
            // This path has the same opcode whitelist as register arithmetic.
            if (initial || !(v.actions&ZYDIS_OPERAND_ACTION_READ) ||
                !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return false;
            value=compute(op,state,ip,&prior->value);
            prior->read=true;
        }
        if (!value || value->width!=v.size || value->text.size()>240) return false;
        // On a diamond the two right-hand sides stay values until we can
        // bind the *joined* definition, never a definition from one arm.
        if (!branch && (!spill || source_names.contains(ip))) {
            const bool input=value->input_bits==64;
            *value=Value{bind(ip,expression(*value)),v.size};
            if (input) value->input_bits=64;
        }
        slots.push_back({*at,v.size,v.mem.base,std::move(*value)});
        return true;
    }

    std::optional<Value> arithmetic_lea(const FunctionOp &op) const {
        // LEA into a dword observes only the low halves of both inputs.
        // Normalize a private operand copy, not the decoded evidence.
        FunctionOp lea;
        lea.ins=op.ins;
        lea.ops[0]=op.ops[0];
        lea.ops[1]=op.ops[1];
        auto &mem=lea.ops[1].mem;
        for (auto *reg:{&mem.base,&mem.index}) {
            if (*reg==ZYDIS_REGISTER_NONE) continue;
            if (!slot(*reg)) return {}; // Never expose frame addresses.
            if (lea.ops[0].size==32)
                *reg=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,ZydisRegisterGetId(*reg));
        }
        return address(state,lea);
    }

    bool step(std::uint32_t ip,const FunctionOp &op,bool branch=false) {
        const auto m=op.ins.mnemonic;
        if (m==ZYDIS_MNEMONIC_NOP) return true;
        if (m==ZYDIS_MNEMONIC_CDQ) {
            if (!division_cdq(state)) return false;
            written|=1u<<2;
            return true;
        }
        if (auto ext=accumulator_extension(m); ext.source!=ZYDIS_REGISTER_NONE) {
            if (ext.high || op.ins.operand_count_visible) return false;
            const auto src=read_reg(state,ext.source);
            if (!src) return false;
            const auto bits=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.destination);
            // CBW proves AX only: discard knowledge of the untouched
            // upper bits. CWDE writes EAX (zeroes RAX[63:32]); only
            // CDQE extends the sign all the way to RAX.
            state.regs[0]={};
            write_reg(state.regs[0],sign_extend(*src,bits),bits);
            written|=1u;
            return state.regs[0].text.size()<=240;
        }
        switch (m) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_INC:
        case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT:
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: break;
        case ZYDIS_MNEMONIC_IMUL:
            if (op.ins.operand_count_visible<2) return false;
            break;
        default: return false;
        }
        const auto &dst=op.ops[0];
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) return store(op,ip,branch);
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || high_byte(dst.reg.value)) return false;
        auto id=slot(dst.reg.value);
        if (!id || (!state.writable(*id) &&
                    ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,dst.reg.value)!=frame.scratch))
            return false;
        std::optional<Value> source;
        if (m!=ZYDIS_MNEMONIC_LEA && op.ins.operand_count_visible>=2 && op.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY) {
            source=load(op.ops[1],ip);
            if (!source) return false;
        }
        if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
            m!=ZYDIS_MNEMONIC_MOVSXD) arithmetic=true;
        written|=1u<<*id;
        // A wider MOV can transfer a narrow ABI input through a scratch
        // register, but it cannot establish any more source bits.
        if (m==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto from=slot(op.ops[1].reg.value);
            if (from && state.regs[*from].available<dst.size) {
                if (state.regs[*from].text.empty()) return false;
                state.regs[*id]=state.regs[*from];
                return true;
            }
        }
        auto value=m==ZYDIS_MNEMONIC_LEA ? arithmetic_lea(op) : compute(op,state,ip,source ? &*source : nullptr);
        if (!value || value->text.size()>240 || !state.reads.empty()) return false;
        // Combine repeated multiples at one modular width. The operands
        // here are immutable scalar names, never repeatable external loads.
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && dst.size>=32 && !multiple(*value)) {
            const auto a=read_reg(state,dst.reg.value);
            const auto b=source ? source : operand(state,op.ops[1],dst.size);
            if (a && b) {
                auto x=scaled_input(*a,dst.size,1), y=scaled_input(*b,dst.size,1);
                const auto scale=m==ZYDIS_MNEMONIC_ADD ? x.multiplier+y.multiplier : x.multiplier-y.multiplier;
                if (x.dividend==y.dividend && scale>1 && scale<=INT32_MAX) {
                    value=modular(dst.size,x.dividend+" * "+std::to_string(scale),Product);
                    x.multiplier=scale;
                    value->division=std::move(x);
                }
            }
        }
        // Do not infer untouched high bits after a partial register write.
        auto &reg=state.regs[*id];
        reg={};
        write_reg(reg,std::move(*value),dst.size);
        return true;
    }

    using It=ScalarFrame::Iterator;
    std::optional<Comparison> comparison(It it) {
        const auto &cmp=it->second;
        const auto bits=cmp.ops[0].size;
        if (bits!=8 && bits!=16 && bits!=32 && bits!=64) return {};
        const auto input=[&](const ZydisDecodedOperand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_MEMORY ? load(v,it->first) : operand(state,v,bits);
        };
        auto left=input(cmp.ops[0]),right=input(cmp.ops[1]);
        if (!left || !right || left->width!=bits || right->width!=bits) return {};
        return Comparison{std::move(*left),std::move(*right),cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST};
    }

    // CMP/TEST -> SETcc low byte -> [AND same byte,1] -> MOVZX EAX/RAX.
    // Only at the end: no later consumer of the mask's flags or stale
    // upper register bits. SETcc is 0/1 so this mask is an identity.
    bool predicate_exit(It it) {
        auto next=std::next(it);
        if (next==frame.restore || next->second.incoming) return false;
        const auto &set=next->second;
        const auto &dst=set.ops[0];
        const auto branch=branch_for_select(set.ins.mnemonic);
        if (branch==ZYDIS_MNEMONIC_INVALID || set.ins.meta.category!=ZYDIS_CATEGORY_SETCC ||
            set.ins.operand_count_visible!=1 || dst.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            dst.size!=8 || high_byte(dst.reg.value)) return false;
        const auto id=slot(dst.reg.value);
        if (!id || !state.writable(*id)) return false;
        auto same_byte=[&](const ZydisDecodedOperand &v) {
            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==dst.reg.value;
        };
        if (++next==frame.restore || next->second.incoming) return false;
        if (next->second.ins.mnemonic==ZYDIS_MNEMONIC_AND) {
            const auto &mask=next->second;
            if (!same_byte(mask.ops[0]) || mask.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                mask.ops[1].imm.value.u!=1 || ++next==frame.restore || next->second.incoming) return false;
        }
        const auto &ext=next->second;
        if (ext.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || ext.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (ext.ops[0].reg.value!=ZYDIS_REGISTER_EAX && ext.ops[0].reg.value!=ZYDIS_REGISTER_RAX) ||
            !same_byte(ext.ops[1]) || std::next(next)!=frame.restore) return false;
        const auto count=rows.size();
        auto cmp=comparison(it);
        if (!cmp || rows.size()!=count) return false;
        // Equality compares bit patterns even with e.g. an i64 argument
        // and a sign-extended immediate represented by its unsigned bits.
        if (!cmp->test && (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ)) {
            for (auto *v:{&cmp->left,&cmp->right})
                if (v->width==64 && !v->literal) v->text=cast(64,v->text);
        }
        auto pred=condition(*cmp,branch);
        if (!pred || pred->size()>300) return false;
        state.regs[0]=predicate_value(std::move(*pred),64,64,Predicate::Comparison);
        return true;
    }

    // One closed diamond: CMP/TEST, immediate Jcc, and a single join.
    // Merge a same-width slot (a skipped update keeps its old value)
    // or two return values immediately before the balanced epilogue.
    bool diamond(const FunctionCode &code,It &it,ZydisRegister result) {
        const auto test=std::next(it);
        if (test==frame.restore || test->second.incoming || !test->second.direct ||
            test->second.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) return false;
        const auto taken=code.ops.find(*test->second.direct);
        if (taken==code.ops.end() || taken->first<=test->first || taken->first>=frame.restore->first ||
            taken->second.incoming!=1) return false;
        const auto jump=std::prev(taken);
        const bool guarded=jump->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP;
        if (!guarded && (!jump->second.direct || jump->second.incoming)) return false;
        const auto join=guarded ? taken : code.ops.find(*jump->second.direct);
        if (join==code.ops.end() || (!guarded && join->first<=taken->first) || join->first>frame.restore->first ||
            join->second.incoming!=1) return false;
        const auto cmp=comparison(it);
        if (!cmp) return false;
        auto pred=condition(*cmp,test->second.ins.mnemonic,false,true);
        if (!pred) return false;
        const auto count=slots.size(), prior=rows.size();
        auto other=*this;
        auto arm=[&](ScalarSlots &part,It first,It end) {
            part.written=0;
            for (auto i=first;i!=end;++i) {
                if ((i!=taken && i->second.incoming) || !part.step(i->first,i->second,true)) return false;
            }
            // Conditional external reads cannot become unconditional rows.
            if (part.rows.size()!=prior) return false;
            if (join==frame.restore) return part.slots.size()==count && (part.written&1u);
            return part.slots.size()==count+1 && !part.slots.back().read;
        };
        const auto before=written;
        if (!arm(*this,std::next(test),guarded ? taken : jump)) return false;
        if (!guarded && !arm(other,taken,join)) return false;
        for (std::size_t i=0;i<count;++i) slots[i].read|=other.slots[i].read;
        it=join;
        if (join==frame.restore) {
            const auto yes=read_reg(state,result), no=read_reg(other.state,result);
            if (guarded || !yes || !no) return false;
            if (yes->literal && no->literal && yes->width==no->width && yes->maximum==no->maximum) {
                state.regs[0]=*yes;
                return true;
            }
            auto select="("+*pred+" ? "+expression(*yes)+" : "+expression(*no)+")";
            if (select.size()>400) return false;
            state.regs[0]={std::move(select),yes->width};
            return true;
        }
        auto &a=slots.back();
        auto b=other.slots.rbegin();
        if (guarded) {
            // The bypass never defines a missing slot. Look up exactly the
            // version live at the comparison, not an earlier assignment.
            while (b!=other.slots.rend() && b->offset!=a.offset) ++b;
            other.written=0;
        }
        if (b==other.slots.rend() || a.offset!=b->offset || a.bits!=b->bits || a.base!=b->base) return false;
        auto select=*pred+" ? "+expression(a.value)+" : "+expression(b->value);
        if (select.size()>400) return false;
        a.value={bind(test->first,std::move(select)),a.bits};
        written|=other.written;
        for (unsigned i=0;i<state.regs.size();++i)
            if (written & (1u<<i)) state.regs[i]={};
        written|=before;
        state.cmp.reset();
        return true;
    }

    // The only non-private operation is one scalar read through the
    // unmodified, full-width input. In particular no frame address can
    // escape, and no store or call can clobber the pointee. An optional
    // null arm never performs the read, even speculatively in the output.
    std::optional<std::string> spilled_read(const FunctionCode &code,unsigned width,
                                            std::vector<NativeLine> &fields,NativeSourceMap *trace) const {
        // Only explicit projects expose the complete set of parameter names.
        // The automatic GPR map may omit e.g. a float named local1.
        if (code.automatic_types || !source_names.empty() || frame.body->second.incoming) return {};
        const auto two=[](const FunctionOp &op,ZydisMnemonic m) {
            return op.ins.mnemonic==m && op.ins.operand_count_visible==2;
        };
        const auto reg=[](const auto &v,ZydisRegister r) {
            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
        };
        const auto zero=[](const auto &v) {
            return v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.value.u;
        };
        const auto local=[&](const auto &v) -> std::optional<std::int64_t> {
            auto at=frame.offset(v);
            if (!at || *at<frame.bottom || *at+v.size/8>frame.top) return {};
            return at;
        };
        auto start=frame.body,end=frame.restore;
        const auto &store=start->second;
        if (!two(store,ZYDIS_MNEMONIC_MOV) || store.ops[0].size!=64 ||
            store.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || store.ops[1].size!=64) return {};
        const auto arg=read_reg(state,store.ops[1].reg.value);
        const auto input=local(store.ops[0]);
        if (!arg || !input || ++start==end || start->second.incoming) return {};
        // No prefixes beyond an ordinary optional REX in the body.
        for (auto it=frame.body;it!=end;++it) {
            const auto &ins=it->second.ins;
            if (ins.raw.prefix_count!=((ins.attributes&ZYDIS_ATTRIB_HAS_REX) ? 1u : 0u)) return {};
        }
        const auto copy=[&](const auto &v) {
            return same_frame_slot(store.ops[0],v,64);
        };

        std::optional<std::uint32_t> guard;
        auto nil_begin=end,nil_end=end;
        std::optional<std::int64_t> result;
        unsigned bits=0;
        const auto saved=[&](const auto &v) {
            return result && v.size==bits && frame.offset(v)==result && v.mem.base==store.ops[0].mem.base;
        };
        if (two(start->second,ZYDIS_MNEMONIC_CMP)) {
            if (!copy(start->second.ops[0]) || !zero(start->second.ops[1]) || ++start==end) return {};
            const auto &jump=start->second;
            const bool on_null=jump.ins.mnemonic==ZYDIS_MNEMONIC_JZ;
            if ((!on_null && jump.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ) || !jump.direct ||
                jump.incoming || *jump.direct<=start->first || *jump.direct>=end->first) return {};
            guard=start->first;
            auto taken=code.ops.find(*jump.direct);
            if (taken==code.ops.end() || taken->second.incoming!=1 || ++start==taken) return {};
            const auto split=std::prev(taken);
            const auto direct=[](const FunctionOp &op) {
                return op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.direct && !op.incoming &&
                       op.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_FAR;
            };
            if (split==start || !direct(split->second)) return {};
            const auto join=code.ops.find(*split->second.direct);
            if (join==code.ops.end() || join->first<=taken->first || join->first>end->first) return {};
            // Either both arms supply RAX/EAX directly, or both write one
            // separate, exact-width result slot reloaded at the join.
            if (join!=end) {
                const auto &reload=join->second;
                if (std::next(join)!=end || !two(reload,ZYDIS_MNEMONIC_MOV) ||
                    !(result=local(reload.ops[1]))) return {};
                bits=reload.ops[1].size;
                if ((bits!=32 && bits!=64) || !reg(reload.ops[0],bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX) ||
                    !saved(reload.ops[1]) || (*result<*input+8 && *input<*result+bits/8)) return {};
            }
            auto second_end=join;
            if (direct(std::prev(join)->second)) {
                --second_end;
                if (*second_end->second.direct!=join->first || join->second.incoming!=2) return {};
            } else if (join->second.incoming!=1) return {};
            auto nil=on_null ? taken : start;
            const auto stop=on_null ? second_end : split;
            if (nil==stop) return {};
            nil_begin=nil;
            nil_end=stop;
            const auto &clear=nil->second;
            if (two(clear,ZYDIS_MNEMONIC_MOV) && saved(clear.ops[0]) && zero(clear.ops[1])) {
                if (++nil!=stop) return {};
            } else {
                // A write of zero to EAX also proves the entire RAX.
                if (!reg(clear.ops[0],ZYDIS_REGISTER_EAX)) return {};
                if (!(two(clear,ZYDIS_MNEMONIC_XOR) && reg(clear.ops[1],ZYDIS_REGISTER_EAX)) &&
                    !(two(clear,ZYDIS_MNEMONIC_MOV) && zero(clear.ops[1]))) return {};
                ++nil;
                if (result) {
                    if (nil==stop || !two(nil->second,ZYDIS_MNEMONIC_MOV) || !saved(nil->second.ops[0]) ||
                        !reg(nil->second.ops[1],bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX)) return {};
                    ++nil;
                }
                if (nil!=stop) return {};
            }
            if (!on_null) start=taken;
            end=on_null ? split : second_end;
        }

        if (start==end || !two(start->second,ZYDIS_MNEMONIC_MOV) ||
            !copy(start->second.ops[1]) || !reg(start->second.ops[0],ZYDIS_REGISTER_RAX) ||
            ++start==end || start->second.incoming) return {};
        const auto reload=std::prev(start);
        const auto read_ip=start->first;
        const auto &read=start->second;
        if (!two(read,ZYDIS_MNEMONIC_MOV)) return {};
        const auto &v=read.ops[1];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base!=ZYDIS_REGISTER_RAX ||
            v.mem.index!=ZYDIS_REGISTER_NONE || v.mem.disp.value<0 || (v.size!=32 && v.size!=64) ||
            (bits && bits!=v.size) || (width && width!=v.size)) return {};
        bits=v.size;
        const auto accumulator=bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX;
        if (!reg(read.ops[0],accumulator)) return {};
        std::string answer=cast(bits,"local1");
        if (++start!=end && two(start->second,ZYDIS_MNEMONIC_AND)) {
            const auto &mask=start->second;
            if (mask.incoming || !reg(mask.ops[0],accumulator) ||
                mask.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
            answer+=" & "+number(mask.ops[1].imm.value.u&width_mask(bits));
            ++start;
        }
        if (result) {
            if (start==end || start->second.incoming || !two(start->second,ZYDIS_MNEMONIC_MOV) ||
                !saved(start->second.ops[0]) || !reg(start->second.ops[1],accumulator)) return {};
            ++start;
        }
        if (start!=end) return {};
        auto addr=arg->text;
        if (v.mem.disp.value) addr+=" + "+std::to_string(v.mem.disp.value);
        if (guard) fields.push_back({*guard,"if (!"+arg->text+") return 0"});
        fields.push_back({read_ip,"local1 = mem"+std::to_string(bits)+"["+addr+"]"});
        fields.push_back({code.ops.rbegin()->first,"return "+answer});
        if (trace) {
            const auto append=[&](auto first,auto last) {
                for (auto it=first;it!=last;++it) trace->rvas.push_back(it->first);
            };
            const auto finish=[&] { trace->ends.push_back(static_cast<std::uint32_t>(trace->rvas.size())); };
            if (guard) {
                trace->rvas.push_back(frame.body->first);
                append(nil_begin,nil_end);
                finish();
            }
            trace->rvas.push_back(frame.body->first);
            trace->rvas.push_back(reload->first);
            finish();
            append(std::next(reload,2),end);
            if (result) trace->rvas.push_back(std::prev(frame.restore)->first);
            finish();
        }
        return answer;
    }

    std::optional<std::string> run(const Image &image,const FunctionCode &code,unsigned width,
                                   std::vector<NativeLine> &fields,NativeSourceMap *trace) {
        if (types) {
            const auto &locals=types->local_variables();
            if (!locals.registers.empty()) return {};
            if (!locals.slots.empty() && (!state.sysv || types!=code.automatic_types.get() ||
                !frame.named_definitions(image,code,*types,source_names))) return {};
            for (unsigned i=0;i<64;++i)
                if (types->parameter(entry,i).name.starts_with("local")) return {};
            if (types->typed(entry)) {
                constexpr unsigned sysv_slots[]={7,8,2,1,3,4};
                for (unsigned i=0;i<(state.sysv ? 6u : 4u);++i) {
                    auto &input=state.regs[state.sysv ? sysv_slots[i] : i+1];
                    input.available=types->parameter(entry,i).bits;
                    if (!input.available) input={};
                }
            }
        }
        if (auto answer=spilled_read(code,width,fields,trace)) return answer;
        const auto reg=width==8 ? ZYDIS_REGISTER_AL : width==16 ? ZYDIS_REGISTER_AX :
                       width==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX;
        bool merged=false, joined_exit=false;
        auto result_ip=code.ops.rbegin()->first;
        for (auto it=frame.body;it!=frame.restore;++it) {
            if (it->second.incoming) return {};
            const auto m=it->second.ins.mnemonic;
            const auto following=std::next(it);
            if (m==ZYDIS_MNEMONIC_DIV ||
                ((m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO) && following!=frame.restore &&
                 following->second.ins.mnemonic==ZYDIS_MNEMONIC_IDIV && !following->second.incoming)) {
                const auto ext=m==ZYDIS_MNEMONIC_DIV ? 0u : m==ZYDIS_MNEMONIC_CDQ ? 32u : 64u;
                if (ext) it=following;
                if (!constant_division(state,it->second,ext)) return {};
                written|=5u;
                arithmetic=true;
                continue;
            }
            if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
                const auto next=std::next(it);
                if (!merged && next!=frame.restore && next->second.ins.meta.category==ZYDIS_CATEGORY_SETCC) {
                    if (!predicate_exit(it)) return {};
                    result_ip=next->first;
                    break;
                }
                const auto first=it;
                if (merged || !diamond(code,it,reg)) return {};
                if (trace && it!=frame.restore) {
                    // The join has one local binding for both arms. The
                    // two possible definitions need not be consecutive.
                    trace->ends.resize(rows.size()-1,0);
                    for (auto src=first;src!=it;++src)
                        if (src->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP) trace->rvas.push_back(src->first);
                    trace->ends.push_back(static_cast<std::uint32_t>(trace->rvas.size()));
                }
                merged=true;
                if (it==frame.restore) {
                    joined_exit=true;
                    break;
                }
            }
            if (!step(it->first,it->second) || rows.size()>16) return {};
        }
        // Without private stores, leave the existing unframed or untyped
        // input rendering alone. Only recover a framed calculation whose
        // actual stack reads all agree with an integer/pointer signature.
        if (slots.empty() && (frame.pushed_word || !frame.bp || rows.empty() || unnamed_input || !arithmetic))
            return {};
        // No extra guessed names beside actual debug locals, and no
        // change to the existing instruction view for a plain copy.
        if (!source_names.empty() && (!arithmetic || rows.size()!=source_names.size())) return {};
        if (std::any_of(slots.begin(),slots.end(),[](const auto &cell){return !cell.read;}))
            return {};
        if (frame.restore->second.incoming && !joined_exit) return {};
        // EAX already zero-extends a dword. Keep the explicit outer
        // conversion for declared 64-bit returns and named local values.
        const bool dword=!width && state.regs[0].width==32 && state.regs[0].text.starts_with("u32(") &&
            std::any_of(slots.begin(),slots.end(),[](const auto &c){return c.offset>0;});
        auto result=read_reg(state,dword ? ZYDIS_REGISTER_EAX : reg);
        if (!result) return {};
        rows.push_back({result_ip,"return "+expression(*result)});
        if (trace) {
            // A single expression covers the evaluated frame body,
            // including a diamond reduced to a common constant.
            if (rows.size()==1)
                for (auto it=frame.body;it!=frame.restore;++it)
                    if (it->second.ins.mnemonic!=ZYDIS_MNEMONIC_JMP) trace->rvas.push_back(it->first);
            trace->ends.resize(rows.size(),static_cast<std::uint32_t>(trace->rvas.size()));
        }
        fields=std::move(rows);
        return expression(*result);
    }
};

// The high half of a product is not an ordinary wrapping multiplication.
// Follow only register arithmetic ending in a near return. Unknown uses of
// the low half, flags, loads, or a partial register force the normal view.
bool division_tail(const FunctionCode &code,const FunctionOp &mul,State &s,std::uint32_t &ip,unsigned &fuel,
                   std::vector<std::uint32_t> *path) {
    using Term=Reciprocal::Term;
    const auto sign=mul.ins.mnemonic==ZYDIS_MNEMONIC_IMUL;
    const unsigned width=mul.ins.operand_width;
    if (s.call || (s.narrow_result && s.narrow_result<32) || mul.ins.operand_count_visible!=1 ||
        (width!=32 && width!=64) || mul.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        mul.ops[0].size!=width || mul.ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
    auto a=read_reg(s,width==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX),b=read_reg(s,mul.ops[0].reg.value);
    if (!a || !b || a->literal==b->literal) return false;
    if (a->literal) std::swap(a,b);
    const auto pre=width==32 ? Division::UnsignedPre : Division::PreShift;
    const auto *preshr=!sign && a->division && a->division->step==pre ? &*a->division : nullptr;
    const auto &input=preshr ? preshr->dividend : a->text;
    const auto signed_input=sign ? signed_term(*a) : std::string{};
    const Reciprocal proof{b->maximum,preshr ? preshr->shift : 0u,width,sign};
    if (!proof.multiplier || proof.pre>=width) return false;
    std::array<Term,9> regs{};
    // Use value identity, including distinct markers for repeated reads
    // of the same address. MUL overwrites both RAX and RDX.
    for (unsigned i=1;i<regs.size();++i) {
        const auto &v=s.regs[i];
        if (i==2 || v.available<width || v.text.empty()) continue;
        const auto word=narrow(v,width);
        if (word.text==input || (preshr && width==32 && cast(width,low_term(word,width,0))==input))
            regs[i]={Term::Input};
        // Schedulers can extract the dividend's sign before IMUL, even
        // overwriting its original argument register. Only reuse an exact
        // full-width copy with the same dividend and signedness.
        else if (sign && word.division && word.division->shift==width-1 &&
                 word.division->dividend==signed_input) {
            if (word.division->step==Division::SignMask) regs[i]={Term::SignMask};
            else if (word.division->step==Division::HalfSign) regs[i]={Term::SignBit};
        }
    }
    regs[2]=proof.high();
    auto reg=[&](ZydisRegister r,bool address=false) {
        const auto id=slot(r);
        const auto bits=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,r);
        // LEA into EAX ignores the high halves of a 64-bit address.
        return id && (bits==width || (address && bits>width)) ? regs[*id] : Term{};
    };
    auto next=ip+mul.ins.length;
    auto it=code.ops.find(ip);
    for (unsigned steps=0;steps<16 && fuel && ++it!=code.ops.end();++steps) {
        const auto &[at,op]=*it;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (next!=at || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK)))
            return false;
        next=at+ins.length;
        if (m==ZYDIS_MNEMONIC_RET) {
            const auto result=proof.resolve(regs[0]);
            const bool remainder=result.kind==Term::Remainder;
            const bool negative=sign && !remainder && result.factor==proof.mask_bits();
            if (!remainder && (result.kind!=Term::Multiple || (!negative && result.factor!=1))) return false;
            auto arg=sign ? signed_input : (preshr ? input : cast(width,low_term(*a,width,0)));
            if (preshr && width==64 && !arg.starts_with("u64(")) arg=cast(width,arg);
            auto expr=arg+(remainder ? " % " : negative ? " / -" : " / ")+std::to_string(result.divisor);
            if (sign) s.regs[0]=modular(width,std::move(expr),Quotient);
            else {
                const auto bound=remainder ? result.divisor-1 : width_mask(width)/result.divisor;
                s.regs[0]={cast(width,expr),width,std::move(expr),width,Quotient,bound,true};
            }
            s.regs[2]={};
            s.cmp.reset();
            ip=at; // the evaluator still verifies RET and binds all reads
            return true;
        }
        --fuel;
        if (&op==s.restore || m==ZYDIS_MNEMONIC_NOP) continue;
        if (path) path->push_back(at);
        if (!ins.operand_count_visible || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.ops[0].size!=width) return false;
        const auto id=slot(op.ops[0].reg.value);
        if (!id || !s.writable(*id)) return false;
        const auto lhs=regs[*id];
        Term out;
        if (m==ZYDIS_MNEMONIC_NEG && ins.operand_count_visible==1) {
            out=proof.scale(lhs,proof.mask_bits());
        } else if (ins.operand_count_visible<2) return false;
        else if (const auto &rhs=op.ops[1];rhs.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto src=reg(rhs.reg.value);
            if (m==ZYDIS_MNEMONIC_MOV) out=src;
            else if (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) out=proof.combine(lhs,src,m==ZYDIS_MNEMONIC_SUB);
            else if (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3 &&
                    op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) out=proof.scale(src,op.ops[2].imm.value.u);
        } else if (rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const unsigned shift=rhs.imm.value.u&(width-1);
            if (m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR)
                out=proof.right(lhs,shift,m==ZYDIS_MNEMONIC_SAR);
            else if (m==ZYDIS_MNEMONIC_SHL) out=proof.scale(lhs,UINT64_C(1)<<shift);
            else if (m==ZYDIS_MNEMONIC_AND) out=proof.mask(lhs,rhs.imm.value.u);
        } else if (m==ZYDIS_MNEMONIC_LEA && rhs.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                   ins.address_width>=width && !rhs.mem.disp.value && rhs.mem.index!=ZYDIS_REGISTER_NONE) {
            const auto index=proof.scale(reg(rhs.mem.index,true),rhs.mem.scale);
            out=rhs.mem.base==ZYDIS_REGISTER_NONE ? index : proof.combine(reg(rhs.mem.base,true),index);
        }
        if (!out) return false;
        regs[*id]=out;
    }
    return false;
}

// Carry proven facts between nested Jcc arms. A zero fallback can be
// shared, but the other arm becomes a logical operand only for a true 0/1
// result. CMOV and bitwise operations cannot create short-circuit guards.
struct BranchResult {
    enum Kind { ValueResult, Zero, One, Boolean, Wrapped, And, Or, Bitwise } kind=ValueResult;
    std::string guard,active; // equivalent to guard ? active : 0
    ZydisRegister input=ZYDIS_REGISTER_NONE;
    guard_range::Test atom{};
    static ZydisRegister compared_register(const FunctionOp *op) {
        if (op && op->ins.operand_count_visible==2 && op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER) {
            const auto reg=op->ops[0].reg.value;
            if (op->ins.mnemonic==ZYDIS_MNEMONIC_CMP && op->ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
                return reg;
            if (op->ins.mnemonic==ZYDIS_MNEMONIC_TEST && op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op->ops[1].reg.value==reg) return reg;
        }
        return ZYDIS_REGISTER_NONE;
    }
    bool boolean() const { return kind!=ValueResult && kind!=Zero && kind!=One; }
    void observe(const Value &v,const FunctionOp *first,unsigned first_id) {
        // An upper bound of zero alone does not allow dropping a load
        // (for example, masking an input field with zero).
        if (!v.maximum && v.text=="0") kind=Zero;
        else if (v.literal && v.maximum==1) kind=One;
        else if (v.maximum<=1) {
            switch (v.predicate) {
            case Predicate::Comparison:
                kind=v.text.starts_with('(') && v.text.ends_with(')') ? Wrapped : Boolean;
                // SETcc can supply the second truth value directly. Only
                // CMP gets an ID, preserved by exact register copies.
                if (v.comparison==first_id && first->ins.mnemonic==ZYDIS_MNEMONIC_CMP) {
                    input=compared_register(first);
                    if (input!=ZYDIS_REGISTER_NONE) atom={v.branch,first->ops[1].imm.value.u};
                }
                break;
            case Predicate::And: kind=And; break;
            case Predicate::Or: kind=Or; break;
            case Predicate::Bitwise: kind=Bitwise; break;
            case Predicate::None: break;
            }
        }
    }
    void combine(const Comparison &cmp,ZydisMnemonic branch,const FunctionOp *previous,bool at_entry,
                 const std::string &predicate,
                 const BranchResult &left,const BranchResult &right,const std::string &yes,
                 const std::string &no,std::string &selected) {
        const bool zero=left.kind==Zero || right.kind==Zero;
        const auto fallback=zero ? Zero : One;
        const bool yes_fallback=left.kind==fallback, no_fallback=right.kind==fallback;
        if (yes_fallback==no_fallback) return;
        const auto &other=yes_fallback ? right : left;
        const auto &value=yes_fallback ? no : yes;
        if (!zero && !other.boolean()) return;
        // For && evaluate the second operand on the nonzero arm. For ||
        // accept the one arm immediately and leave the other arm lazy.
        const bool invert=zero ? yes_fallback : no_fallback;
        auto test=invert ? condition(cmp,branch,false,true).value_or("") : predicate;
        if (test.empty()) return;
        const auto reg=compared_register(previous);
        const guard_range::Test first{branch,cmp.test ? 0 : cmp.right.maximum,invert};
        if (zero && other.kind==One) {
            kind=Boolean;
            selected=std::move(test);
            // Only export an immediate CMP/TEST + Jcc at the arm entry.
            // A flag-preserving MOV on either side of the first branch
            // can change even an identically named register.
            if (at_entry) {
                input=reg;
                atom=first;
            }
        } else if (other.boolean()) {
            // A named byte can require bits8 even after MOVZX. Keep
            // its original storage interpretation on both comparisons.
            if (reg!=ZYDIS_REGISTER_NONE && reg==other.input && cmp.left.byte==ByteStorage::None) {
                const auto bits=cmp.left.width;
                if (auto merged=guard_range::merge(bits,first,other.atom,zero)) {
                    const Comparison folded{cmp.left,literal_value(bits,merged->limit),false};
                    if (auto pred=condition(folded,merged->branch,true)) {
                        kind=Boolean;
                        selected=std::move(*pred);
                        return;
                    }
                }
            }
            kind=zero ? And : Or;
            selected=std::move(test)+(zero ? " && " : " || ");
            if (other.kind==Wrapped) selected.append(value,1,value.size()-2);
            else selected+=other.kind==Boolean || other.kind==kind ? value : "("+value+")";
        } else if (!other.guard.empty()) {
            guard=std::move(test)+" && "+other.guard;
            active=other.active;
            selected="("+guard+" ? "+active+" : 0)";
        } else {
            guard=std::move(test);
            active=value;
        }
    }
};

// [xor eax,eax;] cmp word [arg1+off],imm; setz/setnz al; ret.
// CMP consumes 16 bits even for an encoded sign-extended imm8. A
// signed short promoted by C cannot equal the high unsigned literal.
bool word_equality_result(const FunctionCode &code,const State &s,const FunctionOp &set) {
    const auto &c=*s.cmp;
    if (c.test || c.left.width!=16 || !c.right.literal || c.right.width!=16 ||
        c.right.maximum<=INT16_MAX || !s.input_names || s.call ||
        (s.narrow_result!=8 && s.narrow_result!=32) || !code.bound || code.inferred ||
        code.fragment || code.windowed || code.overlap || code.has_targets || code.back_edge ||
        !code.jumps.empty() || !code.switches.empty() || !code.field_casts.empty()) return false;
    const auto frame=leaf_frame(code,s.entry);
    if (frame.count!=(s.narrow_result==8 ? 3u : 4u) || frame.restore!=s.restore) return false;
    const auto arg=s.input_names->parameter(s.entry,0);
    if (arg.bits!=64 || arg.reference || arg.name.empty() || arg.name=="u16" ||
        s.input_names->mixed_read_names() || !s.input_names->parameter(s.entry,1).name.empty()) return false;
    std::array<const FunctionOp*,4> body{};
    std::size_t n=0;
    std::uint64_t next=s.entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (n>=frame.count || (ins.raw.prefix_count && (ins.mnemonic!=ZYDIS_MNEMONIC_CMP ||
            ins.raw.prefix_count!=1 || ins.raw.prefixes[0].value!=0x66))) return false;
        body[n++]=&op;
    }
    if (n!=frame.count || next!=*code.bound || body[n-2]!=&set ||
        set.ops[0].reg.value!=ZYDIS_REGISTER_AL || body[n-1]->ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
        body[n-1]->ins.length!=1 || body[n-1]->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
    if (n==4 && (body[0]->ins.mnemonic!=ZYDIS_MNEMONIC_XOR ||
        body[0]->ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || body[0]->ops[0].reg.value!=ZYDIS_REGISTER_EAX ||
        body[0]->ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || body[0]->ops[1].reg.value!=ZYDIS_REGISTER_EAX))
        return false;
    const auto &cmp=*body[n-3];
    if (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP || cmp.ins.operand_count_visible!=2 ||
        cmp.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE ||
        (cmp.ops[1].imm.value.u & UINT16_MAX)!=c.right.maximum || !cmp.names) return false;
    // A directly bound scalar member of exactly this width is i16 or
    // u16. Project::name_values elides an exact u16 cast on u16.
    const auto &v=cmp.ops[0];
    const std::string_view field=cmp.names->field;
    return field.starts_with(arg.name) && field.substr(arg.name.size()).starts_with("->") &&
           field.find_first_of("[]().")==field.npos && !cmp.names->floating_bits &&
           v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==16 && v.actions==ZYDIS_OPERAND_ACTION_READ &&
           v.mem.type==ZYDIS_MEMOP_TYPE_MEM && v.mem.segment==ZYDIS_REGISTER_DS &&
           v.mem.base==(s.sysv ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RCX) &&
           v.mem.index==ZYDIS_REGISTER_NONE && v.mem.disp.value>=0;
}

// Each row of a short expression owns the instructions actually visited
// by its evaluator. Reads that become named temporaries are split out;
// when a branch is retried with local rows, discard its failed trial.
struct LeafSources {
    using Word=std::uint32_t;
    struct Part {std::size_t after,reads;};
    std::vector<Word> path;
    std::vector<Part> guards;

    void publish(std::span<const NativeLine> fields,std::vector<NativeSourceMap> &output) {
        NativeSourceMap group;
        std::size_t first=0,row=0;
        auto finish=[&] { group.ends.push_back(static_cast<Word>(group.rvas.size())); };
        auto emit=[&](Part part) {
            const auto begin=group.rvas.size();
            for (std::size_t i=0;i<part.reads;++i) {
                group.rvas.push_back(fields[row++].rva);
                finish();
            }
            const auto end=group.rvas.size();
            for (;first<part.after;++first) {
                const auto ip=path[first];
                if (std::find(group.rvas.begin()+begin,group.rvas.begin()+end,ip)==group.rvas.begin()+end)
                    group.rvas.push_back(ip);
            }
            finish();
            ++row;
        };
        for (auto guard:guards) {
            if (row+guard.reads+1>=fields.size()) return;
            emit(guard);
        }
        emit({path.size(),fields.empty() ? 0 : fields.size()-row-1});
        output.push_back(std::move(group));
    }
};

// Discard only a pure register copy completely overwritten by the
// immediately following instruction. A load can still trap. A copy
// reading the same parent must still see the first definition.
bool overwritten_slice(const FunctionCode &code,const FunctionOp &op,std::uint32_t after) {
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        op.ops[0].size>16 || (op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return false;
    // AL <- AL and AX <- AX preserve every bit (EAX <- EAX does not).
    if (op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        op.ops[1].reg.value==op.ops[0].reg.value) return true;
    auto it=code.ops.find(after);
    if (it==code.ops.end()) return false;
    const auto &next=it->second;
    if (next.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || next.incoming || next.non_branch_entry ||
        next.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (next.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER && next.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE))
        return false;
    const auto parent=[](ZydisRegister r) {return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);};
    const auto dest=parent(op.ops[0].reg.value);
    if (dest!=parent(next.ops[0].reg.value) || (next.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
        parent(next.ops[1].reg.value)==dest)) return false;
    return next.ops[0].reg.value==op.ops[0].reg.value ||
        (next.ops[0].size>=16 && next.ops[0].size>=op.ops[0].size);
}

std::optional<std::string> evaluate(const FunctionCode &code, std::uint32_t ip, State s, unsigned &fuel,
                                    unsigned depth,std::vector<NativeLine> *fields=nullptr,BranchResult *proof=nullptr,
                                    LeafSources *sources=nullptr) {
    if (depth > 6)
        return {};
    const FunctionOp *first=nullptr,*last=nullptr;
    const auto first_id=s.comparisons+1;
    while (fuel) {
        --fuel;
        const auto it = code.ops.find(ip);
        if (it == code.ops.end())
            return {};
        const auto &op = it->second;
        const auto *previous=last;
        last=&op;
        if (!first) first=last;
        const auto &ins = op.ins;
        const auto m = ins.mnemonic;
        const auto next = ip + ins.length;
        if (s.fixed_stack.enabled && !s.fixed_stack.step(op,ip,s.image->pe.subsystem)) {
            if (s.fixed_stack.second) return {}; // Do not publish a provisional pair on failed paths.
            s.fixed_stack.enabled=false;
        }
        if (&op==s.restore || &op==s.early_restore) {
            ip=next;
            continue;
        }
        if (sources && m!=ZYDIS_MNEMONIC_NOP && m!=ZYDIS_MNEMONIC_ENDBR64)
            sources->path.push_back(ip);
        if ((ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                               ZYDIS_ATTRIB_HAS_BRANCH_TAKEN | ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN)) ||
            ins.meta.branch_type == ZYDIS_BRANCH_TYPE_FAR)
            return {};
        if (s.unmodeled_flags && ins.cpu_flags && ins.cpu_flags->tested) return {};
        if ((m == ZYDIS_MNEMONIC_RET && !ins.operand_count_visible) || (s.call && ip==s.call->end)) {
            // A known width selects AL, AX or EAX even when a larger
            // register was written. Preserve widths of earlier reads.
            // Without it a partial write leaves the return value unknown.
            std::string result;
            if (s.narrow_result) {
                auto low=read_reg(s,s.narrow_result==8 ? ZYDIS_REGISTER_AL :
                                    s.narrow_result==16 ? ZYDIS_REGISTER_AX : ZYDIS_REGISTER_EAX);
                if (!low) return {};
                result=expression(*low);
                if (proof) proof->observe(*low,first,first_id);
            } else {
                if (s.regs[0].available!=64) return {};
                result=expression(s.regs[0]);
                if (proof) proof->observe(s.regs[0],first,first_id);
            }
            if (result.empty()) return {};
            if (s.reads.size()==s.bound_reads) return result;
            return finish_reads(s,std::move(result),ip,fields);
        }
        if (ins.meta.category == ZYDIS_CATEGORY_COND_BR || m == ZYDIS_MNEMONIC_JMP) {
            if (!op.direct) return {};
            if (*op.direct<next) {
                // A cold path can rejoin an earlier return or comparison.
                // A second visit to the same backward branch proves a cycle.
                if (s.call || code.overlap || s.backward_count==s.backward.size()) return {};
                for (unsigned i=0;i<s.backward_count;++i) if (s.backward[i]==ip) return {};
                s.backward[s.backward_count++]=ip;
            }
            if (m == ZYDIS_MNEMONIC_JMP) {
                ip = *op.direct;
                continue;
            }
            if (!s.cmp) return {};
            if (!s.call && s.reads.empty() && s.image && s.address_facts==&code) {
                // This proof requires a single register-only fallthrough
                // prefix. It cannot discard a load or an incoming edge.
                if (const auto taken=known_prefix(*s.image,code,ip)) {
                    ip=*taken ? *op.direct : next;
                    continue;
                }
            }
            // Bind only reads made before the first branch. A read in
            // either arm must stay inside that arm's lazy expression.
            const auto prior=s.bound_reads;
            const bool bind_reads=s.reads.size()!=prior;
            s.bound_reads=s.reads.size();
            const auto pred = condition(*s.cmp, m);
            if (!pred)
                return {};
            BranchResult left,right,combined;
            const auto split=sources ? sources->path.size() : 0;
            auto yes = evaluate(code, *op.direct, s, fuel, depth + 1,nullptr,&left,sources);
            const auto other=sources ? sources->path.size() : 0;
            auto no = evaluate(code, next, s, fuel, depth + 1,nullptr,&right,sources);
            // If one arm needs temporaries, first return from the other
            // arm. The guarded loads stay below the branch in their actual
            // execution order, including both source operands of a CMOV.
            // No parent load may cross this guard. The retry shares fuel
            // with the expression pass and publishes only complete rows.
            if (fields && yes.has_value()!=no.has_value() && fuel) {
                auto test=yes ? pred : condition(*s.cmp,m,false,true);
                const auto &early=yes ? *yes : *no;
                if (!test || test->size()+early.size()>240) return {};
                std::vector<NativeLine> later;
                if (sources) {
                    auto &path=sources->path;
                    if (yes) path.resize(other);
                    else path.erase(path.begin()+split,path.begin()+other);
                    sources->guards.push_back({path.size(),s.reads.size()-prior});
                }
                auto value=evaluate(code,yes ? next : *op.direct,s,fuel,depth+1,&later,nullptr,sources);
                if (!value || later.empty() || later.size()>14) return {};
                later.insert(later.begin(),NativeLine{ip,"if ("+*test+") return "+early});
                if (!bind_prefix(s,prior,s.reads.size(),later) || later.size()>15) return {};
                *value=later.back().text.substr(7);
                *fields=std::move(later);
                return value;
            }
            if (!yes || !no || yes->size() + no->size() + pred->size() > 500)
                return {};
            bool zero_arm=false;
            auto result=select_value(*s.cmp,m,*pred,*yes,*no,false,&zero_arm);
            if (!result) return {};
            if (bind_reads && !fields) {
                // A nested guard may inline its own read only in the
                // predicate. A value already loaded before the guard must
                // never move into just one of the selected arms.
                if (s.reads.size()!=prior+1 || pred->find(read_marker(prior))==pred->npos ||
                    !result->starts_with("("+*pred+" ? ")) return {};
                s.bound_reads=prior;
            }
            if (zero_arm) (m==ZYDIS_MNEMONIC_JZ ? left : right).kind=BranchResult::Zero;
            combined.combine(*s.cmp,m,previous,previous==first,*pred,left,right,*yes,*no,*result);
            if (proof) {
                if (bind_reads && !combined.guard.empty()) {
                    auto test=finish_reads(s,std::move(combined.guard),ip,nullptr);
                    if (!test) return {};
                    combined.guard=std::move(*test);
                }
                *proof=std::move(combined);
            }
            if (bind_reads) {
                if (fields) {
                    s.eager_reads=s.reads.size();
                    s.bound_reads=prior;
                }
                return finish_reads(s,std::move(*result),ip,fields);
            }
            return result;
        }
        if (m==ZYDIS_MNEMONIC_MUL || (m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==1)) {
            if (!division_tail(code,op,s,ip,fuel,sources ? &sources->path : nullptr)) return {};
            continue;
        }
        if (m==ZYDIS_MNEMONIC_DIV) {
            if (!constant_division(s,op)) return {};
            ip=next;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_CDQ || m==ZYDIS_MNEMONIC_CQO) {
            const auto div=code.ops.find(next);
            if (div!=code.ops.end() && div->second.ins.mnemonic==ZYDIS_MNEMONIC_IDIV) {
                if (!fuel || div->second.incoming ||
                    !constant_division(s,div->second,m==ZYDIS_MNEMONIC_CDQ ? 32u : 64u)) return {};
                --fuel;
                ip=next+div->second.ins.length;
                continue;
            }
        }
        if (m == ZYDIS_MNEMONIC_CMP || m == ZYDIS_MNEMONIC_TEST) {
            auto a=read_value(s,op,0,op.ops[0].size,ip);
            auto b=read_value(s,op,1,op.ops[0].size,ip);
            if (!a || !b)
                return {};
            // Unsigned SETcc compares the two physical bit patterns.
            // A copied input can be narrower after a zero extension. A
            // raw read or extracted high byte still uses the CMP width.
            if (s.return_order && m==ZYDIS_MNEMONIC_CMP && !s.reads.empty() && a->width==b->width &&
                (a->input_bits || b->input_bits) && !a->pending_bits && !b->pending_bits) {
                for (auto *v:{&*a,&*b}) {
                    if (v->literal) continue;
                    const auto bits=v->input_bits ? std::min<unsigned>(v->input_bits,v->width) : v->width;
                    v->text=cast(bits,low_term(*v,bits,0));
                }
            }
            s.cmp = Comparison{*a, *b, m == ZYDIS_MNEMONIC_TEST};
            if (m==ZYDIS_MNEMONIC_CMP) s.cmp->id=++s.comparisons;
        } else if (const auto cc = branch_for_select(m); cc != ZYDIS_MNEMONIC_INVALID) {
            if (!s.cmp || op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER) return {};
            const auto id = s.index(op.ops[0].reg.value);
            if ((m==ZYDIS_MNEMONIC_SETZ || m==ZYDIS_MNEMONIC_SETNZ) && word_equality_result(code,s,op))
                s.cmp->left.text=cast(16,s.cmp->left.text);
            const auto pred = condition(*s.cmp, cc);
            if (!id || !s.writable(*id) || !pred)
                return {};
            const auto old = read_reg(s, op.ops[0].reg.value);
            if (ins.operand_count_visible == 2) {
                auto rhs = read_value(s,op,1,op.ops[0].size,ip);
                if (!old || !rhs || op.ops[0].size < 32)
                    return {};
                const bool unbound=s.reads.size()>std::max(s.bound_reads,s.eager_reads);
                auto selected=select_value(*s.cmp,cc,*pred,rhs->text,old->text,unbound);
                if (!selected && fields && unbound) {
                    // A lazy ternary can only select locals once every
                    // possibly unselected memory operand has been read.
                    s.eager_reads=s.reads.size();
                    selected=select_value(*s.cmp,cc,*pred,rhs->text,old->text);
                }
                if (!selected) return {};
                s.regs[*id] = {std::move(*selected),op.ops[0].size,{},0,Atom,std::max(old->maximum,rhs->maximum)};
            } else {
                const auto &prior=s.regs[*id];
                const bool high=high_byte(op.ops[0].reg.value);
                const auto available=!high && !prior.high_only && prior.maximum<=UINT8_MAX ? prior.available : 8u;
                auto written=constant_set(*s.cmp,cc,available);
                if (!written) {
                    written=predicate_value(*pred,8,available,Predicate::Comparison);
                    written->comparison=s.cmp->id;
                    written->branch=cc;
                }
                if (high) write_high(s.regs[*id],std::move(*written));
                else if (prior.high_only) write_reg(s.regs[*id],std::move(*written),8);
                else s.regs[*id]=std::move(*written);
            }
            if (s.regs[*id].text.size() > 240)
                return {};
        } else if (m==ZYDIS_MNEMONIC_CDQ) {
            if (!division_cdq(s)) return {};
        } else if (auto ext=accumulator_extension(m); !ext.high && ext.source!=ZYDIS_REGISTER_NONE) {
            // CBW, CWDE and CDQE only change the accumulator. A partial
            // source cannot supply the missing bits of AX or EAX.
            const auto source=read_reg(s,ext.source);
            if (!source) return {};
            const auto bits=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,ext.destination);
            write_reg(s.regs[0],sign_extend(*source,bits),bits);
            if (s.regs[0].text.size()>240) return {};
        } else if (m != ZYDIS_MNEMONIC_NOP && m != ZYDIS_MNEMONIC_ENDBR64) {
            if (!ins.operand_count_visible || op.ops[0].type != ZYDIS_OPERAND_TYPE_REGISTER ||
                (op.ops[0].size != 8 && op.ops[0].size != 16 && op.ops[0].size != 32 && op.ops[0].size != 64))
                return {};
            auto reg = s.index(op.ops[0].reg.value);
            if (!reg || !s.writable(*reg)) return {};
            if (!s.call && overwritten_slice(code,op,next)) {
                if (sources) sources->path.pop_back();
                ip=next;
                continue;
            }
            // A correlated carry mask can only be updated when both
            // alternatives retain the same slice. The high-byte extraction
            // path does not carry that proof through a read-modify-write.
            if (high_byte(op.ops[0].reg.value) && s.regs[*reg].choice &&
                (op.ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_READ)) return {};
            auto v = compute(op,s,ip);
            if (!v || v->text.size() > 240)
                return {};
            // Capture the flag-producing value before another MOV or CMOV
            // replaces its register. ADD uses the old value, never a later
            // read of that register. ZF and SF still use the truncated sum.
            if (v->available>=op.ops[0].size && result_sets_zero_sign(ins,op.ops)) {
                if (s.cmp && (m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_NEG))
                    s.cmp->difference=*v;
                else if (m==ZYDIS_MNEMONIC_ADD) {
                    auto lhs=read_reg(s,op.ops[0].reg.value);
                    if (!lhs) return {};
                    s.cmp=Comparison{*v,std::move(*lhs),true,true,{},true};
                } else
                    s.cmp=Comparison{*v,{},true,true};
            }
            if (high_byte(op.ops[0].reg.value)) write_high(s.regs[*reg],std::move(*v));
            else write_reg(s.regs[*reg],std::move(*v),op.ops[0].size);
            if (s.regs[*reg].text.size() > 240) return {};
        }
        ip = next;
    }
    return {};
}
// Value of the low scalar lane. An untouched argument or an all-zero register
// can acquire a width on first use. "effects" identifies reads and FP operations
// which must appear exactly once in the expression.
struct Scalar {
    std::string text;
    unsigned bits=0, input=0;
    Precedence precedence=Atom;
    std::uint64_t effects=0, definitions=0;
    // When a conversion encloses this subtree, its operators must retain the
    // original precision, including intermediate roundings before the cast.
    std::string typed;
};
struct ScalarRegister { Scalar low; bool second_dword_zero=false; };

struct FloatMath {
    enum Operation { Unsupported, Move, Add, Sub, Mul, Div, Convert, FromInt, WidenPair, Fused, Extremum, Root } op=Unsupported;
    unsigned bits=0, source_bits=0, order=0;
    std::string_view name;
};
FloatMath float_math(ZydisMnemonic mnemonic, ZydisInstructionCategory category) {
    switch (mnemonic) {
#define FLOAT_PAIR(stem, op) case ZYDIS_MNEMONIC_##stem##SS: case ZYDIS_MNEMONIC_V##stem##SS: return {FloatMath::op,32,32}; \
    case ZYDIS_MNEMONIC_##stem##SD: case ZYDIS_MNEMONIC_V##stem##SD: return {FloatMath::op,64,64};
    FLOAT_PAIR(MOV,Move) FLOAT_PAIR(ADD,Add) FLOAT_PAIR(SUB,Sub) FLOAT_PAIR(MUL,Mul) FLOAT_PAIR(DIV,Div)
    FLOAT_PAIR(CVTSI2,FromInt)
#undef FLOAT_PAIR
    // Preserve the hardware operand order and its NaN/signed-zero rules.
    // In particular, MINSS is not C fminf.
    case ZYDIS_MNEMONIC_MINSS: case ZYDIS_MNEMONIC_VMINSS: return {FloatMath::Extremum,32,32,0,"minss"};
    case ZYDIS_MNEMONIC_MINSD: case ZYDIS_MNEMONIC_VMINSD: return {FloatMath::Extremum,64,64,0,"minsd"};
    case ZYDIS_MNEMONIC_MAXSS: case ZYDIS_MNEMONIC_VMAXSS: return {FloatMath::Extremum,32,32,0,"maxss"};
    case ZYDIS_MNEMONIC_MAXSD: case ZYDIS_MNEMONIC_VMAXSD: return {FloatMath::Extremum,64,64,0,"maxsd"};
    case ZYDIS_MNEMONIC_SQRTSS: case ZYDIS_MNEMONIC_VSQRTSS: return {FloatMath::Root,32,32,0,"sqrtss"};
    case ZYDIS_MNEMONIC_SQRTSD: case ZYDIS_MNEMONIC_VSQRTSD: return {FloatMath::Root,64,64,0,"sqrtsd"};
    case ZYDIS_MNEMONIC_CVTSD2SS: case ZYDIS_MNEMONIC_VCVTSD2SS: return {FloatMath::Convert,32,64};
    case ZYDIS_MNEMONIC_CVTSS2SD: case ZYDIS_MNEMONIC_VCVTSS2SD: return {FloatMath::Convert,64,32};
    case ZYDIS_MNEMONIC_CVTPS2PD: case ZYDIS_MNEMONIC_VCVTPS2PD: return {FloatMath::WidenPair,64,32};
    default: break;
    }
    if (category!=ZYDIS_CATEGORY_VFMA) return {};
    std::string_view name=ZydisMnemonicGetString(mnemonic);
    const unsigned bits=name.ends_with("ss") ? 32 : name.ends_with("sd") ? 64 : 0;
    if (!bits || name.size()<8) return {};
    name.remove_suffix(2);
    const unsigned order=name.ends_with("132") ? 132 : name.ends_with("213") ? 213 : name.ends_with("231") ? 231 : 0;
    if (!order) return {};
    name.remove_suffix(3);
    if (name=="vfmadd") return {FloatMath::Fused,bits,bits,order,"fma"};
    if (name=="vfmsub") return {FloatMath::Fused,bits,bits,order,"fmsub"};
    if (name=="vfnmadd") return {FloatMath::Fused,bits,bits,order,"fnmadd"};
    if (name=="vfnmsub") return {FloatMath::Fused,bits,bits,order,"fnmsub"};
    return {};
}

int scalar_register(const ZydisDecodedOperand &v,bool sysv=false) {
    if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || v.reg.value<ZYDIS_REGISTER_XMM0 ||
        v.reg.value>(sysv ? ZYDIS_REGISTER_XMM7 : ZYDIS_REGISTER_XMM5))
        return -1;
    return v.reg.value-ZYDIS_REGISTER_XMM0;
}
bool same_register(const ZydisDecodedOperand &a,const ZydisDecodedOperand &b) {
    return a.type==ZYDIS_OPERAND_TYPE_REGISTER && b.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value;
}
std::string float_type(unsigned bits) { return bits==32 ? "f32" : "f64"; }
const std::string &float_text(const Scalar &v,bool typed) { return typed && !v.typed.empty() ? v.typed : v.text; }
std::string float_term(const Scalar &v, unsigned precedence,bool typed) {
    const auto &text=float_text(v,typed);
    return v.precedence<precedence ? "("+text+")" : text;
}

struct FloatState {
    State integers;
    const Project *types=nullptr;
    std::uint32_t entry=0;
    std::array<std::uint64_t,9> definitions{};
    std::array<unsigned,9> integer_inputs{0,1,2,4,8};
    std::array<ScalarRegister,8> regs;
    std::array<unsigned,8> argument_bits{};
    std::uint64_t required=0;
    unsigned used_integers=0;
    std::array<std::uint64_t,2> secondary_writers{};
    std::uint64_t secondary_definitions=0;
    bool ordered=false, file_constants=false, watch_secondary=false;
    // The ordered program binds every observable step before reuse.
    bool materialized=false;

    explicit FloatState(bool sysv) : integers(sysv) {
        if (sysv) integer_inputs.fill(0);
        for (unsigned i=0;i<(sysv ? 8u : 4u);++i)
            regs[i].low={sysv ? "xmm"+std::to_string(i) : "arg"+std::to_string(i+1),0,i+1};
    }
    int xmm(const ZydisDecodedOperand &v) const { return scalar_register(v,integers.sysv); }
    std::uint64_t secondary() const { return secondary_writers[0] | secondary_writers[1]; }
    void write_xmm(unsigned dst,ScalarRegister value,const FunctionOp &op,std::uint64_t bit) {
        regs[dst]=std::move(value);
        if (!watch_secondary || dst!=1 || !(op.ops[0].actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) return;
        // Track actual low-dword definitions, not a source-level return type.
        const auto affected=xmm_write(op.ins,op.ops,3).affected;
        if (affected) secondary_definitions|=bit;
        for (unsigned i=0;i<secondary_writers.size();++i)
            if (affected&(1u<<i)) secondary_writers[i]=bit;
    }

    static bool source_name(std::string_view name) {
        if (name.empty() || name.size()>32) return false;
        // Keep temporary and unresolved input names unambiguous.
        for (std::string_view prefix:{"v","arg","xmm"})
            if (name.size()>prefix.size() && name.starts_with(prefix) &&
                name.find_first_not_of("0123456789",prefix.size())==name.npos) return false;
        return true;
    }
    std::string_view direct_field(const FunctionOp &op,const ZydisDecodedOperand &v,unsigned bits) const {
        if (!types || !op.names || op.names->floating_bits!=bits ||
            v.mem.index!=ZYDIS_REGISTER_NONE || op.names->field.size()>48) return {};
        const auto id=slot(v.mem.base);
        if (!id) return {};
        // A load through a pointer loaded earlier must retain its own
        // read marker. Only a direct 64-bit input can use a member name.
        const auto &base=integers.regs[*id];
        if (base.width!=64 || base.text.size()!=4 || !base.text.starts_with("arg") ||
            base.text[3]<'1' || base.text[3]>'6') return {};
        const auto input=types->parameter(entry,base.text[3]-'1');
        const std::string_view field=op.names->field;
        if (input.bits!=64 || !source_name(input.name) || !field.starts_with(input.name) ||
            !field.substr(input.name.size()).starts_with(input.reference ? "." : "->")) return {};
        return field;
    }

    bool move_integer(std::uint32_t ip,const FunctionOp &op,std::uint64_t bit) {
        if (op.ins.operand_count_visible!=2 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            (op.ops[0].size!=32 && op.ops[0].size!=64)) return false;
        const auto dst=slot(op.ops[0].reg.value);
        if (!dst || !integers.writable(*dst)) return false;
        const auto &source=op.ops[1];
        const auto src=source.type==ZYDIS_OPERAND_TYPE_REGISTER ? slot(source.reg.value) : std::nullopt;
        const auto m=op.ins.mnemonic;
        const bool zero=(m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) && same_register(op.ops[0],source);
        if (!zero && (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
                      m!=ZYDIS_MNEMONIC_MOVSXD)) return false;
        auto deps=src && !zero ? definitions[*src] : 0;
        auto inputs=src && !zero ? integer_inputs[*src] : 0;
        if (source.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // Keep a pointer read as a load, even when its address is a
            // file-backed global. A bare RIP-relative pointer is not a constant.
            if (m!=ZYDIS_MNEMONIC_MOV || source.size!=64 || op.ins.address_width!=64) return false;
            for (const auto reg:{source.mem.base,source.mem.index}) {
                if (reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RIP) continue;
                const auto id=slot(reg);
                if (!id) return false;
                deps|=definitions[*id];
                inputs|=integer_inputs[*id];
            }
        } else if (!src && source.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
        auto value=compute(op,integers,ip);
        if (!value || value->text.size()>100) return false;
        definitions[*dst]=bit | deps;
        integer_inputs[*dst]=inputs;
        integers.regs[*dst]=std::move(*value);
        required|=bit;
        return true;
    }

    bool integer_input(unsigned id,Scalar &v) {
        const auto inputs=integer_inputs[id];
        for (unsigned i=0;i<4;++i) if ((inputs&(1u<<i)) && argument_bits[i]) return false;
        used_integers|=inputs;
        v.definitions|=definitions[id];
        return true;
    }

    std::optional<Scalar> read(const Image &image,std::uint32_t ip,const FunctionOp &op,unsigned index,
                               unsigned bits,std::uint64_t bit) {
        const auto &v=op.ops[index];
        if (const auto id=xmm(v); id>=0) {
            auto value=regs[id].low;
            if (value.text.empty() || (value.bits && value.bits!=bits)) return {};
            if (value.input) {
                const unsigned i=value.input-1;
                if ((used_integers&(1u<<i)) || (argument_bits[i] && argument_bits[i]!=bits)) return {};
                argument_bits[i]=bits;
                const auto name=types ? types->floating_parameter(entry,i,bits) : std::string_view{};
                if (source_name(name)) value.text=name;
                else if (integers.sysv) value.text="xmm"+std::to_string(i)+"."+float_type(bits);
                else value.typed=float_type(bits)+"("+value.text+")";
            }
            if (!value.bits && !value.input) value.text=bits==32 ? "0.0f" : "0.0";
            value.bits=bits;
            if (id==1 && bits==64) value.definitions|=secondary();
            return value;
        }
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=bits || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            op.ins.address_width!=64 || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS) return {};
        required|=bit;
        Scalar value{"",bits,0,Atom,bit};
        if (!integers.sysv && v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE && v.mem.segment==ZYDIS_REGISTER_SS &&
            v.mem.disp.value>=40 && !(v.mem.disp.value%8)) {
            const auto name=types ? types->win64_stack_float(entry,v.mem.disp.value,bits) : std::string_view{};
            if (source_name(name)) {
                value.text=name;
                return value;
            }
            value.text="arg"+std::to_string(v.mem.disp.value/8);
            value.typed=float_type(bits)+"("+value.text+")";
            return value;
        }
        if (auto target=xref::static_address(image,ip,op.ins,v)) {
            if (auto literal=image.float_literal(*target,bits,true)) {
                if (literal->find_first_of(".eE")==std::string::npos) *literal+=".0";
                if (bits==32) *literal+="f";
                value.text=std::move(*literal);
                file_constants=true;
                return value;
            }
            value.text=float_type(bits)+"[image+0x"+hex_rva(*target)+"]";
        } else {
            for (const auto reg:{v.mem.base,v.mem.index}) {
                if (reg==ZYDIS_REGISTER_NONE || (integers.sysv && reg==ZYDIS_REGISTER_RSP)) continue;
                const auto id=slot(reg);
                if (!id || !integer_input(*id,value)) return {};
            }
            const auto addr=address(integers,op,true,index);
            if (!addr) return {};
            if (const auto name=direct_field(op,v,bits); !name.empty()) value.text=name;
            else value.text=float_type(bits)+"["+low_term(*addr,64,0)+"]";
        }
        return value;
    }

    std::optional<Scalar> signed_integer(const ZydisDecodedOperand &v,unsigned bits) {
        if (v.type!=ZYDIS_OPERAND_TYPE_REGISTER || (v.size!=32 && v.size!=64)) return {};
        const auto id=slot(v.reg.value);
        if (!id || integers.regs[*id].text.empty()) return {};
        const auto &original=integers.regs[*id];
        Scalar result{"",bits};
        if (!integer_input(*id,result)) return {};
        // A prior 32-bit register write zero-extended the input to CVTSI2Sx r64.
        const auto n=original.width<v.size ? original.text : cast(v.size,low_term(original,v.size,0),true);
        result.text=float_type(bits)+"("+n+")";
        return result;
    }

    bool step(const Image &image,std::uint32_t ip,const FunctionOp &op,std::uint64_t bit) {
        const auto &ins=op.ins;
        const auto count=ins.operand_count_visible;
        if (count<2 || count>3) return false;
        const auto dst=xmm(op.ops[0]);
        if (dst<0) return move_integer(ip,op,bit);
        const unsigned last=count-1, first=count==3 ? 1 : 0;
        const auto high=xmm(op.ops[first]);
        bool second_zero=high>=0 && regs[high].second_dword_zero;
        if (xmm_full_copy(ins)) {
            const int src=xmm(op.ops[last]);
            if (count!=2 || src<0) return false;
            auto next=regs[src];
            if (src==1 && next.low.bits==64) next.low.definitions|=secondary();
            write_xmm(dst,std::move(next),op,bit);
            return true;
        }
        if (same_register(op.ops[first],op.ops[last]) && xmm_write(ins,op.ops,15).zero==15) {
            write_xmm(dst,{{"0"},true},op,bit);
            return true;
        }
        const auto math=float_math(ins.mnemonic,ins.meta.category);
        if (math.op==FloatMath::Unsupported) return false;
        if (math.op==FloatMath::WidenPair) {
            const auto src=xmm(op.ops[last]);
            if (src<0 || !regs[src].second_dword_zero) return false;
        }
        auto result=math.op==FloatMath::FromInt ? signed_integer(op.ops[last],math.bits) :
            read(image,ip,op,last,math.source_bits,bit);
        if (!result) return false;
        if (math.op==FloatMath::Move) {
            if (count==2 && op.ops[last].type==ZYDIS_OPERAND_TYPE_MEMORY) second_zero=true;
        } else {
            if (math.op==FloatMath::Convert || math.op==FloatMath::WidenPair) {
                result->text=float_type(math.bits)+"("+float_text(*result,true)+")";
                result->typed.clear();
                result->precedence=Atom;
            } else if (math.op==FloatMath::Root) {
                result->text=std::string(math.name)+"("+float_text(*result,false)+")";
                result->typed.clear();
                result->precedence=Atom;
            } else if (math.op!=FloatMath::FromInt) {
                auto lhs=read(image,ip,op,first,math.bits,bit);
                if (!lhs || (!materialized && (lhs->effects&result->effects))) return false;
                if (math.op==FloatMath::Fused) {
                    if (count!=3) return false;
                    auto acc=read(image,ip,op,0,math.bits,bit);
                    if (!acc || (!materialized && (acc->effects&(lhs->effects|result->effects)))) return false;
                    const Scalar *a=&*acc,*b=&*result,*c=&*lhs;
                    if (math.order==213) { a=&*lhs; b=&*acc; c=&*result; }
                    if (math.order==231) { a=&*lhs; b=&*result; c=&*acc; }
                    const auto fused=[&](bool typed) {
                        return std::string(math.name)+(math.bits==32 ? "f(" : "(")+float_text(*a,typed)+", "+
                            float_text(*b,typed)+", "+float_text(*c,typed)+")";
                    };
                    auto typed=fused(true);
                    result->text=fused(false);
                    result->typed=std::move(typed);
                    result->effects|=acc->effects;
                    result->definitions|=acc->definitions;
                    result->precedence=Atom;
                    second_zero=regs[dst].second_dword_zero;
                } else if (math.op==FloatMath::Extremum) {
                    result->text=std::string(math.name)+"("+float_text(*lhs,false)+", "+float_text(*result,false)+")";
                    result->typed.clear();
                    result->precedence=Atom;
                } else {
                    const auto precedence=math.op==FloatMath::Add || math.op==FloatMath::Sub ? Sum : Product;
                    const char *symbol=math.op==FloatMath::Add ? " + " : math.op==FloatMath::Sub ? " - " :
                                       math.op==FloatMath::Mul ? " * " : " / ";
                    const auto binary=[&](bool typed) {
                        return float_term(*lhs,precedence,typed)+symbol+float_term(*result,precedence+1,typed);
                    };
                    auto typed=binary(true);
                    result->text=binary(false);
                    result->typed=std::move(typed);
                    result->precedence=precedence;
                }
                result->effects|=lhs->effects;
                result->definitions|=lhs->definitions;
            }
            result->input=0;
            result->bits=math.bits;
            result->effects|=bit;
            required|=bit;
        }
        if (result->text.size()>320 || result->typed.size()>600) return false;
        // A multi-read expression can have observations on both sides
        // of an arithmetic instruction. Bind each such step in machine
        // order, so neither a load nor a rounding moves past another.
        if (ordered && (result->effects&bit)) {
            if (!materialized && integers.reads.size()>=8) return false;
            const auto marker=read_marker(integers.reads.size());
            integers.reads.push_back({ip,float_text(*result,true)});
            result->text=marker;
            result->typed.clear();
            result->precedence=Atom;
        }
        write_xmm(dst,{std::move(*result),math.bits==32 && second_zero},op,bit);
        return true;
    }
};
} // namespace

bool comparison_supported(const FunctionOp &op,ZydisMnemonic branch) {
    const bool zero=op.ins.mnemonic==ZYDIS_MNEMONIC_CMP &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !op.ops[1].imm.value.u;
    return relation(op.ins.mnemonic==ZYDIS_MNEMONIC_TEST || zero,branch).op!=nullptr;
}

std::optional<std::string> comparison_condition(ZydisMnemonic operation, ZydisMnemonic branch, unsigned bits,
                                                std::string left, std::string right,
                                                std::optional<std::uint64_t> immediate,bool inverse) {
    Value rhs{std::move(right),bits};
    if (immediate) {
        rhs.literal=true;
        rhs.maximum=*immediate & width_mask(bits);
    }
    return condition({{std::move(left), bits}, std::move(rhs), operation == ZYDIS_MNEMONIC_TEST}, branch,true,inverse);
}

std::optional<std::string> evaluate_call_tail(const FunctionCode &code,const CallFrame &frame,
                                              bool sysv,std::vector<NativeLine> &fields) {
    State state(sysv);
    state.call=&frame;
    if (frame.caller_bits<64) state.narrow_result=frame.caller_bits;
    for (auto &value:state.regs) value={};
    for (unsigned i=1;i<frame.surviving.size();++i) {
        const auto id=slot(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+i));
        if (id && frame.surviving[i]) state.regs[*id].text="arg"+std::to_string(frame.surviving[i]);
    }
    state.regs[0]={"v0",frame.result_bits};
    unsigned fuel=64;
    return evaluate(code,frame.first,std::move(state),fuel,0,&fields);
}

bool independent_result(const FunctionCode &code,bool include_jumps,bool include_conditions) {
    // Some native ABIs return a pair in RAX and RDX. Retain independent
    // writes to RDX even when the compiler computes RAX afterwards.
    const auto is_rdx=[](ZydisRegister r) {
        return ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r)==ZYDIS_REGISTER_RDX;
    };
    for (auto it=code.ops.begin(); it!=code.ops.end(); ++it) {
        const auto terminal=it->second.ins.mnemonic;
        if ((terminal!=ZYDIS_MNEMONIC_RET && !(include_jumps && terminal==ZYDIS_MNEMONIC_JMP) &&
             !(include_conditions && it->second.ins.meta.category==ZYDIS_CATEGORY_COND_BR)) ||
            it==code.ops.begin()) continue;
        auto prior=it;
        while (prior!=code.ops.begin()) {
            const auto next=prior--;
            const auto &op=prior->second;
            if (prior->first+op.ins.length!=next->first) break;
            const auto category=op.ins.meta.category;
            if (category==ZYDIS_CATEGORY_RET || category==ZYDIS_CATEGORY_CALL ||
                category==ZYDIS_CATEGORY_COND_BR || category==ZYDIS_CATEGORY_UNCOND_BR) break;
            // A full-width divide consumes EDX/RDX as the upper half
            // of the dividend. Its preparation is not a second result.
            if ((op.ins.mnemonic==ZYDIS_MNEMONIC_DIV || op.ins.mnemonic==ZYDIS_MNEMONIC_IDIV) &&
                op.ins.operand_width>=32) break;
            bool read=false;
            for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
                const auto &v=op.ops[i];
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && is_rdx(v.reg.value)) {
                    if (v.actions & ZYDIS_OPERAND_ACTION_MASK_WRITE) return true;
                    read |= (v.actions & ZYDIS_OPERAND_ACTION_MASK_READ)!=0;
                } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY)
                    read |= is_rdx(v.mem.base) || is_rdx(v.mem.index);
            }
            if (read || op.incoming) break;
        }
    }
    return false;
}

// Require a single straight-line CMP and a boolean result. Do not
// change one branch or the condition of a selection whose selected
// values might separately depend on missing extensions.
static bool returns_order(const FunctionCode &code,const LeafFrame &frame,std::uint32_t entry) {
    if (frame.count<3 || frame.early_restore || code.inferred || code.fragment || code.windowed ||
        code.overlap || !code.bound || code.has_targets || code.back_edge ||
        !code.jumps.empty() || !code.switches.empty()) return false;
    enum Step { Inputs, Compare, Set, Extend, Done } step=Inputs;
    std::uint64_t next=entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || ins.address_width!=64) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        // Permit an operand-size prefix for a word and a final REX.
        for (unsigned i=0;i<ins.raw.prefix_count;++i) {
            const auto p=ins.raw.prefixes[i].value;
            if (!i && p==0x66 && ins.operand_count_visible && op.ops[0].size==16) continue;
            if (i+1!=ins.raw.prefix_count || (p&0xf0)!=0x40) return false;
        }
        const auto m=ins.mnemonic;
        if (step==Inputs) {
            if (m==ZYDIS_MNEMONIC_CMP) step=Compare;
            else if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX &&
                     !(m==ZYDIS_MNEMONIC_XOR && op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       op.ops[0].reg.value==op.ops[1].reg.value)) return false;
        } else if (step==Compare) {
            if ((m!=ZYDIS_MNEMONIC_SETB && m!=ZYDIS_MNEMONIC_SETNB &&
                 m!=ZYDIS_MNEMONIC_SETBE && m!=ZYDIS_MNEMONIC_SETNBE) ||
                op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_AL)
                return false;
            step=Set;
        } else if (step==Set && m==ZYDIS_MNEMONIC_MOVZX &&
                   op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_EAX &&
                   op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].reg.value==ZYDIS_REGISTER_AL)
            step=Extend;
        else if ((step==Set || step==Extend) && m==ZYDIS_MNEMONIC_RET && ins.length==1)
            step=Done;
        else return false;
    }
    return step==Done && next==*code.bound;
}

// Zero-extension survives a single exact scale before RET. Even if
// IMUL uses RAX, it consumes the low unsigned word, not u64(i16).
static bool scaled_word_result(const FunctionCode &code,const LeafFrame &frame,const State &s,unsigned width) {
    if (frame.count!=3 || frame.early_restore || (width!=32 && width!=64) || !code.bound ||
        code.inferred || code.fragment || code.windowed || code.overlap || code.has_targets ||
        code.back_edge || !code.jumps.empty() || !code.switches.empty() || !code.field_casts.empty()) return false;
    std::array<const FunctionOp*,3> ops{};
    unsigned n=0;
    std::uint64_t next=s.entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return || ins.address_width!=64 ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (n>=ops.size()) return false;
        ops[n++]=&op;
    }
    if (n!=ops.size() || next!=*code.bound) return false;
    const auto &load=*ops[0], &mul=*ops[1];
    const auto &ret=ops[2]->ins;
    if (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || load.ins.operand_count_visible!=2 ||
        load.ins.raw.prefix_count || !load.names || load.names->floating_bits ||
        load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || load.ops[0].reg.value!=ZYDIS_REGISTER_EAX ||
        mul.ins.mnemonic!=ZYDIS_MNEMONIC_IMUL || mul.ins.operand_count_visible!=3 ||
        mul.ins.raw.prefix_count!=unsigned(width==64) || (width==64 && mul.ins.raw.prefixes[0].value!=0x48) ||
        ret.mnemonic!=ZYDIS_MNEMONIC_RET || ret.length!=1 ||
        ret.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
    const auto reg=width==64 ? ZYDIS_REGISTER_RAX : ZYDIS_REGISTER_EAX;
    for (unsigned i=0;i<2;++i)
        if (mul.ops[i].type!=ZYDIS_OPERAND_TYPE_REGISTER || mul.ops[i].reg.value!=reg) return false;
    // A positive scale and every possible input fit even the signed
    // int used for C promotions. Do not change wrapping products.
    const auto &k=mul.ops[2];
    if (k.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE || (k.size!=8 && k.size!=32) || !k.imm.value.u ||
        (k.size==8 && k.imm.value.u>INT8_MAX) || k.imm.value.u>INT32_MAX/UINT16_MAX) return false;
    const auto arg=s.input_names->parameter(s.entry,0);
    if (arg.bits!=64 || arg.reference || arg.name.empty() || arg.name=="u16" || arg.name=="u64" ||
        s.input_names->mixed_read_names() || !s.input_names->parameter(s.entry,1).name.empty()) return false;
    const std::string_view field=load.names->field;
    const auto &v=load.ops[1];
    return field.starts_with(arg.name) && field.substr(arg.name.size()).starts_with("->") &&
           field.find_first_of("[]().")==field.npos && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
           v.size==16 && v.actions==ZYDIS_OPERAND_ACTION_READ && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
           v.mem.segment==ZYDIS_REGISTER_DS && v.mem.base==(s.sysv ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RCX) &&
           v.mem.index==ZYDIS_REGISTER_NONE && v.mem.disp.value>=0;
}

// A one-byte comparison (e.g. memcmp(..., 1)) can compile to two
// zero-extended reads followed by a dword difference. Preserve both
// extensions: ff - 01 gives 254, not 0xfffffffe from signed bytes.
// Keep the two read markers distinct; the pointers need not be disjoint.
static bool byte_difference(const FunctionCode &code,const LeafFrame &frame,const State &s) {
    if (s.narrow_result!=32 || frame.count!=4 || frame.early_restore || !code.bound || !s.image ||
        code.inferred || code.fragment || code.windowed || code.overlap || code.has_targets ||
        code.back_edge || !code.jumps.empty() || !code.switches.empty() || !code.field_casts.empty() ||
        code.ops.size()!=(frame.restore ? 7u : 4u) || s.input_names->mixed_read_names() ||
        !s.input_names->parameter(s.entry,2).name.empty()) return false;
    std::array<const FunctionOp*,4> body{};
    unsigned n=0;
    std::uint64_t next=s.entry;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=next || op.incoming || op.non_branch_entry || op.no_return || ins.address_width!=64 ||
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return false;
        next+=ins.length;
        if (ip<frame.body || &op==frame.restore) continue;
        if (n>=body.size() || ins.raw.prefix_count) return false;
        body[n++]=&op;
    }
    if (next!=*code.bound || n!=body.size() || body[3]->ins.mnemonic!=ZYDIS_MNEMONIC_RET ||
        body[3]->ins.length!=1 || body[3]->ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
    const auto &sub=*body[2];
    if (sub.ins.mnemonic!=ZYDIS_MNEMONIC_SUB || sub.ins.operand_count_visible!=2 ||
        sub.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || sub.ops[0].reg.value!=ZYDIS_REGISTER_EAX ||
        sub.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (sub.ops[1].reg.value!=ZYDIS_REGISTER_ECX && sub.ops[1].reg.value!=ZYDIS_REGISTER_EDX)) return false;
    // The first load writes only the accumulator. Thus both address
    // registers still carry their entry values when used, even if the
    // second load itself overwrites one of those registers.
    // Map those reads to the ABI pointers in either order; neither
    // the reads nor the noncommutative SUB are reordered.
    const auto first=s.sysv ? ZYDIS_REGISTER_RDI : ZYDIS_REGISTER_RCX;
    const auto second=s.sysv ? ZYDIS_REGISTER_RSI : ZYDIS_REGISTER_RDX;
    if (body[0]->ins.operand_count_visible!=2 || body[0]->ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY)
        return false;
    const bool reversed=body[0]->ops[1].mem.base==second;
    for (unsigned i=0;i<2;++i) {
        const auto &load=*body[i];
        if (load.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX || load.ins.operand_count_visible!=2 ||
            load.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || load.ops[0].reg.value!=sub.ops[i].reg.value ||
            !load.names || load.names->floating_bits) return false;
        const auto index=reversed ? 1-i : i;
        const auto arg=s.input_names->parameter(s.entry,index);
        const std::string_view field=load.names->field;
        const auto base=index ? second : first;
        const auto &v=load.ops[1];
        if (arg.bits!=64 || arg.reference || arg.name.empty() || arg.name=="u8" || arg.name=="u32" ||
            !field.starts_with(arg.name) || !field.substr(arg.name.size()).starts_with("->") ||
            field.find_first_of("[]().")!=field.npos || v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=8 ||
            v.actions!=ZYDIS_OPERAND_ACTION_READ || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base!=base || v.mem.index!=ZYDIS_REGISTER_NONE ||
            v.mem.disp.value<0) return false;
    }
    const auto owner=s.image->function_home(s.entry);
    return owner && owner->first==s.entry && owner->second==*code.bound;
}

std::optional<std::string> leaf_return(FunctionCode &code, std::uint32_t entry,bool sysv,
                                       std::vector<NativeLine> &fields,const Image *image,unsigned declared_width,
                                       std::vector<NativeSourceMap> *sources) {
    if (!code.partial.empty() || code.ops.size()>64 || independent_result(code)) return {};
    const auto *types=code.automatic_types ? code.automatic_types.get() : (image ? image->project.get() : nullptr);
    const auto *named=types && std::any_of(code.ops.begin(),code.ops.end(),[](const auto &row) {
        const auto m=row.second.ins.mnemonic;
        return m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SHL;
    }) && types->typed(entry) ? types : nullptr;
    if (image && std::any_of(code.ops.begin(),code.ops.end(),[](const auto &row) {
            const auto &op=row.second;
            return (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && frame_slot(op.ops[0],op.ins.address_width)) ||
                   (op.ins.operand_count_visible>=2 && frame_slot(op.ops[1],op.ins.address_width) &&
                    op.ops[1].mem.base==ZYDIS_REGISTER_RBP);
        })) {
        if (const auto frame=ScalarFrame::find(code,*image,entry)) {
            ScalarSlots locals{*frame,types,entry,State(sysv,named,entry)};
            NativeSourceMap trace;
            if (auto result=locals.run(*image,code,declared_width,fields,sources ? &trace : nullptr)) {
                if (sources) sources->push_back(std::move(trace));
                return result;
            }
        }
    }
    unsigned fuel = 128;
    const auto frame=leaf_frame(code,entry,image);
    // This straight-line form has no shifts. Reuse the scalar input
    // widths already tracked for shifts without enabling new consumers.
    const bool order_result=declared_width && types && types->typed(entry) && returns_order(code,frame,entry);
    State state(sysv,order_result ? types : named,entry);
    if (image && !code.ops.empty() && code.ops.begin()->first==entry) state.address_facts=&code;
    state.return_order=order_result;
    state.restore=frame.restore;
    state.early_restore=frame.early_restore;
    state.image=image;
    if (image && types && declared_width==32 && frame.body==entry &&
        dead_win64_stack_read(*image,code,entry,*types)) {
        state.dead_stack_read=true;
        // Preserve existing annotated results before admitting independently tracked reads.
        state.eager_reads=1;
    } else if (image && frame.body==entry && !frame.restore && !frame.early_restore &&
               (declared_width==0 || declared_width==32) && trace_fixed_win64_reads(*image,code,entry)) {
        const auto *typed=types && types->typed(entry) ? types : nullptr;
        bool safe=!typed || (declared_width==32 && !typed->mixed_read_names());
        if (typed) for (unsigned i=0;;++i) {
            const auto name=typed->parameter(entry,i).name;
            if (name.empty()) break;
            if (name=="entry_rsp") {safe=false;break;}
        }
        if (safe) {
            state.fixed_stack.enabled=true;
            state.fixed_stack.types=typed;
            state.fixed_stack.next=entry;
            state.fixed_stack.end=*code.bound;
        }
    }
    state.high_word=types && high_word_result(code,frame,entry,declared_width,*types,sysv);
    // Limit stack parameter names to complete, unframed integer leaves.
    // The evaluator rejects calls, stores and writes to RSP. Its use
    // after a call or for an untyped leaf must keep raw stack addresses.
    if (sysv && image && declared_width && !frame.restore && !code.fragment &&
        !code.overlap && !code.has_targets && !code.ops.empty() && code.ops.begin()->first==entry) {
        state.sysv_inputs=types;
    }
    state.guarded_bytes=declared_width==32 && image && types && types->typed(entry) &&
                        guarded_byte_return(code,*image,*types,frame,entry);
    state.input_names=code.automatic_types.get();
    if (!state.input_names && image && image->project && image->project->typed(entry))
        state.input_names=image->project.get();
    if (declared_width<64) state.narrow_result=declared_width;
    state.direct_zx=state.input_names && (direct_zero_extension(code,frame,entry,declared_width) ||
                                          scaled_word_result(code,frame,state,declared_width) ||
                                          byte_difference(code,frame,state));
    if (!sources) return evaluate(code,frame.body,std::move(state),fuel,0,&fields);
    LeafSources path;
    auto result=evaluate(code,frame.body,std::move(state),fuel,0,&fields,nullptr,&path);
    if (result) path.publish(fields,*sources);
    return result;
}

namespace {
// [MOV reg,[p];] BSWAP reg; MOV [p],reg; RET.  Keep the physical
// destination visible: it may be EAX/RAX, but it need not be a return
// value. A byte permutation proves neither an integer nor a float type.
std::vector<NativeLine> swapped_store(const FunctionCode &code,std::uint32_t entry,bool sysv) {
    if (code.ops.size()<3 || code.ops.size()>5 || code.inferred || code.fragment || code.windowed ||
        code.overlap || !code.bound || code.back_edge || !code.jumps.empty() || !code.switches.empty()) return {};
    const auto ret=std::prev(code.ops.end()),store=std::prev(ret),swap=std::prev(store);
    const auto &op=swap->second;
    if (op.ins.mnemonic!=ZYDIS_MNEMONIC_BSWAP || op.ins.operand_count_visible!=1 ||
        ret->second.ins.length!=1 || ret->second.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
    auto first=code.ops.begin();
    if (first->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64 && first->second.ins.length==4) ++first;
    const bool load=first!=swap;
    if (load && std::next(first)!=swap) return {};
    std::uint64_t next=entry;
    for (const auto &[ip,row]:code.ops) {
        const auto &ins=row.ins;
        if (ip!=next || row.incoming || row.non_branch_entry || row.no_return || row.names ||
            ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
        next+=ins.length;
        // Apart from the entry marker allow at most one REX prefix.
        if (ip>=first->first && ins.raw.prefix_count &&
            (ins.raw.prefix_count!=1 || (ins.raw.prefixes[0].value&0xf0)!=0x40)) return {};
    }
    if (next!=*code.bound) return {};
    const auto &word=op.ops[0];
    if (word.type!=ZYDIS_OPERAND_TYPE_REGISTER || word.actions!=ZYDIS_OPERAND_ACTION_READWRITE ||
        (word.size!=32 && word.size!=64)) return {};
    const auto io=[&](const FunctionOp &mov,unsigned memory) {
        if (mov.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || mov.ins.operand_count_visible!=2) return false;
        const auto &v=mov.ops[memory],&r=mov.ops[1-memory];
        return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.mem.type==ZYDIS_MEMOP_TYPE_MEM &&
               v.mem.segment==ZYDIS_REGISTER_DS && !v.mem.disp.has_displacement &&
               v.mem.index==ZYDIS_REGISTER_NONE && v.size==word.size &&
               v.actions==(memory ? ZYDIS_OPERAND_ACTION_READ : ZYDIS_OPERAND_ACTION_WRITE) &&
               r.type==ZYDIS_OPERAND_TYPE_REGISTER && r.reg.value==word.reg.value;
    };
    if (!io(store->second,0)) return {};
    const auto base=store->second.ops[0].mem.base;
    if (load && (!io(first->second,1) || first->second.ops[1].mem.base!=base)) return {};
    State s(sysv);
    const auto pointer=slot(base),value=slot(word.reg.value);
    if (!pointer || !value || pointer==value || !s.writable(*value) ||
        s.regs[*pointer].text.empty() || (!load && s.regs[*value].text.empty())) return {};
    // This path has no declaration width or name proof. Project::name_values
    // could otherwise replace the old address with the name of a register
    // just overwritten here (e.g. an input called "eax").
    const std::string reg=ZydisRegisterGetString(word.reg.value);
    const auto bits=std::to_string(word.size);
    const auto mem="mem"+bits+"[entry."+ZydisRegisterGetString(base)+"]";
    const auto input=load ? reg : "entry."+reg;
    std::vector<NativeLine> rows;
    if (load) rows.push_back({first->first,reg+" = "+mem});
    rows.push_back({swap->first,reg+" = bswap"+bits+"("+input+")"});
    rows.push_back({store->first,mem+" = "+reg});
    rows.push_back({ret->first,"ret"});
    return rows;
}
} // namespace

// Straight-line writes through argument registers. A single pointer load
// may be folded into its only use. Each independent write keeps its own RVA.
std::vector<NativeLine> field_stores(const FunctionCode &code,std::uint32_t entry,bool sysv,
                                     std::vector<NativeLine> *compact) {
    if (!code.partial.empty() || code.has_targets || code.ops.size()<2 || code.ops.size()>14 ||
        code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET) return {};
    if (auto rows=swapped_store(code,entry,sysv); !rows.empty()) return rows;
    const auto frame=leaf_frame(code,entry);
    if (frame.count>10) return {};
    State s(sysv);
    std::vector<NativeLine> rows,brief;
    const auto start=frame.body;
    bool indirect=false;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (entry!=ip || (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                                          ZYDIS_ATTRIB_HAS_BRANCH_TAKEN|ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN))) return {};
        entry+=ins.length;
        if (ip<start || &op==frame.restore) continue;
        const auto m=ins.mnemonic;
        const auto count=ins.operand_count_visible;
        if (m==ZYDIS_MNEMONIC_RET) {
            if (count || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || rows.empty() ||
                ip!=code.ops.rbegin()->first) return {};
            rows.push_back({ip,"ret"});
            if (!brief.empty()) {
                brief.insert(brief.end(),rows.begin()+brief.size(),rows.end());
                *compact=std::move(brief);
            }
            return rows;
        }
        if (!count || count>2 || ins.address_width!=64) return {};
        const bool pointer=ip==start && frame.count==3 && m==ZYDIS_MNEMONIC_MOV && count==2 &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RAX;
        const auto &v=op.ops[pointer ? 1 : 0];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.base==ZYDIS_REGISTER_NONE ||
            v.mem.index!=ZYDIS_REGISTER_NONE || (indirect && v.mem.base!=ZYDIS_REGISTER_RAX) ||
            (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64)) return {};
        auto addr=address(s,op,true,pointer ? 1 : 0);
        if (!addr) return {};
        const auto bits=std::to_string(v.size);
        auto field="mem"+bits+"["+addr->text+"]";
        if (pointer) {
            if (v.size!=64) return {};
            s.regs[0]={std::move(field),64};
            indirect=true;
            continue;
        }
        std::string symbol;
        switch (m) {
        case ZYDIS_MNEMONIC_MOV: symbol=" = "; break;
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_INC: symbol=" += "; break;
        case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_DEC: symbol=" -= "; break;
        case ZYDIS_MNEMONIC_AND: symbol=" &= "; break;
        case ZYDIS_MNEMONIC_OR:  symbol=" |= "; break;
        case ZYDIS_MNEMONIC_XOR: symbol=" ^= "; break;
        case ZYDIS_MNEMONIC_MOVSS: case ZYDIS_MNEMONIC_VMOVSS:
        case ZYDIS_MNEMONIC_MOVSD: case ZYDIS_MNEMONIC_VMOVSD: {
            if (count!=2 || frame.count!=2 ||
                (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX)) return {};
            const int index=scalar_register(op.ops[1],sysv);
            if (index<0 || (!sysv && (index>=4 || slot(v.mem.base)==unsigned(index+1)))) return {};
            auto source=sysv ? "xmm"+std::to_string(index)+".f"+bits : "arg"+std::to_string(index+1);
            rows.push_back({ip,"f"+bits+"["+addr->text+"] = "+source});
            continue;
        }
        default: return {};
        }
        std::string source="1";
        if (count==2) {
            if (indirect && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && slot(op.ops[1].reg.value)==0) return {};
            auto value=operand(s,op.ops[1],v.size);
            if (!value) return {};
            source=std::move(value->text);
        } else if (m!=ZYDIS_MNEMONIC_INC && m!=ZYDIS_MNEMONIC_DEC) return {};
        const auto at=indirect ? start : ip;
        if (compact && m==ZYDIS_MNEMONIC_MOV && op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto bytes=byte_literal(op.ops[1].imm.value.u,v.size);
            if (!bytes.empty()) {
                // Publish the compact alternative only on a successful
                // return. A later unsupported instruction abandons both.
                brief.insert(brief.end(),rows.begin()+brief.size(),rows.end());
                brief.push_back({at,field+symbol+bytes});
            }
        }
        rows.push_back({at,field+symbol+source});
    }
    return {};
}

// Evidence for an explicitly declared scalar return. Keep the original
// operations in the body. Calls and unknown implicit effects end the proof.
unsigned floating_written(const FunctionOp &op,unsigned prior,unsigned width) {
    const auto &ins=op.ins;
    if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)
        return prior;
    switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_POP:
        case ZYDIS_MNEMONIC_PUSH: case ZYDIS_MNEMONIC_LEAVE: case ZYDIS_MNEMONIC_NOP:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_VZEROUPPER:
            return prior;
        default: break;
    }
    if (scalar_compare_width(ins.mnemonic)) return prior;
    if (ins.operand_count_visible<2 || (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX)) return 0;
    const auto &dst=op.ops[0];
    const auto math=float_math(ins.mnemonic,ins.meta.category);
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || xmm_id(dst.reg.value)!=0)
        return math.bits || xmm_full_copy(ins) ? prior : 0;
    const auto write=xmm_write(ins,op.ops,15);
    if (!write.known || write.masked) return 0;
    if (write.zero==15) return width;
    const unsigned lanes=width==32 ? 1 : 3;
    if (!(write.affected&lanes)) return prior;
    // An independently known scalar result can arrive via a full-width
    // register copy. A self-copy establishes no new lanes. This evidence
    // does not infer a scalar type for an otherwise untyped vector.
    if (xmm_full_copy(ins) && ins.operand_count_visible==2 && dst.size==128 &&
        op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].size==128 &&
        xmm_id(op.ops[1].reg.value)>0 && (write.affected&lanes)==lanes) return width;
    if (math.bits!=width || (write.affected&lanes)!=lanes) return 0;
    for (unsigned i=0;i<ins.operand_count_visible;++i) {
        const auto &v=op.ops[i];
        if (write.inputs[i] && v.type==ZYDIS_OPERAND_TYPE_REGISTER && xmm_id(v.reg.value)==0 &&
            ((write.inputs[i]&lanes) && (!prior || (write.inputs[i]&~lanes)))) return 0;
    }
    return width;
}

std::optional<std::string> float_leaf(const Image &image,const FunctionCode &code,std::uint32_t entry,FloatResult &result,
                                      std::vector<NativeLine> &fields) {
    if (!code.partial.empty() || code.ops.size()<2 || code.ops.size()>64 || code.has_targets ||
        code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET) return {};
    // General integer leaves that did not fold do not need a second evaluator.
    if (std::none_of(code.ops.begin(),code.ops.end(),[](const auto &row){
        const auto &op=row.second;
        return op.ins.operand_count_visible && scalar_register(op.ops[0])==0;
    })) return {};
    const auto frame=leaf_frame(code,entry);
    FloatState state(image.sysv_abi());
    state.integers.image=&image;
    state.watch_secondary=image.sysv_abi() && !code.return_hint.floating_bits();
    if (code.return_hint.floating_bits()) {
        state.types=code.automatic_types.get();
        state.entry=entry;
    }
    unsigned memory_ops=0;
    for (const auto &[ip,op]:code.ops) {
        const auto count=op.ins.operand_count_visible;
        if (count && op.ops[count-1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && ++memory_ops>1) {
            state.ordered=true;
            break;
        }
    }
    std::uint64_t bit=1;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=entry || (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                             ZYDIS_ATTRIB_HAS_BRANCH_TAKEN|ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN))) return {};
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            const auto &value=state.regs[0].low;
            const auto covered=value.effects | value.definitions;
            const auto secondary_only=state.secondary_definitions & ~state.required;
            if (ip!=code.ops.rbegin()->first || ins.operand_count_visible || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                !value.bits || (covered&~secondary_only)!=state.required || (state.secondary()&~covered)) return {};
            auto &s=state.integers;
            // Reserve the declaration's input names only when assigning
            // ordered read temporaries, including names projected out of GPRs.
            s.input_names=state.types;
            s.entry=state.entry;
            if (state.ordered && !s.reads.empty()) s.eager_reads=s.reads.size()-1;
            auto text=finish_reads(s,value.text,ip,&fields);
            if (text) result={value.bits,state.file_constants};
            return text;
        }
        if (ip>=frame.body && &op!=frame.restore && ins.mnemonic!=ZYDIS_MNEMONIC_NOP &&
            ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64 && !state.step(image,ip,op,bit))
            return {};
        entry+=ins.length;
        bit<<=1;
    }
    return {};
}

namespace {
// The expression evaluator deliberately refuses to duplicate memory
// accesses or FP effects. Its scalar transfer functions also work with
// each effect bound to an immutable temporary. Preserve machine order,
// including read-after-store aliasing and the two sides of a conversion.
struct OrderedScalars {
    using Mask=std::uint64_t;
    struct Row {
        std::uint32_t ip;
        Mask sources;
        std::string lhs,rhs;
        unsigned id=UINT32_MAX;
    };
    FloatState fp;
    std::vector<Row> rows;
    std::array<std::uint32_t,64> pcs{};
    std::array<Mask,8> xmm{};
    std::array<Mask,9> integer{};
    Mask stored=0,condition=0,compared=0;
    std::string left,right,predicate;
    explicit OrderedScalars(bool sysv) : fp(sysv) {
        fp.ordered=fp.materialized=true;
        fp.watch_secondary=sysv;
    }
    Mask unbound(const FunctionOp &op) const {
        Mask bits=0;
        auto add=[&](ZydisRegister r) {
            if (const auto i=slot(r)) bits|=integer[*i];
        };
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                add(v.mem.base); add(v.mem.index);
            } else if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) {
                if (const auto id=fp.xmm(v);id>=0) bits|=xmm[id];
                else add(v.reg.value);
            }
        }
        return bits;
    }
    bool store(const Image &image,std::uint32_t ip,const FunctionOp &op,Mask bit,Mask sources) {
        const auto &v=op.ops[0],&src=op.ops[1];
        if (op.ins.operand_count_visible!=2 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
            op.ins.address_width!=64 || (v.size!=32 && v.size!=64) ||
            (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return false;
        Scalar dest;
        for (const auto r:{v.mem.base,v.mem.index}) {
            if (r==ZYDIS_REGISTER_NONE || r==ZYDIS_REGISTER_RIP) continue;
            const auto pos=slot(r);
            if (!pos || !fp.integer_input(*pos,dest)) return false;
        }
        auto addr=address(fp.integers,op,true,0,ip);
        if (!addr) return false;
        const auto math=float_math(op.ins.mnemonic,op.ins.meta.category);
        std::string lhs,rhs;
        if (math.op==FloatMath::Move && math.bits==v.size && fp.xmm(src)>=0) {
            const auto value=fp.read(image,ip,op,1,math.bits,bit);
            if (!value) return false;
            stored|=value->effects|value->definitions;
            lhs=float_type(v.size);
            rhs=float_text(*value,true);
        } else if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
            lhs="mem"+std::to_string(v.size);
            if (src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                rhs=number(src.imm.value.u&width_mask(v.size));
            } else {
                if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.size!=v.size) return false;
                const auto id=slot(src.reg.value);
                if (!id || !fp.integer_input(*id,dest)) return false;
                const auto value=read_reg(fp.integers,src.reg.value);
                if (!value) return false;
                rhs=low_term(*value,v.size,0);
            }
        } else return false;
        stored|=dest.definitions|bit;
        lhs+='['+low_term(*addr,64,0)+']';
        rows.push_back({ip,sources,std::move(lhs),std::move(rhs)});
        return true;
    }

    bool step(const Image &image,std::uint32_t ip,const FunctionOp &op,Mask bit) {
        const auto &dst=op.ops[0];
        const auto sources=bit|unbound(op);
        if (dst.type==ZYDIS_OPERAND_TYPE_MEMORY) return store(image,ip,op,bit,sources);
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto id=fp.xmm(dst);
        auto &s=fp.integers;
        const auto first=static_cast<unsigned>(s.reads.size());
        const auto m=op.ins.mnemonic;
        const bool trunc32=m==ZYDIS_MNEMONIC_CVTTSS2SI || m==ZYDIS_MNEMONIC_VCVTTSS2SI;
        const bool trunc64=m==ZYDIS_MNEMONIC_CVTTSD2SI || m==ZYDIS_MNEMONIC_VCVTTSD2SI;
        const bool raw32=m==ZYDIS_MNEMONIC_MOVD || m==ZYDIS_MNEMONIC_VMOVD;
        const bool raw64=m==ZYDIS_MNEMONIC_MOVQ || m==ZYDIS_MNEMONIC_VMOVQ;
        const auto gpr=slot(dst.reg.value);
        if (id<0 && (!gpr || !s.writable(*gpr))) return false;
        if (id<0 && (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_OR ||
                     m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_XOR) &&
            !(m==ZYDIS_MNEMONIC_XOR && same_register(dst,op.ops[1]))) {
            if (op.ins.operand_count_visible!=2 || (dst.size!=32 && dst.size!=64)) return false;
            const auto &src=op.ops[1];
            Scalar deps;
            if (!fp.integer_input(*gpr,deps)) return false;
            unsigned inputs=fp.integer_inputs[*gpr];
            if (src.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR) return false;
                const auto from=slot(src.reg.value);
                if (!from || !fp.integer_input(*from,deps)) return false;
                inputs|=fp.integer_inputs[*from];
            } else if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            auto v=compute(op,s,ip);
            if (!v || v->text.size()>200) return false;
            s.regs[*gpr]=std::move(*v);
            fp.definitions[*gpr]=bit|deps.definitions;
            fp.integer_inputs[*gpr]=inputs;
            fp.required|=bit;
        } else if (id<0 && (trunc32 || trunc64 || raw32 || raw64)) {
            if (op.ins.operand_count_visible!=2 || (dst.size!=32 && dst.size!=64) || fp.xmm(op.ops[1])<0) return false;
            const auto bits=trunc32||raw32 ? 32u : 64u;
            if ((raw32 || raw64) && dst.size!=bits) return false;
            const auto v=fp.read(image,ip,op,1,bits,bit);
            if (!v) return false;
            std::string fn=raw32||raw64 ? "bits" : trunc32 ? "cvttss2si" : "cvttsd2si";
            s.reads.push_back({ip,fn+((raw32 || raw64) ? "" : ".i")+std::to_string(dst.size)+"("+float_text(*v,true)+")"});
            s.regs[*gpr]=Value{read_marker(first),dst.size};
            fp.definitions[*gpr]=bit|v->effects|v->definitions;
            fp.integer_inputs[*gpr]=0;
            fp.required|=bit;
        } else if (id>=0 && (raw32 || raw64)) {
            const auto &from=op.ops[1];
            if (op.ins.operand_count_visible!=2 || from.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                from.size!=(raw32 ? 32 : 64)) return false;
            const auto pos=slot(from.reg.value);
            const auto value=read_reg(s,from.reg.value);
            Scalar v{read_marker(first),from.size,0,Atom,bit};
            if (!pos || !value || !fp.integer_input(*pos,v)) return false;
            s.reads.push_back({ip,"as_"+float_type(from.size)+"("+low_term(*value,from.size,0)+")"});
            fp.write_xmm(id,{std::move(v),raw32},op,bit);
            fp.required|=bit;
        } else if (!fp.step(image,ip,op,bit)) return false;
        auto &unwritten=id>=0 ? xmm[id] : integer[*gpr];
        if (first==s.reads.size()) unwritten=sources;
        else {
            if (s.reads.size()!=first+1 || s.reads.back().rva!=ip) return false;
            rows.push_back({ip,sources,{},s.reads.back().text,first});
            unwritten=0;
        }
        return true;
    }
    bool compare(const Image &image,std::uint32_t ip,const FunctionOp &op,Mask bit,unsigned width) {
        if (op.ins.operand_count_visible!=2 || op.ins.avx.has_sae || fp.xmm(op.ops[0])<0) return false;
        auto a=fp.read(image,ip,op,0,width,bit);
        auto b=fp.read(image,ip,op,1,width,bit);
        if (!a || !b) return false;
        left=float_text(*a,true);
        right=float_text(*b,true);
        condition=bit|unbound(op);
        compared=bit|a->effects|b->effects|a->definitions|b->definitions;
        return true;
    }
    bool select(const FunctionOp &op,Mask bit) {
        if (op.ins.meta.category!=ZYDIS_CATEGORY_SETCC || op.ins.operand_count_visible!=1 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_AL) return false;
        const auto &rax=fp.integers.regs[0];
        if (fp.definitions[0] && (!rax.literal || rax.maximum)) return false;
        predicate=ordered_float_condition(op,left,right);
        condition|=bit|integer[0];
        compared|=fp.definitions[0];
        return !predicate.empty();
    }
    bool finish(std::uint32_t ret,Mask bit,ScalarProgram &out) {
        if (condition) {
            if (predicate.empty() || ((fp.required|fp.secondary())&~(compared|stored))) return false;
            rows.push_back({ret,bit|condition,"return",predicate});
            out.gpr_bits=fp.definitions[0] ? 32 : 8;
            return true;
        }
        const auto &value=fp.regs[0].low;
        const auto fp_result=value.definitions|value.effects;
        const auto int_result=fp.definitions[0];
        if (stored && !(fp.required&~stored) && !(fp.secondary()&~stored)) {
            rows.push_back({ret,bit,"ret",{}});
        } else if (value.bits && !(fp.required&~(stored|fp_result)) && !(fp.secondary()&~fp_result)) {
            rows.push_back({ret,bit|xmm[0],"return",float_text(value,true)});
            out.fp_bits=value.bits;
        } else if (int_result && !(fp.required&~(stored|int_result)) && !(fp.secondary()&~int_result)) {
            const auto &v=fp.integers.regs[0];
            if (v.width!=32 && v.width!=64) return false;
            rows.push_back({ret,bit|integer[0],"return",v.text});
            out.gpr_bits=v.width;
        } else return false;
        return true;
    }

    // Replace markers by the definition referenced, not by a string
    // prefix (read 1 and read 10 can be live at the same time).
    template<class Visit>
    static bool rewrite(std::string &s,const Visit &visit) {
        for (auto p=s.find("@read@");p!=s.npos;p=s.find("@read@",p)) {
            unsigned id=0;
            const auto [end,ec]=std::from_chars(s.data()+p+6,s.data()+s.size(),id);
            if (ec!=std::errc{} || id>=64) return false;
            const auto size=static_cast<std::size_t>(end-s.data())-p;
            if (!visit(id,p,size)) return false;
        }
        return true;
    }
    bool print(ScalarProgram &out,Mask wanted) {
        std::array<unsigned,64> uses{};
        for (auto &row:rows) {
            auto count=[&](unsigned id,std::size_t &p,std::size_t size) {
                ++uses[id]; p+=size; return true;
            };
            if (!rewrite(row.lhs,count) || !rewrite(row.rhs,count)) return false;
        }
        std::array<std::string,64> names;
        unsigned named=0;
        for (std::size_t i=0;i<rows.size();++i) {
            auto &row=rows[i];
            auto render=[&](std::string &s) {
                return rewrite(s,[&](unsigned id,std::size_t &p,std::size_t size) {
                    if (names[id].empty()) return false;
                    s.replace(p,size,names[id]);
                    p+=names[id].size();
                    return true;
                });
            };
            if (!render(row.lhs) || !render(row.rhs)) return false;
            if (row.id!=UINT32_MAX) {
                if (row.id>=names.size() || !uses[row.id] || i+1==rows.size()) return false;
                // A terminal use or store may consume the previous
                // result directly. Inline an adjacent load only where
                // it is observed before any other memory operand.
                if (uses[row.id]==1) {
                    auto &next=rows[i+1];
                    const auto marker=read_marker(row.id);
                    const auto &op=rows[i].rhs;
                    const auto pos=next.rhs.find(marker);
                    const bool scalar=(op.starts_with("f32[") || op.starts_with("f64[")) && op.ends_with(']') &&
                                      op.find(']')==op.size()-1;
                    if (next.rhs==marker || (scalar && pos!=std::string::npos &&
                        next.rhs.find('[')==std::string::npos && (pos+marker.size()==next.rhs.size() ||
                        next.rhs[pos+marker.size()]<'0' || next.rhs[pos+marker.size()]>'9'))) {
                        next.rhs.replace(pos,marker.size(),row.rhs);
                        next.sources|=row.sources;
                        next.ip=row.ip;
                        continue;
                    }
                }
                row.lhs=named<26 ? std::string(1,static_cast<char>('a'+named)) : "v"+std::to_string(named+1);
                ++named;
                names[row.id]=row.lhs;
            }
            auto text=std::move(row.lhs);
            if (!row.rhs.empty()) text+=(text=="return" ? " " : "=")+row.rhs;
            out.rows.push_back({row.ip,std::move(text)});
            wanted&=~row.sources;
            for (auto bits=row.sources;bits;bits&=bits-1)
                out.sources.rvas.push_back(pcs[std::countr_zero(bits)]);
            out.sources.ends.push_back(static_cast<std::uint32_t>(out.sources.rvas.size()));
        }
        return !wanted;
    }
};
} // namespace

ScalarProgram ordered_scalars(const Image &image,const FunctionCode &code,std::uint32_t start) {
    if (!code.partial.empty() || code.has_targets || code.overlap || code.ops.size()<3 || code.ops.size()>64 ||
        code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET || code.ops.begin()->first!=start ||
        std::none_of(code.ops.begin(),code.ops.end(),[](const auto &row) {
            const auto &op=row.second;
            return op.ins.operand_count_visible && scalar_register(op.ops[0])>=0;
        }) || (!image.sysv_abi() && image.vectorcall_entry(start))) return {};
    OrderedScalars trace(image.sysv_abi());
    trace.fp.integers.image=&image;
    std::uint64_t bit=1,wanted=0;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        if (ip!=start || (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
            ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_VEX) ||
            (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND|ZYDIS_ATTRIB_HAS_NOTRACK|
                             ZYDIS_ATTRIB_HAS_BRANCH_TAKEN|ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN))) return {};
        trace.pcs[std::countr_zero(bit)]=ip;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            ScalarProgram out;
            out.file_constants=trace.fp.file_constants;
            if (ip!=code.ops.rbegin()->first || ins.operand_count_visible ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                !trace.finish(ip,bit,out) || !trace.print(out,wanted|bit)) return {};
            return out;
        }
        if (ins.mnemonic!=ZYDIS_MNEMONIC_NOP && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64) {
            if (!trace.predicate.empty()) return {};
            if (trace.condition) {
                if (!trace.select(op,bit)) return {};
            } else if (const auto bits=scalar_compare_width(ins.mnemonic)) {
                if (!trace.compare(image,ip,op,bit,bits)) return {};
            } else if (ins.operand_count_visible<2 || !trace.step(image,ip,op,bit)) return {};
            wanted|=bit;
        }
        start+=ins.length;
        bit<<=1;
    }
    return {};
}


} // namespace dfa::native
