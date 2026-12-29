#pragma once
#include "native_function.hpp"
#include <array>
#include <cstdint>
#include <string>

namespace dfa::native::lane_fold {
// A run of legacy register-only shuffles is a permutation with repetitions
// plus constant zero lanes. Index the original 16*4 dwords, not the names
// of registers after later writes. The final assignment is parallel.
class Permutation {
    using Vec=std::array<unsigned char,4>;
    static constexpr unsigned char zero=64;
    std::array<Vec,16> state{};
    unsigned writes=0;
    static Vec original(unsigned index) {
        const auto i=static_cast<unsigned char>(index*4);
        return {i,static_cast<unsigned char>(i+1),static_cast<unsigned char>(i+2),static_cast<unsigned char>(i+3)};
    }
    Vec read(unsigned index) const {
        return (writes&(1u<<index)) ? state[index] : original(index);
    }
    static std::string name(unsigned n) {return "xmm"+std::to_string(n);}
    static std::string term(const Vec &v) {
        auto end=v.size();
        while (end && v[end-1]==zero) --end;
        if (!end) return "0";
        if (end==4 && v==original(v[0]/4)) return name(v[0]/4);
        std::string t;
        bool single=true;
        for (std::size_t i=0;i<end;) {
            if (i) { t+=','; single=false; }
            if (v[i]==zero) {
                t+='0';
                ++i;
            } else {
                const auto reg=v[i]/4;
                t+=name(reg)+".";
                do { t+="xyzw"[v[i++]%4]; } while (i<end && v[i]/4==reg);
            }
        }
        // A short initializer clears the remaining high dwords.
        return end==4 && single ? t : "{"+t+"}";
    }
public:
    bool add(const FunctionOp &op) {
        const auto &x=op.ops[0],&y=op.ops[1];
        if (x.type!=ZYDIS_OPERAND_TYPE_REGISTER || x.reg.value<ZYDIS_REGISTER_XMM0 ||
            x.reg.value>ZYDIS_REGISTER_XMM15 || y.type!=ZYDIS_OPERAND_TYPE_REGISTER || y.reg.value<ZYDIS_REGISTER_XMM0 ||
            y.reg.value>ZYDIS_REGISTER_XMM15) return false;
        const unsigned dst=x.reg.value-ZYDIS_REGISTER_XMM0;
        const auto a=read(dst),b=read(y.reg.value-ZYDIS_REGISTER_XMM0);
        Vec next;
        switch (op.ins.mnemonic) {
        case ZYDIS_MNEMONIC_MOVAPS: case ZYDIS_MNEMONIC_MOVAPD:
        case ZYDIS_MNEMONIC_MOVUPS: case ZYDIS_MNEMONIC_MOVUPD:
        case ZYDIS_MNEMONIC_MOVDQA: case ZYDIS_MNEMONIC_MOVDQU: next=b; break;
        case ZYDIS_MNEMONIC_MOVSS: next={b[0],a[1],a[2],a[3]}; break;
        case ZYDIS_MNEMONIC_MOVSD: next={b[0],b[1],a[2],a[3]}; break;
        case ZYDIS_MNEMONIC_MOVQ: next={b[0],b[1],zero,zero}; break;
        case ZYDIS_MNEMONIC_MOVHLPS: next={b[2],b[3],a[2],a[3]}; break;
        case ZYDIS_MNEMONIC_MOVLHPS: case ZYDIS_MNEMONIC_PUNPCKLQDQ:
        case ZYDIS_MNEMONIC_UNPCKLPD: next={a[0],a[1],b[0],b[1]}; break;
        case ZYDIS_MNEMONIC_UNPCKLPS: case ZYDIS_MNEMONIC_PUNPCKLDQ: next={a[0],b[0],a[1],b[1]}; break;
        case ZYDIS_MNEMONIC_SHUFPS: {
            if (op.ins.operand_count_visible!=3 || op.ops[2].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return false;
            const auto mask=op.ops[2].imm.value.u;
            next={a[mask&3],a[mask>>2&3],b[mask>>4&3],b[mask>>6&3]};
            break;
        }
        case ZYDIS_MNEMONIC_XORPS: case ZYDIS_MNEMONIC_XORPD: case ZYDIS_MNEMONIC_PXOR:
            if (a!=b) return false;
            next.fill(zero);
            break;
        default: return false;
        }
        state[dst]=next;
        writes|=1u<<dst;
        return true;
    }
    std::string assignment() const {
        std::string left,right;
        bool multiple=false;
        for (unsigned i=0;i<state.size();++i) {
            if (!(writes&(1u<<i)) || state[i]==original(i)) continue;
            if (!left.empty()) { left+=',';right+=',';multiple=true; }
            left+=name(i);
            right+=term(state[i]);
        }
        if (left.empty()) return {};
        return multiple ? "("+left+")=("+right+")" : left+"="+right;
    }
};

// Only adjacent scalar writes to one low lane. Do not reassociate or
// contract arithmetic. In particular, (a+b)*c and a*b+c keep each SSE
// rounding point, and two source reads never become one or vice versa.
class Scalar {
    ZydisRegister dst=ZYDIS_REGISTER_NONE;
    unsigned width=0;
    unsigned precedence=0;
    std::string expr;
    bool clear=false,loaded=false;
    unsigned updates=0;
public:
    template<class Read>
    bool add(const FunctionOp &op,const char *symbol,Read read) {
        const auto &a=op.ops[0],&b=op.ops[1];
        if (op.ins.operand_count_visible!=2 || (dst!=ZYDIS_REGISTER_NONE && a.reg.value!=dst)) return false;
        const auto m=op.ins.mnemonic;
        const bool move=m==ZYDIS_MNEMONIC_MOVSS || m==ZYDIS_MNEMONIC_MOVSD;
        const unsigned bits=m==ZYDIS_MNEMONIC_MOVSS ? 32 : m==ZYDIS_MNEMONIC_MOVSD ? 64 :
                            symbol ? b.element_size : 0;
        if ((bits!=32 && bits!=64) || (width && width!=bits) ||
            (b.type==ZYDIS_OPERAND_TYPE_MEMORY ? b.size!=bits :
             b.type!=ZYDIS_OPERAND_TYPE_REGISTER || b.reg.value<ZYDIS_REGISTER_XMM0 ||
             b.reg.value>ZYDIS_REGISTER_XMM15)) return false;
        // Keep independently faulting or volatile reads in separate
        // statements. Two operands of a C expression have no evaluation order.
        if (b.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (loaded) return false;
            loaded=true;
        }
        if (move) {
            if (!expr.empty()) return false;
            clear=b.type==ZYDIS_OPERAND_TYPE_MEMORY;
            expr=read(b,bits);
        } else {
            if (!expr.empty() && b.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value) return false;
            if (expr.empty()) expr=read(a,bits);
            const unsigned prec=(*symbol=='*' || *symbol=='/') ? 2 : 1;
            if (precedence && precedence<prec) expr="("+expr+")";
            expr+=*symbol;
            expr+=read(b,bits);
            precedence=prec;
            ++updates;
        }
        width=bits;
        dst=a.reg.value;
        return true;
    }
    std::string assignment() const {
        if (!updates) return {};
        auto name="xmm"+std::to_string(dst-ZYDIS_REGISTER_XMM0);
        return clear ? name+"={"+expr+"}" : name+".f"+std::to_string(width)+"="+expr;
    }
};
} // namespace dfa::native::lane_fold
