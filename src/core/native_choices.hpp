#pragma once

#include "native_function.hpp"
#include "native_guard_range.hpp"
#include <algorithm>
#include <charconv>

namespace dfa::native {

// Decisions over one unchanged integer register. A node contains one
// or more comparisons with the same taken edge. Both edges point to
// another node or an indexed exit. No target code is executed.
template<unsigned Limit>
struct IntegerChoices {
    using U=std::uint64_t;
    using Test=guard_range::Interval;
    using Node=guard_range::Split;
    static constexpr unsigned first_exit=Limit;
    std::array<Test,Limit> tests;
    std::array<Node,Limit> nodes;
    unsigned size=0,count=0,bits=0;
    ZydisRegister reg=ZYDIS_REGISTER_NONE;
    U mask=0,sign=0;

    bool selector(const FunctionOp &op) {
        if (op.names || op.object_inputs[0] || !op.ins.operand_count_visible ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto &left=op.ops[0];
        if (!count) {
            reg=left.reg.value;
            bits=left.size;
            if (!bits || bits>64) return false;
            mask=~U{}>>(64-bits);
            sign=U{1}<<(bits-1);
        }
        return reg==left.reg.value && bits==left.size;
    }

    bool compare(const FunctionOp &op,ZydisMnemonic j) {
        if (op.ins.operand_count_visible!=2 || !selector(op)) return false;
        const auto &right=op.ops[1];
        U value=0;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP && right.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            value=right.imm.value.u&mask;
        else if (op.ins.mnemonic!=ZYDIS_MNEMONIC_TEST || right.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                 right.reg.value!=reg) return false;
        const auto test=guard_range::interval({j,value},mask);
        if (!test || count==Limit) return false;
        tests[count]=*test;
        ++count;
        return true;
    }

    // shape_branches already verified that these comparisons have no
    // other flag consumers. Reject delayed predicates and non-CMP writes.
    bool append(const FunctionCode &code,const BodyRow &row) {
        if (row.kind!=BodyRowKind::Condition || row.saved_input || !row.op->comparisons ||
            row.op->compare_back || row.op->pair!=FunctionOp::Single ||
            count+row.op->comparisons>Limit) return false;
        const auto begin=count;
        auto it=code.ops.find(row.rva);
        const auto end=code.ops.end();
        for (unsigned i=0;i<row.op->comparisons;++i) {
            if (it==end) break;
            const auto &op=(it++)->second;
            if (it==end || !compare(op,(it++)->second.ins.mnemonic)) break;
        }
        if (count!=begin+row.op->comparisons || &std::prev(it)->second!=row.op) {
            count=begin;
            return false;
        }
        nodes[size++]={begin,count,first_exit,first_exit+1};
        return true;
    }

    using Cuts=std::array<U,2*Limit+2>;
    using Outcomes=std::array<unsigned,2*Limit+2>;
    unsigned partition(Cuts &cuts,Outcomes &outcomes) const {
        return guard_range::partition(mask,tests,count,nodes,size,cuts,outcomes);
    }

    bool render(std::string (&expr)[2]) const {
        Cuts cuts;
        Outcomes outcomes;
        const auto n=partition(cuts,outcomes);
        if (!n) return false;
        const auto pivot=static_cast<unsigned>(std::lower_bound(cuts.begin(),cuts.begin()+n,sign)-cuts.begin());
        constexpr std::size_t text_limit=110;
        const std::string reg_name=ZydisRegisterGetString(reg);
        unsigned best=~0u;
        const auto choose=[&](unsigned k,const std::string &name,std::string_view yes,
                              std::string_view no,std::string_view value) {
            const auto length=2*(name.size()+value.size())+yes.size()+no.size();
            if (length>=best || name.size()+value.size()>text_limit) return;
            best=static_cast<unsigned>(length);
            expr[1-k].assign(name).append(yes).append(value);
            expr[k].assign(name).append(no).append(value);
        };
        // Rotate the same partition at the sign bit. A short range
        // crossing zero can then be written as -1..1, even at 64 bits.
        for (const auto flip:{U{},sign}) {
            // Sign, hexadecimal prefix and at most two digits per byte.
            // Each view is copied to its destination before the next number.
            char digits[3+2*sizeof(U)];
            auto number=[&](U v) -> std::string_view {
                auto *out=digits;
                const auto magnitude=!flip ? v : v<sign ? sign-v : v-sign;
                if (flip && v<sign) *out++='-';
                if (magnitude>=1000) { *out++='0'; *out++='x'; }
                const auto end=std::to_chars(out,digits+sizeof(digits),magnitude,magnitude<1000 ? 10 : 16);
                return {digits,static_cast<std::size_t>(end.ptr-digits)};
            };
            const auto start=flip ? pivot : 0;
            auto at=[&](unsigned i) {
                const auto pos=start+i;
                return pos<n ? pos : pos-n;
            };
            const auto typed=(flip ? "i" : "u")+std::to_string(bits)+"("+reg_name+")";
            std::string sets[2];
            // Long lists may cross the limit by one comma and one range.
            // Let short lists keep their small-string storage.
            if (n>12) for (auto &s:sets) s.reserve(text_limit+3+2*sizeof(digits));
            bool cast[2]{};
            unsigned runs=0;
            for (unsigned i=0;i<n;) {
                const auto begin=at(i++);
                const auto lo=cuts[begin]^flip;
                const auto k=outcomes[begin];
                while (i<n && outcomes[at(i)]==k) ++i;
                const auto hi=i<n ? (cuts[at(i)]^flip)-1 : mask;
                ++runs;
                if (runs==2 && i==n) {
                    choose(1-k,typed," <= "," > ",number(lo-1));
                    choose(k,typed," >= "," < ",number(lo));
                }
                // One polarity can still fit when the other is too long.
                // A truncated candidate is always larger than text_limit.
                if (sets[k].size()>text_limit) {
                    if (sets[1-k].size()>text_limit) break;
                    continue;
                }
                cast[k]|=flip ? lo<sign : hi>=sign;
                auto &s=sets[k];
                if (!s.empty()) s+=',';
                s+=number(lo);
                if (lo!=hi) {
                    s+=(hi-lo==1 ? "," : "..");
                    s+=number(hi);
                }
            }
            if (runs<2) return false;
            for (unsigned k=0;k<2;++k) {
                const auto &name=cast[k] ? typed : reg_name;
                if (sets[k].size()+name.size()>text_limit) continue;
                if (sets[k].find_first_of(",.")==std::string::npos)
                    choose(k,name," == "," != ",sets[k]);
                else choose(k,name," in "," not in ","{"+sets[k]+"}");
            }
        }
        return best!=~0u;
    }
};

// A branch taken on zero after r -= k is an equality on the input to
// the chain. Carry the translation by value down each successor. It is
// legal to discard the writes only after a separate exit-liveness check.
struct DispatchChoices : IntegerChoices<48> {
    struct Path { U bias=0; bool written=false; };

    bool comparison(const FunctionCode &code,const BodyRow &row,Path path) {
        const auto first=count;
        if (!append(code,row)) return false;
        if (path.bias)
            for (auto k=first;k<count;++k) tests[k].translate(path.bias,mask);
        return true;
    }

    void add_test() {
        nodes[size++]={count-1,count,first_exit,first_exit+1};
    }

    bool update(const FunctionOp &op,const FunctionOp &branch,Path &path) {
        const auto m=op.ins.mnemonic,j=branch.ins.mnemonic;
        if (count==first_exit || !branch.tests_result || branch.live_flags_after ||
            (j!=ZYDIS_MNEMONIC_JZ && j!=ZYDIS_MNEMONIC_JNZ) ||
            !selector(op) || enclosing64(reg)==ZYDIS_REGISTER_RSP) return false;
        U translation;
        if ((m==ZYDIS_MNEMONIC_DEC || m==ZYDIS_MNEMONIC_INC) && op.ins.operand_count_visible==1)
            translation=m==ZYDIS_MNEMONIC_DEC ? 1 : U(-1);
        else if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) && op.ins.operand_count_visible==2 &&
                 op.ops[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            translation=m==ZYDIS_MNEMONIC_SUB ? op.ops[1].imm.value.u : -op.ops[1].imm.value.u;
        else return false;
        path.bias=(path.bias+translation)&mask;
        path.written=true;
        tests[count++]={path.bias,(path.bias+1)&mask,j==ZYDIS_MNEMONIC_JNZ};
        add_test();
        return true;
    }

    // CMP feeding two successive branches is one flag producer. Keep
    // the second test on the fallthrough path, never on the taken edge.
    bool pair(const FunctionOp &op,const FunctionOp &a,const FunctionOp &b,Path path) {
        if (count+2>first_exit || op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP ||
            !a.destination || flags_live_before(*a.destination) || b.live_flags_after ||
            !compare(op,a.ins.mnemonic)) return false;
        add_test();
        if (!compare(op,b.ins.mnemonic)) { --count; --size; return false; }
        add_test();
        tests[count-2].translate(path.bias,mask);
        tests[count-1].translate(path.bias,mask);
        return true;
    }
};
} // namespace dfa::native
