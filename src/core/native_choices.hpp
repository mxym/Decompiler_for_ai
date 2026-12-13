#pragma once

#include "native_function.hpp"
#include <algorithm>

namespace dfa::native {

// Decisions over one unchanged integer register. A node contains one
// or more comparisons with the same taken edge. Both edges point to
// another node or one of two exits. No target code is executed.
template<unsigned Limit>
struct IntegerChoices {
    using U=std::uint64_t;
    enum Relation { Less, AtMost, Equal };
    struct Test {
        U value,flip;
        Relation relation;
        bool invert;
        bool taken(U x) const {
            const U a=x^flip,b=value^flip;
            return (relation==Equal ? a==b : relation==Less ? a<b : a<=b)!=invert;
        }
    };
    struct Node { unsigned begin,end,yes,no; };
    static constexpr unsigned first_exit=Limit;
    std::array<Test,Limit> tests;
    std::array<Node,Limit> nodes;
    unsigned size=0,count=0,bits=0;
    ZydisRegister reg=ZYDIS_REGISTER_NONE;
    U mask=0,sign=0;

    bool compare(const FunctionOp &op,ZydisMnemonic j) {
        if (op.names || op.object_inputs[0] || op.ins.operand_count_visible!=2 ||
            op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER) return false;
        const auto &left=op.ops[0],&right=op.ops[1];
        if (!count) {
            reg=left.reg.value;
            bits=left.size;
            if (!bits || bits>64) return false;
            mask=~U{}>>(64-bits);
            sign=U{1}<<(bits-1);
        }
        if (reg!=left.reg.value || bits!=left.size) return false;
        U value=0;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_CMP && right.type==ZYDIS_OPERAND_TYPE_IMMEDIATE)
            value=right.imm.value.u&mask;
        else if (op.ins.mnemonic!=ZYDIS_MNEMONIC_TEST || right.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                 right.reg.value!=reg) return false;
        // TEST r,r agrees with CMP r,0 for these branches. Flipping
        // the sign bit maps signed order to unsigned order.
        if (!value && j==ZYDIS_MNEMONIC_JS) j=ZYDIS_MNEMONIC_JL;
        if (!value && j==ZYDIS_MNEMONIC_JNS) j=ZYDIS_MNEMONIC_JNL;
        auto &test=tests[count];
        switch (j) {
        case ZYDIS_MNEMONIC_JZ: case ZYDIS_MNEMONIC_JNZ:
            test={value,0,Equal,j==ZYDIS_MNEMONIC_JNZ}; break;
        case ZYDIS_MNEMONIC_JB: case ZYDIS_MNEMONIC_JNB:
            test={value,0,Less,j==ZYDIS_MNEMONIC_JNB}; break;
        case ZYDIS_MNEMONIC_JBE: case ZYDIS_MNEMONIC_JNBE:
            test={value,0,AtMost,j==ZYDIS_MNEMONIC_JNBE}; break;
        case ZYDIS_MNEMONIC_JL: case ZYDIS_MNEMONIC_JNL:
            test={value,sign,Less,j==ZYDIS_MNEMONIC_JNL}; break;
        case ZYDIS_MNEMONIC_JLE: case ZYDIS_MNEMONIC_JNLE:
            test={value,sign,AtMost,j==ZYDIS_MNEMONIC_JNLE}; break;
        default: return false;
        }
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

    unsigned outcome(U x) const {
        unsigned id=0;
        while (id<first_exit) {
            const auto &node=nodes[id];
            id=node.no;
            for (auto i=node.begin;i<node.end;++i)
                if (tests[i].taken(x)) { id=node.yes; break; }
        }
        return id-first_exit;
    }

    bool render(std::string (&expr)[2]) const {
        // Every outcome is constant between successive cut points.
        // Include equality, signed wrap and both ends of a 64-bit
        // domain without ever computing UINT64_MAX+1.
        std::array<U,2*Limit+2> cuts;
        unsigned n=0;
        cuts[n++]=0;
        cuts[n++]=sign;
        for (unsigned i=0;i<count;++i) {
            const auto v=tests[i].value;
            cuts[n++]=v;
            if (v!=mask) cuts[n++]=v+1;
        }
        std::sort(cuts.begin(),cuts.begin()+n);
        n=static_cast<unsigned>(std::unique(cuts.begin(),cuts.begin()+n)-cuts.begin());
        std::array<unsigned,2*Limit+2> outcomes;
        unsigned pivot=0;
        for (unsigned i=0;i<n;++i) {
            outcomes[i]=outcome(cuts[i]);
            if (cuts[i]==sign) pivot=i;
        }
        const std::string reg_name=ZydisRegisterGetString(reg);
        unsigned best=~0u;
        const auto choose=[&](unsigned k,const std::string &name,std::string_view yes,
                              std::string_view no,const std::string &value) {
            const auto length=2*(name.size()+value.size())+yes.size()+no.size();
            if (length>=best || name.size()+value.size()>110) return;
            best=static_cast<unsigned>(length);
            expr[1-k]=name+std::string(yes)+value;
            expr[k]=name+std::string(no)+value;
        };
        // Rotate the same partition at the sign bit. A short range
        // crossing zero can then be written as -1..1, even at 64 bits.
        for (const auto flip:{U{},sign}) {
            auto number=[&](U v) {
                const auto magnitude=!flip ? v : v<sign ? sign-v : v-sign;
                auto name=magnitude<1000 ? std::to_string(magnitude) : "0x"+hex_rva(magnitude);
                return flip && v<sign ? "-"+name : name;
            };
            auto at=[&](unsigned i) { return flip ? (i+pivot)%n : i; };
            const auto typed=(flip ? "i" : "u")+std::to_string(bits)+"("+reg_name+")";
            std::string sets[2];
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
                cast[k]|=flip ? lo<sign : hi>=sign;
                auto &s=sets[k];
                if (!s.empty()) s+=',';
                s+=number(lo);
                if (lo!=hi) s+=(hi-lo==1 ? "," : "..")+number(hi);
            }
            if (runs<2) return false;
            for (unsigned k=0;k<2;++k) {
                const auto &name=cast[k] ? typed : reg_name;
                if (sets[k].find_first_of(",.")==std::string::npos)
                    choose(k,name," == "," != ",sets[k]);
                else choose(k,name," in "," not in ","{"+sets[k]+"}");
            }
        }
        return best!=~0u;
    }
};
} // namespace dfa::native
