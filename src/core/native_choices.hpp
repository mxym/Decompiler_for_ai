#pragma once

#include "native_function.hpp"
#include <algorithm>
#include <charconv>

namespace dfa::native {

// Decisions over one unchanged integer register. A node contains one
// or more comparisons with the same taken edge. Both edges point to
// another node or an indexed exit. No target code is executed.
template<unsigned Limit>
struct IntegerChoices {
    using U=std::uint64_t;
    enum Relation { Less, AtMost, Equal };
    struct Test {
        U value,start;
        Relation relation;
        bool invert;
        // Unsigned order starts at zero, signed order at the sign bit.
        // Translating both endpoints also covers intervals across wrap.
        void translate(U bias,U mask) {
            value=(value+bias)&mask;
            start=(start+bias)&mask;
        }
        bool taken(U x,U mask) const {
            const U a=(x-start)&mask,b=(value-start)&mask;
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
        // TEST r,r agrees with CMP r,0 for these branches.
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
                if (tests[i].taken(x,mask)) { id=node.yes; break; }
        }
        return id-first_exit;
    }

    using Cuts=std::array<U,2*Limit+2>;
    using Outcomes=std::array<unsigned,2*Limit+2>;

    // When every equality goes to the same exit and each miss falls
    // through to the next node, the accepted values are exactly the union
    // of the literals. Form its intervals in O(count log count) instead of
    // walking the entire chain at every gap. Other trees use outcome().
    unsigned equality_chain(Cuts &cuts,Outcomes &outcomes) const {
        if (!size) return 0;
        for (unsigned i=0;i<size;++i) {
            const auto &node=nodes[i];
            const auto next=i+1==size ? first_exit+1 : i+1;
            if (node.yes!=first_exit || node.no!=next) return 0;
        }
        std::array<U,Limit> values;
        for (unsigned i=0;i<count;++i) {
            if (tests[i].relation!=Equal || tests[i].invert) return 0;
            values[i]=tests[i].value;
        }
        std::sort(values.begin(),values.begin()+count);
        unsigned n=0;
        auto span=[&](U lo,U hi,unsigned result) {
            cuts[n]=lo;
            outcomes[n++]=result;
            // Keep the signed rotation point even inside a single run.
            if (lo<sign && hi>=sign) {
                cuts[n]=sign;
                outcomes[n++]=result;
            }
        };
        U next=0;
        for (unsigned i=0;i<count;) {
            const auto lo=values[i++];
            while (i<count && values[i]-values[i-1]<=1) ++i;
            const auto hi=values[i-1];
            if (next<lo) span(next,lo-1,1);
            span(lo,hi,0);
            if (hi==mask) return n;
            next=hi+1;
        }
        span(next,mask,1);
        return n;
    }

    unsigned partition(Cuts &cuts,Outcomes &outcomes) const {
        // Every outcome is constant between successive cut points.
        // Each test changes only at the two ends of its circular
        // interval. Unsigned overflow wraps even for 64-bit limits.
        auto n=equality_chain(cuts,outcomes);
        if (!n) {
            cuts[n++]=0;
            cuts[n++]=sign;
            for (unsigned i=0;i<count;++i) {
                const auto &t=tests[i];
                cuts[n++]=t.relation==Equal ? t.value : t.start;
                cuts[n++]=(t.value+unsigned(t.relation!=Less))&mask;
            }
            std::sort(cuts.begin(),cuts.begin()+n);
            n=static_cast<unsigned>(std::unique(cuts.begin(),cuts.begin()+n)-cuts.begin());
            for (unsigned i=0;i<n;++i) outcomes[i]=outcome(cuts[i]);
        }
        return n;
    }

    bool render(std::string (&expr)[2]) const {
        Cuts cuts;
        Outcomes outcomes;
        const auto n=partition(cuts,outcomes);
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
        tests[count++]={path.bias,0,Equal,j==ZYDIS_MNEMONIC_JNZ};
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
