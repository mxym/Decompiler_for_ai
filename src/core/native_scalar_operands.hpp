#pragma once
#include "native_leaf_slots.hpp"
#include "native_decode.hpp"
#include "native_abi.hpp"
#include <array>

namespace dfa::native {

// Immutable operands for a scalar expression over a verified frame.
// Positions are relative to body, with one synthetic result use at
// restore. Iterators borrow the FunctionCode for this rendering only.
struct ScalarOperands {
    using It=ScalarFrame::Iterator;
    static constexpr unsigned absent=UINT32_MAX,entry=absent-1;
    struct Step {
        It row;
        unsigned reads=0,writes=0;
        std::array<unsigned,16> inputs;
        unsigned memory=absent,argument=0;
        bool store=false,initial=false;
        explicit Step(It it):row(it) { inputs.fill(absent); }
        bool incoming(ZydisRegister reg) const {
            const auto id=gpr_number(reg);
            return id>=0 && inputs[id]==entry;
        }
    };
    // Exactly one nontrivial phi can be printed as a scalar choice.
    // The operands are definitions, never snapshots from arm traversal.
    struct Choice {
        unsigned branch,fall_end,taken,taken_end,join;
        unsigned yes=absent,no=absent;
        bool guarded() const { return taken==join; }
        bool arm(unsigned pos) const { return pos>branch && pos<join; }
        bool bind(unsigned a,unsigned b);
    };
    std::vector<Step> steps;
    std::optional<Choice> choice;
    bool homes=false,stores=false,pointee=false;
    unsigned result() const { return static_cast<unsigned>(steps.size()-1); }
    bool arm(unsigned pos) const { return choice && choice->arm(pos); }
    bool lower(const Image &image,const FunctionCode &code,const ScalarFrame &frame);
};

// A straight-line product is small enough for one bit per physical
// instruction. A retained bit names both an evaluated definition and
// its source row. The synthetic use of RAX corresponds to RET.
struct ProductExpression {
    std::uint64_t retained=0,high=0;
    unsigned inputs=0;
    bool wide=false;
    std::string text;
};
std::optional<ProductExpression> product_expression(const Image &image,const FunctionCode &code);
} // namespace dfa::native
