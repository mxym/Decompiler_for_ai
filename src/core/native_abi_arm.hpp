#pragma once
#include "native_conditions.hpp"
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include <array>

namespace dfa::native {
// LOOP, XBEGIN and indirect transfers require more than flag state.
inline bool abi_flag_branch(const ZydisDecodedInstruction &ins) {
    return ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT)) &&
        xref::conditions::flag_branch(ins);
}

enum class ArmStep { Continue, Stop, Found };

// Find a witness on the sibling of a direct branch, stopping before
// either the selected edge or the queried call. The caller decides what
// can stand as a witness. Failure to find one proves nothing.
template<class State,class Visit>
bool abi_sibling(const FunctionCode &code,const FunctionCFG &cfg,std::uint32_t branch,
                 std::uint32_t selected,std::uint32_t call,unsigned &budget,unsigned &alternatives,
                 State initial,Visit visit) {
    const auto at=cfg.index_at(branch);
    if (at==FunctionCFG::absent) return false;
    const auto &b=cfg.blocks[cfg.owner[at]];
    const auto source=code.ops.find(branch);
    if (at!=b.last || !b.split() || source==code.ops.end() || !source->second.direct ||
        !abi_flag_branch(source->second.ins)) return false;
    const auto first=[&](unsigned i){return cfg.instructions[cfg.blocks[i].first].ip;};
    if (selected!=first(b.fall) && selected!=first(b.taken)) return false;
    struct Path {unsigned block; State before;};
    std::array<Path,12> work{};
    work[0]={selected==first(b.fall) ? b.taken : b.fall,initial};
    unsigned size=1;
    for (unsigned j=0;j<size;++j) {
        auto &allowance=j ? alternatives : budget;
        unsigned steps=j ? 20 : 40;
        auto [id,state]=work[j];
        while (id!=FunctionCFG::absent && steps && allowance) {
            const auto &block=cfg.blocks[id];
            unsigned i=block.first;
            for (;i<=block.last && steps && allowance;++i) {
                const auto &flow=cfg.instructions[i];
                if (flow.ip==branch || flow.ip==selected || flow.ip==call) break;
                --allowance;
                --steps;
                const auto row=code.ops.find(flow.ip);
                if (row==code.ops.end()) break;
                const auto &op=row->second;
                const auto action=visit(state,flow,op);
                if (action==ArmStep::Found) return true;
                if (action==ArmStep::Stop) break;
                if (flow.flow==Flow::Conditional && block.taken!=FunctionCFG::absent &&
                    alternatives && abi_flag_branch(op.ins) && size<work.size() &&
                    std::none_of(work.begin(),work.begin()+size,[&](const Path &p){return p.block==block.taken;}))
                    work[size++]={block.taken,state};
            }
            if (i<=block.last) break;
            id=cfg.instructions[block.last].flow==Flow::Jump ? block.taken : block.fall;
        }
    }
    return false;
}
} // namespace dfa::native
