#pragma once
#include "native_conditions.hpp"
#include "native_function.hpp"
#include "native_abi_inputs.hpp"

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
    using Route=FunctionCFG::Route;
    struct Search {
        const FunctionCode &code;
        const FunctionCFG &cfg;
        std::uint32_t branch,selected,call;
        unsigned &budget,&alternatives;
        Visit &visit;
        AbiArrivals<State,true,12> paths;
        unsigned *allowance=nullptr;
        bool found=false;

        State begin(const State &s,unsigned &steps) {
            const bool primary=paths.active==&paths.rows.front();
            allowance=primary ? &budget : &alternatives;
            steps=primary ? 40 : 20;
            return s;
        }
        Route step(State &state,unsigned i,const FlowInstruction &flow) {
            if (!*allowance || flow.ip==branch || flow.ip==selected || flow.ip==call) return Route::Reject;
            --*allowance;
            const auto row=code.ops.find(flow.ip);
            if (row==code.ops.end()) return Route::Reject;
            const auto &op=row->second;
            const auto action=visit(state,flow,op);
            if (action==ArmStep::Found) return Route::Done;
            if (action==ArmStep::Stop) return Route::Reject;
            const auto taken=cfg.blocks[cfg.owner[i]].taken;
            if (flow.flow==Flow::Conditional && taken!=FunctionCFG::absent &&
                alternatives && abi_flag_branch(op.ins))
                paths.add(cfg.blocks[taken].first,state);
            return flow.flow==Flow::Jump ? Route::Taken : Route::Fall;
        }
        bool finish(const State &,Route end) {
            found=end==Route::Done;
            return !found;
        }
    } search{code,cfg,branch,selected,call,budget,alternatives,visit};
    search.paths.add(cfg.blocks[selected==first(b.fall) ? b.taken : b.fall].first,initial);
    search.paths.project(cfg,search);
    return search.found;
}
} // namespace dfa::native
