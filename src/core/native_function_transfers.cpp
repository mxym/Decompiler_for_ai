#include "native_function.hpp"
#include "native_xref_decode.hpp"
#include "native_xref_flow.hpp"

namespace dfa::native {
// Construct predecessor records only for the function being read. Indirect
// exits do not require opening the whole-file reverse-reference index.
bool function_transfer_notes(const Image &image,FunctionRegions &regions,std::span<const FlowInstruction> ops,
                             const std::map<std::uint32_t,SwitchTable> &switches,JumpEdges &jumps,
                             TransferNotes &notes,std::vector<std::uint32_t> &destinations) {
    auto candidate=[&](const FlowInstruction &op) {
        return (op.flow==Flow::IndirectJump && !switches.contains(op.ip)) ||
               (op.flow==Flow::Call && op.target==UINT32_MAX);
    };
    if (std::none_of(ops.begin(),ops.end(),candidate)) return true;
    std::vector<std::uint64_t> edges;
    std::vector<std::uint32_t> entries{regions.initial.first};
    for (const auto &op:ops) {
        if (op.target==UINT32_MAX) continue;
        if (op.flow==Flow::Call) entries.push_back(op.target);
        else if (op.flow==Flow::Jump || op.flow==Flow::Conditional)
            edges.push_back((std::uint64_t(op.target)<<32)|op.ip);
    }
    for (const auto &[ip,table]:switches)
        table.each_transfer([&](auto target,unsigned){edges.push_back((std::uint64_t(target)<<32)|ip);});
    for (const auto &[ip,targets]:jumps)
        for (auto target:targets) edges.push_back((std::uint64_t(target)<<32)|ip);
    std::sort(entries.begin(),entries.end());
    std::sort(edges.begin(),edges.end());
    edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
    const xref::TransferPaths paths{
        [&](std::uint32_t ip)->unsigned {
            const auto it=std::lower_bound(ops.begin(),ops.end(),ip,[](const auto &op,auto key){return op.ip<key;});
            if (it==ops.begin() || it[-1].stops() || ip-it[-1].ip!=it[-1].length) return 0;
            return it[-1].length;
        },
        [&](std::uint32_t ip) {
            if (std::binary_search(entries.begin(),entries.end(),ip) || ip==image.pe.entry_rva) return true;
            const auto piece=image.function_range(ip);
            return piece && piece->first==ip;
        },
        [&](std::uint32_t ip,const auto &visit) {
            auto it=std::lower_bound(edges.begin(),edges.end(),std::uint64_t(ip)<<32);
            for (unsigned n=0;it!=edges.end() && (*it>>32)==ip;++it) {
                if (++n>64) return false;
                visit(static_cast<std::uint32_t>(*it));
            }
            return true;
        }
    };
    xref::FilePointers slots(image);
    bool all_exits=true;
    notes.clear();
    for (const auto &op:ops) {
        if (!candidate(op)) continue;
        const bool jump=op.flow==Flow::IndirectJump;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT_VISIBLE];
        xref::TransferTargets result;
        if (intel_decoder().read(image.at(op.ip,true),ins,args) && ins.operand_count_visible==1 &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && args[0].size==64) {
            const auto &v=args[0];
            xref::PointerSource source;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(v.reg.value)==ZYDIS_REGCLASS_GPR64)
                source.reg=ZydisRegisterGetId(v.reg.value);
            else if (frame_slot(v,ins.address_width))
                source={ZydisRegisterGetId(v.mem.base),true,false,v.mem.disp.value};
            else if (xref::indexed_pointer(ins,v)) source.table=true;
            else if (auto slot=xref::static_address(image,op.ip,ins,v)) {
                const auto &guards=image.guard_slots();
                if (*slot && *slot==guards.dispatch && *slot!=guards.check)
                    notes[op.ip]=" ; CFG dispatch via rax";
                else if (*slot && *slot==guards.check && *slot!=guards.dispatch)
                    notes[op.ip]=" ; CFG check";
                // A named IAT tail transfer leaves this function. There
                // is no local destination to recover from the file bytes.
                else if (jump && ordinary_import_transfer(image,op.ip,ins,v)) continue;
                else if (auto target=slots.get(*slot)) result.values.push_back(*target);
            }
            if (source.table || source.reg>=0) result=paths.resolve(image,slots,op.ip,source);
        }
        if (result.values.empty()) {
            if (jump) all_exits=false;
            continue;
        }
        if (jump) {
            all_exits &= result.complete;
            for (auto target:result.values) {
                if (!regions.locate(target).second) continue;
                auto &known=jumps[op.ip];
                if (std::find(known.begin(),known.end(),target)==known.end()) {
                    known.push_back(target);
                    destinations.push_back(target);
                }
            }
        }
        auto &text=notes[op.ip];
        text=" -> ";
        std::sort(result.values.begin(),result.values.end());
        const auto count=std::min<std::size_t>(8,result.values.size());
        for (std::size_t i=0;i<count;++i) {
            if (i) text+=", ";
            text+="+0x"+hex_rva(result.values[i]);
        }
        if (count<result.values.size()) text+=", +"+std::to_string(result.values.size()-count)+" more";
        if (!result.complete) text+=", ?";
    }
    return all_exits;
}
} // namespace dfa::native
