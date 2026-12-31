#include "cfg/transfer_coverage.hpp"
#include "native_function.hpp"
#include "native_abi_frame.hpp"
#include "native_abi_inputs.hpp"
#include "native_micro_ir.hpp"
#include <algorithm>

namespace dfa::native {
TailEdge TailEdges::destination(const FlowInstruction &op) const {
    const auto &ops=listing.ops;
    if (op.flow!=Flow::Jump || op.target==UINT32_MAX || op.target==range.start ||
        (range.end && op.target>=range.start && op.target<*range.end) ||
        std::ranges::binary_search(ops,op.target,{},&FlowInstruction::ip)) return TailEdge::Local;
    if (image.at(op.target,true).empty()) return TailEdge::Unverified;
    // A cold piece can lie outside the primary span. Never promote a jump
    // to a chained fragment, a shared epilogue or an interior label.
    if (const auto dst=image.runtime_piece(op.target)) {
        if (dst->entry==range.start) return TailEdge::Local;
        if (dst->entry!=op.target) return TailEdge::Unverified;
        if (const auto src=image.runtime_piece(op.ip); src && src->entry==dst->entry)
            return TailEdge::Local;
        return TailEdge::Direct;
    }
    const auto &exports=image.executable_exports();
    if (std::binary_search(exports.begin(),exports.end(),op.target)) return TailEdge::Direct;
    return TailEdge::Unverified;
}

// Reuse the ABI join solver. Only publish sites after the whole solve:
// an unbalanced back edge invalidates even a previously visited site.
void TailEdges::frames() {
    restored.emplace();
    if (listing.overlapping || listing.ops.size()>TailBudget::instructions || listing.ops.empty() ||
        listing.ops.front().ip!=range.start || listing.resume || listing.malformed || listing.truncated) return;
    const FunctionCFG cfg(listing,{},range);
    if (cfg.has_extra_entry(range.start)) return;
    struct Frame : AbiFrame {
        std::optional<AbiChange> merge(const Frame &other) const {
            if (*this!=other) return {};
            return false;
        }
    };
    AbiBudget budget{TailBudget::visits};
    const auto &abi=image.sysv_abi() ? sysv64_abi : win64_abi;
    std::vector<std::uint32_t> sites;
    const auto advance=[&](unsigned id,Frame &frame) {
        const auto &block=cfg.blocks[id];
        for (auto i=block.first;i<=block.last;++i) {
            if (!budget.spend()) return false;
            const auto &ins=cfg.instructions[i];
            if (ins.interrupt) return false;
            if (ins.flow==Flow::Jump && frame.sp==0) sites.push_back(ins.ip);
            if (ins.flow==Flow::Call && (!abi.call_frame(frame.sp) || ins.target==ins.ip+ins.length)) return false;
            if (ins.flow!=Flow::Next) continue;
            const auto op=cfg.micro_ir().read(image,ins.ip,ins.length);
            if (!op || micro::opaque(*op.ins)) return false;
            for (unsigned j=0;j<op.ins->operand_count_visible;++j) {
                const auto &v=op.operands[j];
                if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
                const auto slot=frame.address(v);
                if ((v.mem.base==ZYDIS_REGISTER_RSP && slot==AbiFrame::none) ||
                    (slot!=AbiFrame::none && slot<8 && slot+int(v.size/8)>0)) return false;
            }
            if (!frame.step(*op.ins,op.operands.data(),true)) return false;
        }
        return true;
    };
    if (abi_inputs(cfg,0,unsigned(cfg.blocks.size()),Frame{},TailBudget::joins,advance)) {
        std::ranges::sort(sites);
        *restored=std::move(sites);
    }
}

TailEdge TailEdges::classify(const FlowInstruction &op) {
    const auto target=destination(op);
    if (target!=TailEdge::Direct) return target;
    if (!restored) frames();
    return std::binary_search(restored->begin(),restored->end(),op.ip) ? target : TailEdge::Unverified;
}

// A direct CALL that takes its own return address off the stack as a
// register input need not return to the byte after the CALL. Limit this
// test to an entry POP, optionally preceded by CLD. No speculative walk.
bool consumes_return(const Image &image,const FlowInstruction &op) {
    if (op.flow!=Flow::Call || op.target==UINT32_MAX || op.target==op.ip+op.length) return false;
    auto bytes=image.at(op.target,true);
    if (!bytes.empty() && bytes.front()==0xfc) bytes=bytes.subspan(1);
    if (!bytes.empty() && (bytes.front()&0xf0)==0x40) bytes=bytes.subspan(1);
    return !bytes.empty() && (bytes.front()&0xf8)==0x58;
}

namespace {
struct ReturnGaps {
    const Image &image;
    FlowInstruction prev{},prior{};
    bool consumed=false,stack=false;
    void step(FlowInstruction op) {
        if (op.flow==Flow::Call && !consumed) consumed=consumes_return(image,op);
        if (!stack && op.flow==Flow::Stop && prev.length && prev.ip+prev.length==op.ip) {
            const auto bytes=image.at(op.ip,true);
            if (!bytes.empty() && (bytes[0]==0xc3 || bytes[0]==0xc2)) {
                const auto last=image.at(prev.ip,true);
                ZydisDecodedInstruction ins{};
                ZydisDecodedOperand operands[ZYDIS_MAX_OPERAND_COUNT]{};
                if (intel_decoder().read(last,ins,operands)) {
                    const auto &dst=operands[0];
                    const bool change=dst.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                        dst.mem.base==ZYDIS_REGISTER_RSP && dst.mem.index==ZYDIS_REGISTER_NONE &&
                        !dst.mem.disp.value && (dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE);
                    if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH || (change && prior.flow==Flow::Call &&
                        prior.ip+prior.length==prev.ip && prior.target==prev.ip)) stack=true;
                }
            }
        }
        prior=prev;
        prev=op;
    }
    void report(std::string &scope) const {
        if (stack) scope+="; unresolved return target (stack-written RET)";
        if (consumed) scope+="; unresolved CALL continuation (callee pops return address)";
    }
};
}
void append_return_gap(std::string &scope,const Image &image,const FunctionCode &code) {
    ReturnGaps gaps{image};
    for (const auto &[ip,op]:code.ops) gaps.step(op.as_flow(ip,image.pe.subsystem));
    gaps.report(scope);
}
void append_return_gap(std::string &scope,const Image &image,std::span<const FlowInstruction> ops) {
    ReturnGaps gaps{image};
    for (auto op:ops) gaps.step(op);
    gaps.report(scope);
}
}
