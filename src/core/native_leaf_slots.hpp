#pragma once

#include "native_function.hpp"
#include <iterator>

namespace dfa::native {


// Coordinates are relative to RSP on entry. Do not confuse a saved RBP,
// the return address, or the Win64 home area with private scalar storage.
struct ScalarFrame {
    using Iterator = decltype(FunctionCode::ops)::const_iterator;
    Iterator body, restore;
    std::int64_t sp=0, bp=0, top=0, bottom=0;
    ZydisRegister scratch=ZYDIS_REGISTER_NONE;
    bool pushed_word=false;

    static std::optional<ScalarFrame> find(const FunctionCode &code, const Image &image, std::uint32_t entry,
                                           bool allow_cfg=false) {
        if (code.inferred || code.fragment || code.windowed || code.overlap || (code.back_edge && !allow_cfg) ||
            !code.bound || code.ops.size()<3 || !code.partial.empty() ||
            (image.has_entry() && image.pe.entry_rva==entry)) return {};
        if (image.sysv_abi()) {
            if (!image.is_elf() || (image.bytes[7]!=0 && image.bytes[7]!=3)) return {};
        } else if (!windows_user_subsystem(image.pe.subsystem) || image.vectorcall_entry(entry)) return {};
        const auto home=image.function_home(entry);
        if (!home || home->first!=entry) return {};
        std::uint64_t next=entry;
        bool terminal=false;
        for (const auto &[ip,op]:code.ops) {
            const auto &ins=op.ins;
            // Only the graph evaluator verifies all edges. An unreachable
            // gap after a return or jump is fine there, never on fallthrough.
            if (ip!=next && !(allow_cfg && ip>next && terminal && op.incoming)) return {};
            if (op.no_return || op.non_branch_entry || ins.address_width!=64 ||
                ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
                (ins.attributes & (ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                                   ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_BRANCH_TAKEN |
                                   ZYDIS_ATTRIB_HAS_BRANCH_NOT_TAKEN))) return {};
            next=std::uint64_t(ip)+ins.length;
            terminal=ins.mnemonic==ZYDIS_MNEMONIC_RET || ins.mnemonic==ZYDIS_MNEMONIC_JMP;
        }
        if (next>home->second || next>*code.bound) return {};
        ScalarFrame f{code.ops.begin(),std::prev(code.ops.end())};
        auto &first=f.body, &last=f.restore;
        auto reg=[](const ZydisDecodedOperand &v,ZydisRegister r) {
            return v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.reg.value==r;
        };
        auto one=[&](Iterator it,ZydisMnemonic m,ZydisRegister r) {
            const auto &op=it->second;
            return op.ins.mnemonic==m && op.ins.length==1 && reg(op.ops[0],r);
        };
        auto adjust=[&](Iterator it,ZydisMnemonic m) -> std::int64_t {
            const auto &op=it->second;
            if (op.ins.mnemonic!=m || !reg(op.ops[0],ZYDIS_REGISTER_RSP) ||
                op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
            const auto n=op.ops[1].imm.value.s;
            return n>0 && n<=0x100000 && n%8==0 ? n : 0;
        };
        if (last->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET || last->second.ins.length!=1 ||
            last->second.ins.operand_count_visible) return {};
        if (first->second.ins.mnemonic==ZYDIS_MNEMONIC_ENDBR64) ++first;

        const bool saved=one(first,ZYDIS_MNEMONIC_PUSH,ZYDIS_REGISTER_RBP);
        if (saved) {
            f.sp=f.top=-8;
            ++first;
            // Win64 may need one additional nonvolatile scratch GPR.
            // Exclude its save from the locals and require a matching POP.
            if (!image.sysv_abi() && (one(first,ZYDIS_MNEMONIC_PUSH,ZYDIS_REGISTER_RSI) ||
                                      one(first,ZYDIS_MNEMONIC_PUSH,ZYDIS_REGISTER_RDI))) {
                f.scratch=first->second.ops[0].reg.value;
                f.sp=f.top=-16;
                ++first;
            }
        }
        // GCC commonly sets RBP before allocating; Clang on Windows can
        // set it to an interior point using LEA after the allocation.
        auto establish=[&] {
            const auto &op=first->second;
            if (!saved || f.bp || op.ins.operand_count_visible!=2 || !reg(op.ops[0],ZYDIS_REGISTER_RBP)) return;
            const auto &v=op.ops[1];
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && reg(v,ZYDIS_REGISTER_RSP)) f.bp=f.sp;
            else if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                     v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE &&
                     v.mem.disp.value>=0 && v.mem.disp.value<=f.top-f.sp) f.bp=f.sp+v.mem.disp.value;
            else return;
            ++first;
        };
        // Win64 Clang can reserve eight private bytes with PUSH RAX
        // between PUSH RBP and MOV RBP,RSP. This gives *no* known value:
        // as with SUB, every read still needs an exact prior definition.
        // Require ADD RSP,8 below; POP to any register is not a discard.
        f.pushed_word=saved && !image.sysv_abi() && f.scratch==ZYDIS_REGISTER_NONE &&
                      one(first,ZYDIS_MNEMONIC_PUSH,ZYDIS_REGISTER_RAX);
        if (!f.pushed_word) establish();
        const auto size=f.pushed_word ? 8 : adjust(first,ZYDIS_MNEMONIC_SUB);
        if (size) {
            f.sp-=size;
            ++first;
        }
        if (f.pushed_word && first->second.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return {};
        establish();
        if (saved && !f.bp) return {};
        f.bottom=(!size && image.sysv_abi()) ? f.sp-128 : f.sp; // SysV leaf red zone only.
        // A return-value diamond may join at the start of the epilogue.
        // No jump may bypass even one of its restores.
        auto retire=[&] {
            if (first==last || last->second.incoming) return false;
            --last;
            return true;
        };
        if (saved && f.bp==f.top && std::prev(last)->second.ins.mnemonic==ZYDIS_MNEMONIC_LEAVE) {
            if (f.scratch!=ZYDIS_REGISTER_NONE || !retire() || last->second.ins.length!=1) return {};
        } else {
            if (saved && (!retire() || !one(last,ZYDIS_MNEMONIC_POP,ZYDIS_REGISTER_RBP))) return {};
            if (f.scratch!=ZYDIS_REGISTER_NONE && (!retire() || !one(last,ZYDIS_MNEMONIC_POP,f.scratch))) return {};
            if (size && (!retire() || adjust(last,ZYDIS_MNEMONIC_ADD)!=size)) return {};
        }
        if (first==last) return {};
        return f;
    }

    std::optional<std::int64_t> offset(const ZydisDecodedOperand &v) const {
        if (!frame_slot(v,64) || (v.mem.base==ZYDIS_REGISTER_RBP && !bp) ||
            (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64)) return {};
        return (v.mem.base==ZYDIS_REGISTER_RBP ? bp : sp)+v.mem.disp.value;
    }

    // Each definition borrows its source name from one verified slot.
    using Definitions=std::map<std::uint32_t,std::string_view>;
    bool named_definitions(const Image &,const FunctionCode &,const Project &,Definitions &out) const;
};

class ScalarCalls;
// Build a local SSA graph only for a fully decoded, balanced frame.
// Failure never publishes a prefix of a partially translated function.
std::optional<std::string> scalar_flow(const Image &,const FunctionCode &,std::uint32_t entry,
                                       unsigned result_width,std::vector<NativeLine> &rows,
                                       std::vector<NativeLine> &compact,std::vector<NativeSourceMap> *sources,
                                       ScalarCalls &calls);
} // namespace dfa::native
