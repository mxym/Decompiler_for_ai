#include "native_frame.hpp"
#include "native_abi.hpp"
#include "native_abi_inputs.hpp"
#include "native_micro_ir.hpp"
#include "native_decode.hpp"
#include "native_leaf_slots.hpp"
#include "native_local.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <array>
#include <bit>

namespace dfa::native {
namespace {
using U32=std::uint32_t;
using Reg=ZydisRegister;
Reg full(Reg r) { return enclosing64(r); }
unsigned mask(Reg r) {
    r=full(r);
    if (r>=ZYDIS_REGISTER_RAX && r<=ZYDIS_REGISTER_R15) return 1u<<(r-ZYDIS_REGISTER_RAX);
    // A read of the enclosing YMM or ZMM can observe the low 128 bits.
    if (r>=ZYDIS_REGISTER_ZMM6 && r<=ZYDIS_REGISTER_ZMM15) return 1u<<(16+r-ZYDIS_REGISTER_ZMM0);
    if (r>=ZYDIS_REGISTER_YMM6 && r<=ZYDIS_REGISTER_YMM15) return 1u<<(16+r-ZYDIS_REGISTER_YMM0);
    return 0;
}
unsigned operands(const ZydisDecodedOperand &v) {
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) return mask(v.reg.value);
    if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) return mask(v.mem.base)|mask(v.mem.index);
    return 0;
}
bool implicit_touches(const Image &image,const FunctionCode &code,U32 ip,const FunctionOp &op,unsigned forbidden,
                      unsigned *copies=nullptr) {
    const auto &ins=op.ins;
    if (ins.mnemonic==ZYDIS_MNEMONIC_CALL || visible_data(ins)) return false;
    const auto row=micro_op(image,code,ip,op);
    if (!row) return true;
    for (const auto &v:row.operands.subspan(ins.operand_count_visible)) {
        const auto touched=operands(v);
        if (touched&forbidden) return true;
        if (copies) *copies&=~touched;
    }
    return false;
}
// A direct slot requires one memory operand and no second observation
// of RSP. Keep an invalid access distinct from an unrelated instruction.
constexpr unsigned sp=1u<<4;
enum class FrameInputs { Intact, Stores, Escaped };
struct FrameAccess {
    unsigned visible=0;
    const ZydisDecodedOperand *slot=nullptr;
    explicit FrameAccess(const FunctionOp &op) {
        unsigned addresses=0;
        for (unsigned i=0;i<op.ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            const auto used=operands(v);
            visible|=used;
            if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                slot=&v;
                ++addresses;
            } else if (used&sp) ++addresses;
        }
        if (slot && (addresses!=1 || slot->mem.base!=ZYDIS_REGISTER_RSP ||
            !frame_slot(*slot,op.ins.address_width) || !slot->size || slot->size%8 ||
            bit_string_index(op.ins,op.ops))) slot=nullptr;
    }
    FrameInputs inputs(const Image &image,const FunctionCode &code,U32 ip,const FunctionOp &op,
                       std::int64_t first) const {
        if ((visible&sp) && !slot) return FrameInputs::Escaped;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return FrameInputs::Stores;
        if (slot) return (slot->actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && slot->mem.disp.value+slot->size/8>first
            ? FrameInputs::Stores : FrameInputs::Intact;
        const auto row=micro_op(image,code,ip,op);
        return row && !row.memory().writes ? FrameInputs::Intact : FrameInputs::Stores;
    }
};
std::int64_t frame_change(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    if ((ins.mnemonic!=ZYDIS_MNEMONIC_SUB && ins.mnemonic!=ZYDIS_MNEMONIC_ADD) ||
        ins.operand_count_visible!=2 || v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        v[0].reg.value!=ZYDIS_REGISTER_RSP || v[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    const auto n=v[1].imm.value.s;
    return n<INT32_MIN || n>INT32_MAX ? 0 : ins.mnemonic==ZYDIS_MNEMONIC_SUB ? n : -n;
}
constexpr unsigned allocation_limit=4096;
unsigned adjust(const FunctionOp &op,ZydisMnemonic m) {
    if (op.ins.mnemonic!=m) return 0;
    const auto n=frame_change(op.ins,op.ops)*(m==ZYDIS_MNEMONIC_SUB ? 1 : -1);
    return n>0 && n<=allocation_limit && !(n%8) ? static_cast<unsigned>(n) : 0;
}
Reg saved_register(const FunctionOp &op) {
    return op.ins.operand_width==64 && op.ins.operand_count_visible==1 &&
           op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER ? op.ops[0].reg.value : ZYDIS_REGISTER_NONE;
}
bool marked(const Image &image,U32 ip) {
    return image.project && (!image.project->comment(ip).empty() || !image.project->label(ip).empty());
}

bool home(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && v.size==64 &&
           v.mem.base==ZYDIS_REGISTER_RSP && v.mem.index==ZYDIS_REGISTER_NONE &&
           v.mem.segment==ZYDIS_REGISTER_SS;
}

// Reject a conflicting entry even with a declaration. Check the straight
// prefix for an actual argument read, a nonvolatile input other than a
// save, or a possible SysV stack argument. A later branch need not use
// every declared argument.
bool consistent_entry(const Image &image,U32 target,const AbiDescriptor &abi,unsigned args) {
    auto bytes=image.at(target,true);
    if (auto range=image.function_range(target)) {
        if (range->first!=target || range->second<=target) return false;
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),range->second-target));
    }
    unsigned defined=0,seen=0;
    bool frame=false;
    for (unsigned n=0;n<16 && !bytes.empty();++n) {
        MicroInstruction decoded;
        auto &[ins,v]=decoded;
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,v)))
            return false;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(ins,image.pe.subsystem)) break;
        bytes=bytes.subspan(ins.length);
        if (address_hint(ins)) continue;
        const auto op=micro_op(decoded);
        if (abi.id==AbiId::SysV64) for (const auto &x:op.operands)
            if (x.type==ZYDIS_OPERAND_TYPE_MEMORY && x.mem.disp.value>0 &&
                (x.mem.base==ZYDIS_REGISTER_RSP || (frame && x.mem.base==ZYDIS_REGISTER_RBP))) return false;
        const auto regs=op.gprs();
        if (!(ins.mnemonic==ZYDIS_MNEMONIC_PUSH && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER) &&
            !(ins.mnemonic==ZYDIS_MNEMONIC_MOV && home(v[0]))) {
            const auto live=regs.read&~defined;
            if (live&abi.preserved_gpr()) return false;
            seen|=live&args;
        }
        frame|=copy_stack_base(ins,v);
        for (auto bits=regs.written;bits;bits&=bits-1) {
            const auto id=std::countr_zero(bits);
            if (op.gpr(id).replaced==UINT64_MAX) defined|=1u<<id;
        }
    }
    return seen!=0;
}

// A private call can consume additional registers or a hidden stack
// argument. Require an ordinary, non-variadic declaration from matching
// debug information before omitting an input copy or SysV alignment slot.
struct Callees {
    const Image &image;
    std::vector<U32> accepted;
    bool ordinary(U32 target) {
        if (std::find(accepted.begin(),accepted.end(),target)!=accepted.end()) return true;
        const auto &abi=abi_at(image,target);
        const auto slots=abi.gprs;
        if (slots.empty() || accepted.size()>=8 || image.at(target,true).empty() ||
            !import_thunk_name(image,target).empty()) return false;
        auto types=Project::automatic(image,target);
        if (!types || types->parameter(target,static_cast<unsigned>(slots.size())).bits ||
            (image.project && image.project->typed(target))) return false;
        unsigned args=0;
        for (unsigned i=0;i<slots.size() && types->parameter(target,i).bits;++i) args|=1u<<slots[i];
        if (!args || !consistent_entry(image,target,abi,args)) return false;
        const auto display=image.display_name(target);
        std::string_view symbol=display;
        if (symbol.starts_with("sym:")) symbol.remove_prefix(4);
        else if (symbol.starts_with("export:")) symbol.remove_prefix(7);
        if (!display.empty() && symbol!=types->label(target)) return false;
        accepted.push_back(target);
        return true;
    }
};

// Win64 defines four incoming home slots. MSVC saves GPRs there before
// adjusting RSP. XMM6..15 are saved inside the private allocation instead.
// Accept only legacy 128-bit moves; VEX loads also clear upper lanes.
constexpr unsigned vectors=0xffff0000u;
struct SlotMove {
    unsigned id,disp;
    bool load;
    unsigned bit() const { return 1u<<id; }
    bool vector() const { return id>=16; }
};
std::optional<SlotMove> slot_move(const FunctionOp &op,bool red_zone=false) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVAPS &&
        m!=ZYDIS_MNEMONIC_MOVAPD && m!=ZYDIS_MNEMONIC_MOVDQA) return {};
    if (ins.operand_count_visible!=2 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
    const bool load=op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
    const auto &mem=op.ops[load],&reg=op.ops[!load];
    if (!frame_slot(mem,ins.address_width) || mem.mem.base!=ZYDIS_REGISTER_RSP ||
        reg.type!=ZYDIS_OPERAND_TYPE_REGISTER || mem.size!=reg.size) return {};
    const auto d=mem.mem.disp.value;
    if (red_zone ? d>=0 || d%8 || d<-int(sysv64_abi.red_zone) || m!=ZYDIS_MNEMONIC_MOV :
                   d<0 || d>4096+8*8+32) return {};
    const auto r=reg.reg.value;
    unsigned id;
    if (m==ZYDIS_MNEMONIC_MOV && reg.size==64 && nonvolatile_gpr(r,red_zone))
        id=r-ZYDIS_REGISTER_RAX;
    else if (m!=ZYDIS_MNEMONIC_MOV && reg.size==128 && r>=ZYDIS_REGISTER_XMM6 && r<=ZYDIS_REGISTER_XMM15)
        id=16+r-ZYDIS_REGISTER_XMM0;
    else return {};
    return SlotMove{id,static_cast<unsigned>(red_zone ? -d : d),load};
}

// Require a straight-line prologue and exact agreement with the PE's
// independent unwind records. Keep one immutable offset per saved register.
// The path state below tracks which of these slots are still live.
using Offsets=std::array<unsigned,32>;
enum class SlotUse { Body, Pushes, VectorPrefix, Epilogue };
struct VerifiedSaves {
    Win64PointerFrame frame;
    unsigned xmm;
};
std::optional<VerifiedSaves> checked_slots(const Image &image,const FunctionCode &code,
        std::optional<unsigned> all,bool calls,Offsets &offsets,SlotUse use=SlotUse::Body,bool recursive=false,
        std::vector<const FunctionOp *> *saves=nullptr) {
    Win64Prologue p;
    const auto start=code.ops.begin()->first;
    unsigned prior_end=0;
    for (const auto &[ip,op]:code.ops) {
        const auto end=ip-start+op.ins.length;
        const auto cat=op.ins.meta.category;
        if ((use==SlotUse::Epilogue ? ip-start>=255 : end>255) || (op.incoming && !(recursive && ip==start)) ||
            cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR ||
            cat==ZYDIS_CATEGORY_UNCOND_BR || op.ins.mnemonic==ZYDIS_MNEMONIC_RET) break;
        if (use==SlotUse::VectorPrefix && (ip-start!=prior_end || op.non_branch_entry || op.remote_label)) break;
        prior_end=end;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            if (!p.push(end,saved_register(op))) return {};
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
            if (!p.allocate(end,n) || !p.aligned()) return {};
        } else if (const auto move=slot_move(op); move && !move->load) {
            if (use==SlotUse::Pushes) continue;
            if (move->vector()) {
                if ((calls && move->disp<32) || !p.spill(end,move->id-16,move->disp)) return {};
                if (saves) saves->push_back(&op);
            } else if (use==SlotUse::Epilogue || !p.home(end,move->id,move->disp)) return {};
            offsets[move->id]=move->disp;
        } else if (use==SlotUse::VectorPrefix && !address_hint(op.ins) &&
                   (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    full(op.ops[0].reg.value)==ZYDIS_REGISTER_RSP)) {
            break;
        }
    }
    if (!p.frame.bytes || (all && p.saved()!=*all)) return {};
    const auto &[last,op]=*code.ops.rbegin();
    if (code.separate_cleanup) {
        if (!code.bound || std::uint64_t(last)+op.ins.length>*code.bound ||
            !image.matches_cleanup_frame(start,*code.bound,p.proof())) return {};
    } else if (!image.matches_frame(start,last+op.ins.length,p.proof())) return {};
    p.frame.body=start+p.proof().back().end;
    return VerifiedSaves{p.frame,p.xmm()<<16};
}

struct Frame {
    std::array<Reg,8> saves{};
    unsigned count=0,active=0,allocation=0;
    bool closing=false,padding=false;
    unsigned depth() const {return allocation+count*8;}
    bool restored() const {return !depth() && !active;}
    bool call(const FunctionOp &op,bool sysv,bool recursive) const {
        const auto &abi=sysv ? sysv64_abi : win64_abi;
        return !closing && op.ins.mnemonic==ZYDIS_MNEMONIC_CALL && (!op.destination || recursive) &&
               op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && allocation>=abi.shadow &&
               abi.call_frame(-std::int64_t(depth()));
    }
    bool operator==(const Frame &) const =default;
};

struct FrameInput : Frame {
    bool live=false;
    std::optional<AbiChange> merge(const FrameInput &other) {
        if (!Frame::operator==(other)) return {};
        if (live || !other.live) return AbiChange{false};
        live=true;
        return AbiChange{true,true};
    }
};

enum class FrameStep { Reject, Next, Exit };

// Joins require identical physical state. Only the continued lifetime
// of a recursive argument may grow. A replay checks that argument
// without publishing another copy of an already hidden operation.
template<class Visit>
bool frame_paths(const Image &image,const FunctionCode &code,unsigned pointer,Visit visit) {
    if (code.ops.empty() || !code.jumps.empty() || !code.local_dispatch_closed()) return false;
    const auto &cfg=function_cfg(image,code);
    const auto entry=code.ops.begin()->first;
    if (cfg.has_extra_entry(entry) || cfg.instructions.size()!=code.ops.size() ||
        cfg.switch_edges.size()>code.ops.size()*8+256 || !cfg.linked_tables(code)) return false;
    unsigned visited=0;
    const auto transfer=[&](unsigned id,FrameInput &state,bool replay) {
        if (!replay) ++visited;
        const auto &b=cfg.blocks[id];
        auto it=code.ops.find(cfg.instructions[b.first].ip);
        for (auto i=b.first;i<=b.last;++i,++it) {
            if (it==code.ops.end() || it->first!=cfg.instructions[i].ip) return false;
            const auto &[ip,op]=*it;
            const auto m=op.ins.mnemonic;
            // The address is live on entry, after its formation and
            // on return from each recursive invocation.
            if (pointer && (m==ZYDIS_MNEMONIC_CALL ||
                (m==ZYDIS_MNEMONIC_LEA && op.ops[1].mem.base==ZYDIS_REGISTER_RSP))) state.live=true;
            else if (state.live && m!=ZYDIS_MNEMONIC_RET) {
                const auto row=micro_op(image,code,ip,op);
                if (!row) return false;
                for (const auto &v:row.operands) if (operands(v)&pointer) {
                    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                        v.size>=32) state.live=false;
                    else if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || m!=ZYDIS_MNEMONIC_MOV ||
                             v.actions!=ZYDIS_OPERAND_ACTION_READ || !v.size || v.size>64 ||
                             op.ins.address_width!=64 || v.mem.index!=ZYDIS_REGISTER_NONE ||
                             v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.disp.value) return false;
                }
            }
            if (cfg.instructions[i].flow==Flow::IndirectJump && m!=ZYDIS_MNEMONIC_JMP) return false;
            switch (visit(it,state,replay)) {
            case FrameStep::Reject: return false;
            case FrameStep::Exit:
                return i==b.last && b.exit!=FunctionCFG::Exit::None &&
                       b.fall==FunctionCFG::absent && b.taken==FunctionCFG::absent &&
                       (!state.live || m==ZYDIS_MNEMONIC_RET);
            case FrameStep::Next: break;
            }
            if (i!=b.last) continue;
            if (b.taken!=FunctionCFG::absent) {
                const auto target=cfg.instructions[cfg.blocks[b.taken].first].ip;
                const auto dest=code.ops.find(target);
                if (dest==code.ops.end() || op.destination!=&dest->second ||
                    !dest->second.incoming || op.direct!=target) return false;
            }
            if (b.exit!=FunctionCFG::Exit::None &&
                (!op.exit_import || state.live || b.fall==FunctionCFG::absent)) return false;
        }
        return true;
    };
    FrameInput initial;
    initial.live=pointer!=0;
    const auto n=unsigned(cfg.blocks.size());
    return abi_inputs(cfg,0,n,initial,unsigned(code.ops.size()),transfer) && visited==n;
}

struct RecursiveFrame {
    bool plain=false;
    unsigned pointer=0,needed=0,available=UINT32_MAX;
    explicit operator bool() const {return plain || pointer;}
};

// A self call starts a fresh frame. A jump to the prologue would
// repeat the saves in the same invocation. When a private address
// is passed, require an initialized qword on every such call.
RecursiveFrame recursive_frame(const Image &image,const FunctionCode &code) {
    const auto &[start,entry]=*code.ops.begin();
    if (!entry.non_branch_entry || !code.local_dispatch_closed()) return {};
    unsigned calls=0,pointer=0;
    bool ready=false,passed=true;
    std::optional<std::int64_t> slot;
    for (const auto &[ip,op]:code.ops) {
        const auto m=op.ins.mnemonic;
        if (ip!=start && op.non_branch_entry) return {};
        if (slot && (op.incoming || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                     op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(op.ins,image.pe.subsystem)))
            return {};
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) {
            passed&=op.destination && slot && ready;
            if (!op.destination) continue;
            if (op.destination!=&entry || op.direct!=start || m!=ZYDIS_MNEMONIC_CALL ||
                op.no_return || op.ins.raw.prefix_count || !op.ins.raw.imm[0].is_relative) return {};
            ++calls;
            slot.reset();
        } else if (m==ZYDIS_MNEMONIC_LEA && op.ops[1].mem.base==ZYDIS_REGISTER_RSP) {
            const auto dst=op.ops[0].reg.value;
            if (dst!=ZYDIS_REGISTER_RCX && dst!=ZYDIS_REGISTER_RDX &&
                dst!=ZYDIS_REGISTER_R8 && dst!=ZYDIS_REGISTER_R9) return {};
            if (slot || (pointer && pointer!=mask(dst))) return {};
            pointer=mask(dst);
            slot=op.ops[1].mem.disp.value;
            ready=false;
        } else if (slot && m==ZYDIS_MNEMONIC_MOV && home(op.ops[0]) && op.ops[0].mem.disp.value==*slot)
            ready=true;
    }
    if (!calls || calls!=entry.incoming || slot || (pointer && !passed)) return {};
    return {!pointer,pointer};
}

// Preserve the exact RSP coordinate system for ordinary data moves.
// An incoming argument starts above the return address and any ABI
// home slots. Private scalar slots are disjoint from those homes,
// but could alias an XMM save, so keep that combination unsupported.
bool separate_data(const FunctionOp &op,FrameAccess access,const Frame &state,unsigned slots,const AbiDescriptor &abi) {
    const auto m=op.ins.mnemonic;
    if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVZX &&
        m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_MOVD && m!=ZYDIS_MNEMONIC_MOVQ) return false;
    if (op.ins.operand_count_visible!=2 || op.ins.operand_count!=2 || !access.slot ||
        access.slot->size>64 || access.slot->mem.disp.value<0) return false;
    const auto &mem=*access.slot;
    const auto d=static_cast<std::uint64_t>(mem.mem.disp.value);
    return (access.slot==op.ops+1 && d>=state.depth()+abi.entry_stack()) ||
           (!(slots&vectors) && d+mem.size/8<=state.allocation);
}

// With a corroborated push/allocation frame, [rsp+d] has a stable
// meaning if all visible accesses use exactly the same depth. Preserve
// each access, including outgoing stack arguments. Exclude the saves,
// the return address and any escape of the stack pointer.
bool fixed_access(const FunctionOp &op,FrameAccess access,const Frame &state,unsigned &depth,
                  unsigned slots,const Offsets &offsets,RecursiveFrame &recursive) {
    if (!state.allocation || state.closing || state.padding) return false;
    const auto &ins=op.ins;
    const auto here=state.depth();
    if (depth && here!=depth) return false;
    if (recursive.pointer && ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
        const auto &src=op.ops[1].mem;
        if (ins.address_width!=64 || mask(op.ops[0].reg.value)!=recursive.pointer ||
            src.base!=ZYDIS_REGISTER_RSP || src.index!=ZYDIS_REGISTER_NONE ||
            src.disp.value<32 || src.disp.value%8 || src.disp.value>state.allocation-8) return false;
        depth=here;
        return true;
    }
    if (!access.slot || access.slot->mem.disp.value<0 || access.slot->size>256 ||
        (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK)) return false;
    // Use the decoded memory width, including vector spills, conditional
    // reads and byte SETcc stores. No address generation, implicit stack
    // operations, variable-indexed bit strings or gather/scatter accesses.
    switch (ins.meta.category) {
    case ZYDIS_CATEGORY_DATAXFER: case ZYDIS_CATEGORY_BINARY: case ZYDIS_CATEGORY_LOGICAL:
    case ZYDIS_CATEGORY_LOGICAL_FP: case ZYDIS_CATEGORY_CONVERT: case ZYDIS_CATEGORY_CMOV:
    case ZYDIS_CATEGORY_SETCC: case ZYDIS_CATEGORY_SHIFT: case ZYDIS_CATEGORY_ROTATE:
    case ZYDIS_CATEGORY_SSE: case ZYDIS_CATEGORY_AVX: case ZYDIS_CATEGORY_AVX2: break;
    default: return false;
    }
    const auto &mem=*access.slot;
    const auto d=static_cast<std::uint64_t>(mem.mem.disp.value);
    if (d+mem.size/8>state.allocation && d<here+8) return false;
    // An incoming argument accesses the previous invocation's allocation.
    // A passed slot must stay separate from those accesses. Otherwise
    // check the entire byte interval against every recursive call site.
    if (recursive.pointer && d+mem.size/8>here+40) return false;
    if (recursive.plain && d>=here+8) {
        if (d+mem.size/8>here+8+allocation_limit) return false;
        recursive.needed=std::max(recursive.needed,static_cast<unsigned>(d+mem.size/8-here-8));
    }
    // Check the full interval, including a spill beginning below a save.
    if (slots) for (unsigned i=22;i<offsets.size();++i)
        if ((slots&(1u<<i)) && d<offsets[i]+16 && d+mem.size/8>offsets[i]) return false;
    depth=here;
    return true;
}

struct Copy {
    U32 ip;
    unsigned bit,bits;
    std::string_view name;
};

bool named_read(const FunctionOp &,unsigned,const Copy &);

// At every join, including a back edge, all incoming paths must agree on
// the complete live frame. Visit each instruction once. Interleaved ordinary
// arithmetic may not use hidden stack state or touch a register before its
// save or after its restoration.
std::vector<U32> frame_rows(const Image &image,const FunctionCode &code,const FunctionBody &body,
                            unsigned &depth,bool &frame) {
    const bool sysv=image.sysv_abi();
    const bool names=code.automatic_types && !code.operand_names.empty() && code.ops.size()<=512;
    unsigned all=0,slots=0;
    Offsets offsets{};
    bool call=false,allocated=false,padding=false,initial=true,keep_stack=false,detached=false;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (reg==ZYDIS_REGISTER_RAX) {
                // Only hide an untouched incoming RAX. A computed
                // value may be a real stack argument.
                if (!sysv || padding || op.incoming || !code.automatic_types) return {};
                keep_stack|=!initial;
                padding=true;
            } else {
                if (!nonvolatile_gpr(reg,sysv) || (all&mask(reg))) return {};
                if (op.incoming) initial=false;
                all|=mask(reg);
            }
        } else {
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64 || op.incoming) initial=false;
            if (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL) call=true;
            else if (adjust(op,ZYDIS_MNEMONIC_SUB)) {
                allocated=true;
                if (op.live_flags_after && !keep_stack) keep_stack=frame_flags_used(image,code,ip,op);
            } else if (op.live_flags_after && adjust(op,ZYDIS_MNEMONIC_ADD)) {
                if (!keep_stack) keep_stack=frame_flags_used(image,code,ip,op);
            } else if ((!sysv || names) && op.ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (const auto move=slot_move(op,sysv)) {
                    if (sysv) {
                        if (std::ranges::find(offsets,move->disp)!=offsets.end()) return {};
                        offsets[move->id]=move->disp;
                    }
                    // A store of a pushed register inside the local
                    // allocation can be a real use, not another save.
                    if (allocated && !move->vector() && (all&move->bit()) && !(slots&move->bit())) continue;
                    if (all&move->bit()) return {};
                    all|=move->bit();
                    slots|=move->bit();
                }
            }
        }
    }
    // The flags of SUB/ADD may be observable. In that case retain every
    // stack adjustment, including PUSH and POP, and remove only matched
    // slot transfers. Without any slots the original body already suffices.
    // A switch in a leaf can use nonvolatile registers without a call
    // area. Still require a matched LIFO restore on every dispatch edge
    // and forbid every other explicit or implicit access to the stack.
    const bool saved_leaf=!call && !allocated && all && !slots && !padding &&
                          !code.switches.empty() && !image.project && code.bound && !code.inferred && !code.windowed;
    // A push-only leaf and a SysV red-zone save can still prove a
    // named copy. In both cases keep the physical saves visible.
    if (sysv && slots && (call || allocated || padding || slots!=all)) return {};
    const bool only_copies=(keep_stack && !slots) || (!call && !allocated && !saved_leaf);
    if ((only_copies && !names) || (!all && !allocated && !padding)) return {};
    if (!sysv && slots && !checked_slots(image,code,all,call,offsets)) return {};
    // A fixed Win64 frame can contain both private data and XMM saves.
    // If an unknown callee could see those saves as stack arguments, keep
    // every vector transfer explicit while verifying the GPR frame.
    const bool fixed=!sysv && code.bound && !code.inferred && !code.windowed &&
                     !image.project && !(slots&~vectors);
    RecursiveFrame recursive;
    if (fixed && !slots && allocated) recursive=recursive_frame(image,code);
    unsigned vector_depth=0;
    bool keep_vectors=false;
    Callees checks{image,{}};
    const auto *abi=names ? &abi_at(image,code.ops.begin()->first) : nullptr;
    std::vector<Copy> copies;
    unsigned prefix=abi && !abi->gprs.empty() ? 24u : 0u,assigned=0,active=0;
    std::vector<U32> hidden;
    bool exited=false;
    const auto visit=[&](auto it,Frame &state,bool replay) {
        const auto &[ip,op]=*it;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const bool selector=(prefix || active) && code.intersects_dispatch(ip,std::uint64_t(ip)+ins.length);
        if (prefix && (op.incoming || selector || ins.meta.category==ZYDIS_CATEGORY_CALL ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)) prefix=0;
        // Keep a push-only leaf's restore sequence contiguous. A case
        // can start at its first POP. An external direct tail still
        // needs frame_tail below and remains a visible transfer.
        if (saved_leaf) {
            if (op.incoming && (state.closing || m==ZYDIS_MNEMONIC_PUSH)) return FrameStep::Reject;
            if (state.closing && m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_RET &&
                !(m==ZYDIS_MNEMONIC_JMP && op.direct && !op.destination)) return FrameStep::Reject;
        }
        if (m==ZYDIS_MNEMONIC_RET) {
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                ins.operand_count_visible || !state.restored()) return FrameStep::Reject;
            exited=true;
            return FrameStep::Exit;
        }
        if (op.no_return) {
            // A versioned ELF import at the exact end of the function
            // can terminate one path without an epilogue. Keep the call
            // visible, with the usual ABI checks. Exclude local helpers.
            if (!sysv || !image.is_elf() || image.project || !code.bound || code.inferred || code.windowed ||
                std::uint64_t(ip)+ins.length!=*code.bound || m!=ZYDIS_MNEMONIC_CALL ||
                ins.operand_count_visible!=1 || state.padding ||
                (op.direct ? import_thunk_name(image,*op.direct) : import_target(image,ip,ins,op.ops[0])).empty())
                return FrameStep::Reject;
        }
        if (terminal_instruction(ins,image.pe.subsystem) ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return FrameStep::Reject;
        bool hide=true;
        if (m==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (state.closing || state.allocation || state.count>=state.saves.size() || (state.active&mask(reg)))
                return FrameStep::Reject;
            if (reg==ZYDIS_REGISTER_RAX) {
                state.allocation=8;
                state.padding=true;
            } else {
                state.saves[state.count++]=reg;
                state.active|=mask(reg);
            }
        } else if (m==ZYDIS_MNEMONIC_POP) {
            const auto reg=saved_register(op);
            if (state.allocation || !state.count || state.saves[state.count-1]!=reg) return FrameStep::Reject;
            state.saves[--state.count]=ZYDIS_REGISTER_NONE;
            state.active&=~mask(reg);
            state.closing=true;
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
            if (state.closing || state.allocation) return FrameStep::Reject;
            state.allocation=n;
        } else if (const auto add=adjust(op,ZYDIS_MNEMONIC_ADD)) {
            if (state.allocation!=add || (state.active&vectors)) return FrameStep::Reject;
            state.allocation=0;
            state.padding=false;
            state.closing=true;
        } else if (const auto move=slots ? slot_move(op,sysv) : std::nullopt; move && (move->bit()&slots)) {
            const unsigned depth=move->vector() ? 0 : state.depth();
            if (move->disp!=offsets[move->id]+depth || move->load!=bool(state.active&move->bit())) return FrameStep::Reject;
            if (fixed && move->vector()) {
                const auto here=state.depth();
                if (!state.allocation || (vector_depth && here!=vector_depth)) return FrameStep::Reject;
                vector_depth=here;
            }
            if (move->load) {
                state.active&=~move->bit();
                state.closing=true;
            } else {
                if (state.closing) return FrameStep::Reject;
                state.active|=move->bit();
            }
        } else {
            hide=false;
            if ((slots&vectors) && (m==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(m) ||
                ins.meta.category==ZYDIS_CATEGORY_XSAVE || ins.meta.category==ZYDIS_CATEGORY_XSAVEOPT ||
                m==ZYDIS_MNEMONIC_FXSAVE || m==ZYDIS_MNEMONIC_FXSAVE64)) return FrameStep::Reject;
            const FrameAccess access(op);
            bool data=!fixed && (slots || active) && separate_data(op,access,state,slots,sysv ? sysv64_abi : win64_abi);
            keep_stack|=data;
            if (fixed && state.allocation && (access.visible&sp)) {
                data=fixed_access(op,access,state,depth,slots,offsets,recursive);
                keep_vectors|=data && slots;
            }
            const auto forbidden=(data ? 0 : sp)|(all&~state.active);
            const auto implicit=forbidden|(fixed ? sp : 0u);
            if ((access.visible&forbidden) || implicit_touches(image,code,ip,op,implicit,&active)) return FrameStep::Reject;
            // A named source can replace the physical copy only inside
            // a proven save lifetime and at the exact width of every use.
            if (access.visible&active) for (unsigned j=0;j<ins.operand_count_visible;++j) {
                const auto used=active&operands(op.ops[j]);
                for (const auto &copy:copies) if ((used&copy.bit) && (selector || !named_read(op,j,copy)))
                    active&=~copy.bit;
            }
            if (prefix && m==ZYDIS_MNEMONIC_MOV && op.names && !op.names->inputs[1].empty() &&
                op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                op.ops[0].size>=32 && op.ops[0].size==op.ops[1].size && !op.folded && !marked(image,ip) &&
                abi->ordinal(gpr_number(op.ops[1].reg.value))>=0) {
                const auto bit=mask(op.ops[0].reg.value);
                if (bit&state.active&abi->preserved_gpr()&~assigned) {
                    assigned|=bit;
                    active|=bit;
                    copies.push_back({ip,bit,op.ops[0].size,op.names->inputs[1]});
                }
            }
            if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                if (!state.call(op,sysv,bool(recursive))) return FrameStep::Reject;
                if (active && (op.no_return || !op.direct || op.destination || !checks.ordinary(*op.direct))) active=0;
                if (recursive.plain && op.destination)
                    recursive.available=std::min(recursive.available,state.allocation);
                // Even beyond the shadow area a private slot might
                // overlap a fifth or later argument to an unknown call.
                if ((state.padding || (slots&vectors)) && (!op.direct || !checks.ordinary(*op.direct))) {
                    if (!fixed || state.padding) return FrameStep::Reject;
                    keep_vectors=true;
                }
                if (op.no_return) return FrameStep::Exit;
            }
            if (op.exit_import) {
                // An external throw arm has no normal successor. Only
                // fall through with a complete Win64 call frame. Never
                // hide stack state passed to the exit as an argument.
                if (!fixed || slots || code.separate_cleanup || state.closing || state.padding || op.exit_stack ||
                    state.active!=all || state.allocation<32 || state.depth()%16!=8)
                    return FrameStep::Reject;
                active=0;
                detached=true;
            } else if (m==ZYDIS_MNEMONIC_JMP && !op.destination && state.restored() &&
                       !code.switches.contains(ip) && frame_tail(image,code,ip,op)) {
                active=0;
                exited=true;
                return FrameStep::Exit;
            }
        }
        if (prefix) --prefix;
        if (hide) {
            // A function signature names the entry even when its
            // first instruction is a save. Keep instruction comments,
            // stand-alone labels and all secondary entries anchored.
            const bool signature=it==code.ops.begin() && !op.incoming && image.project &&
                image.project->return_width(ip) && (!image.legacy_text || image.project->comment(ip).empty());
            if (op.folded || op.loop_head || op.loop_latch ||
                (op.non_branch_entry && !(recursive && it==code.ops.begin())) || code.transfers.contains(ip) ||
                (!signature && marked(image,ip)) ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND))) return FrameStep::Reject;
            if (!replay) hidden.push_back(ip);
        }
        return FrameStep::Next;
    };
    if (!frame_paths(image,code,recursive.pointer,visit) || !exited) return {};
    if (recursive.plain && (recursive.available==UINT32_MAX || recursive.needed>recursive.available)) return {};
    if ((depth || recursive.plain || detached) && !slots && !checked_slots(image,code,all,call,offsets,SlotUse::Pushes,bool(recursive))) return {};
    if (keep_vectors) {
        if (keep_stack || !vector_depth || (depth && depth!=vector_depth)) return {};
        depth=vector_depth;
        std::erase_if(hidden,[&](U32 ip){return bool(slot_move(code.ops.find(ip)->second));});
    }
    if (keep_stack) std::erase_if(hidden,[&](U32 ip){ return !slot_move(code.ops.find(ip)->second); });
    if (only_copies) hidden.clear();
    frame=!hidden.empty();
    if (!active) return hidden;
    // Raw assembly and register min/max can print physical operands
    // even when a name is available on the instruction.
    unsigned single=0;
    for (const auto &row:body.rows) {
        if (row.kind==BodyRowKind::Statement && row.compact_count==1 && !row.indented &&
            row.region==RegionForm::None)
            for (const auto &copy:copies) if (copy.ip==row.rva) single|=copy.bit;
        if (row.kind==BodyRowKind::Assembly || row.kind==BodyRowKind::Select) {
            auto it=std::next(code.ops.find(row.rva),row.kind==BodyRowKind::Select ? row.count-1 : 0);
            if (row.kind==BodyRowKind::Select && row.op->compare_back) std::advance(it,-int(row.op->compare_back));
            active&=~FrameAccess(it->second).visible;
        }
    }
    for (const auto &copy:copies) if (active&single&copy.bit) hidden.push_back(copy.ip);
    return hidden;
}

enum class NameUse { Input, Copy, Local };
bool local_operation(ZydisMnemonic m,NameUse use=NameUse::Local) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST: return true;
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: return use!=NameUse::Input;
    case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC: return use==NameUse::Local;
    default: return false;
    }
}

bool named_read(const FunctionOp &op,unsigned i,const Copy &copy) {
    if (!op.names || i>=op.names->inputs.size() || !local_operation(op.ins.mnemonic,NameUse::Copy)) return false;
    const auto &v=op.ops[i];
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER)
        return v.actions==ZYDIS_OPERAND_ACTION_READ && v.size==copy.bits && op.names->inputs[i]==copy.name;
    const std::string_view field=op.names->field;
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && copy.bits==64 && mask(v.mem.base)==copy.bit &&
           v.mem.index==ZYDIS_REGISTER_NONE && field.starts_with(copy.name) &&
           field.substr(copy.name.size()).starts_with("->");
}

// Without a proved frame, rewrite a shared RET only in a plain leaf.
// A jump into a partly restored frame is not an ordinary early return.
bool plain_leaf(const Image &image,const FunctionCode &code,const FunctionBody &body) {
    if (!code.has_targets) return false;
    bool target=false;
    for (std::size_t i=0;i<body.rows.size();++i) {
        const auto &row=body.rows[i];
        if (!row.op || !row.op->incoming) continue;
        const auto m=row.op->ins.mnemonic;
        if (row.kind==BodyRowKind::ReturnValue) target=true;
        else if (row.kind==BodyRowKind::Statement) {
            // A targeted write can set EAX directly or pass a literal
            // through a private MOV. compact_results checks both operands.
            target=m==ZYDIS_MNEMONIC_RET || ((m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_XOR ||
                   m==ZYDIS_MNEMONIC_SUB) && row.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   (full(row.op->ops[0].reg.value)==ZYDIS_REGISTER_RAX ||
                    (i+1<body.rows.size() && body.rows[i+1].result_bits>=32)));
        }
        if (target) break;
    }
    if (!target) return false;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET && op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR &&
            op.ins.operand_width==64 && !op.ins.operand_count_visible) continue;
        if (op.ins.meta.category==ZYDIS_CATEGORY_CALL) return false;
        // A Win64 leaf may fetch an extra argument beyond the home area.
        // The load stays visible, at the original stack depth.
        const FrameAccess access(op);
        if (implicit_touches(image,code,ip,op,sp) || ((access.visible&sp) &&
            (code.switches.empty() || image.sysv_abi() || !separate_data(op,access,Frame{},0,win64_abi)))) return false;
    }
    return true;
}

// A scalar occupies one complete slot. Nested members and fixed arrays
// use offsets within that same slot, never a guessed enclosing type.
using Locals=DebugTypes::Locals;
std::string local_access(const std::string &base,const std::vector<Locals::Field> &fields,
                         U32 within,U32 bytes,bool indirect) {
    if (register_name(base)) return {};
    if (!bytes) return within ? std::string{} : "&"+base;
    for (const auto &field:fields) {
        if (within<field.offset || within>=field.offset+field.bytes) continue;
        const auto delta=within-field.offset;
        if (field.count) {
            if (bytes!=field.bytes/field.count || delta%bytes) return {};
        } else if (delta || bytes!=field.bytes) return {};
        auto name=base;
        if (!field.name.empty()) name+=(indirect ? "->" : ".")+field.name;
        if (field.count) name+="["+std::to_string(delta/bytes)+"]";
        return name;
    }
    return {};
}

// The debugger location is evidence for this instruction only. Do not
// propagate it to copies, guess the contents of a gap, or rename a
// register itself. An existing argument or project field takes priority.
void bind_local_registers(const Locals &locals,FunctionCode &code) {
    for (const auto &v:locals.registers) {
        if (v.name.empty()) continue;
        const auto fields=locals.pointees.find(v.type);
        if (fields==locals.pointees.end() || fields->second.empty()) continue;
        if (std::any_of(locals.registers.begin(),locals.registers.end(),[&](const auto &other) {
            return &v!=&other && v.reg==other.reg && v.begin<other.end && other.begin<v.end;
        })) continue;
        for (auto it=code.ops.lower_bound(v.begin);it!=code.ops.end() && it->first<v.end;++it) {
            auto &[ip,op]=*it;
            if (ip+op.ins.length>v.end || op.ins.address_width!=64 || !local_operation(op.ins.mnemonic) ||
                (op.names && !op.names->field.empty())) continue;
            for (unsigned i=0;i<op.ins.operand_count_visible && i<2;++i) {
                const auto &cell=op.ops[i];
                if (cell.type!=ZYDIS_OPERAND_TYPE_MEMORY || cell.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    (cell.mem.segment!=ZYDIS_REGISTER_DS && cell.mem.segment!=ZYDIS_REGISTER_SS) ||
                    cell.mem.index!=ZYDIS_REGISTER_NONE || cell.mem.base<ZYDIS_REGISTER_RAX ||
                    cell.mem.base>ZYDIS_REGISTER_R15 || v.reg!=ZydisRegisterGetString(cell.mem.base) ||
                    cell.mem.disp.value<0 || cell.mem.disp.value>INT32_MAX || !cell.size || cell.size%8) continue;
                auto name=local_access(v.name,fields->second,static_cast<U32>(cell.mem.disp.value),cell.size/8,true);
                if (name.empty()) continue;
                auto &names=code.operand_names[ip];
                names.address_base=false;
                names.inputs[i]=std::move(name);
                op.names=&names;
            }
        }
    }
}

// The same physical frame check can guard local operand names and
// caller-side evidence before an indirect jump. An unknown target
// cannot establish a layout. For an isolated physical write we also
// accept non-indexed memory exits after an unwind-checked teardown.
struct FixedFrame {
    U32 body;
    unsigned saved,allocation;
    bool calls;
    FrameInputs inputs=FrameInputs::Escaped;
};
enum class FramePurpose { Locals, Inputs, RegisterExits, CallWrites, CleanupWrites };
std::optional<FixedFrame> checked_frame(const Image &image,const FunctionCode &code,
                                        const Locals &locals,bool pdb,FramePurpose purpose) {
    const bool register_exits=purpose!=FramePurpose::Locals && purpose!=FramePurpose::Inputs;
    const bool local_writes=purpose==FramePurpose::CallWrites || purpose==FramePurpose::CleanupWrites;
    if (code.ops.empty()) return {};
    FixedFrame result{};
    bool returned=false,indirect=false;
    // A MinGW frame must also agree with the indexed PE unwind table,
    // instruction by instruction. Reject other saves and dynamic frames.
    // Existing local declarations keep their original frame contract.
    // A joined stack input also needs independent Win64 unwind evidence.
    const bool pe=register_exits || (!image.symbols && !locals.cfa.empty()) ||
                  (purpose==FramePurpose::Inputs && !image.sysv_abi());
    auto inputs=!register_exits && (pe || image.sysv_abi()) ? FrameInputs::Intact : FrameInputs::Escaped;
    const auto &abi=image.sysv_abi() ? sysv64_abi : win64_abi;
    const auto entry=code.ops.begin()->first;
    Win64Prologue proof;
    unsigned restore_xmm=0;
    Offsets spills{};
    const auto visit=[&](auto it,Frame &state,bool) {
        const auto &[ip,op]=*it;
        if (register_exits && (op.remote_label || op.non_branch_entry)) return FrameStep::Reject;
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (!locals.cfa.empty()) {
            const auto &cfa=locals.cfa;
            const auto after=std::ranges::upper_bound(cfa,ip,{},&Locals::Cfa::ip);
            if (after==cfa.begin() || after==cfa.end() || std::prev(after)->bytes!=8+state.depth() ||
                after->ip<ip+ins.length) return FrameStep::Reject;
        }
        const auto next=ip+ins.length;
        if (state.closing) {
            if (op.incoming) return FrameStep::Reject;
            if (state.count) {
                const auto reg=saved_register(op);
                if (m!=ZYDIS_MNEMONIC_POP || reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) return FrameStep::Reject;
                --state.count;
                if (pe && proof.frame.saved[state.count]!=reg) return FrameStep::Reject;
                return FrameStep::Next;
            }
            if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return FrameStep::Reject;
            if (local_writes && m==ZYDIS_MNEMONIC_JMP && op.direct && !op.linked()) {
                // Another epilogue may transfer directly to a
                // separate routine. A local target is never an exit.
                const auto dest=image.runtime_piece(*op.direct);
                if (!dest || dest->entry!=*op.direct || dest->begin!=*op.direct ||
                    (*op.direct>=entry && *op.direct<*code.bound)) return FrameStep::Reject;
            } else if (register_exits && m==ZYDIS_MNEMONIC_JMP) {
                const auto &target=op.ops[0];
                if (op.direct || op.linked() || ins.operand_count_visible!=1 || target.size!=64 ||
                    (ins.attributes&ZYDIS_ATTRIB_HAS_BND)) return FrameStep::Reject;
                if (target.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                    if (gpr_number(target.reg.value)<0 || target.reg.value==ZYDIS_REGISTER_RSP) return FrameStep::Reject;
                } else if (!local_writes || target.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                           target.mem.type!=ZYDIS_MEMOP_TYPE_MEM || ins.address_width!=64 ||
                           target.mem.index!=ZYDIS_REGISTER_NONE || target.mem.base==ZYDIS_REGISTER_RSP ||
                           target.mem.base==ZYDIS_REGISTER_NONE || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return FrameStep::Reject;
                indirect=true;
            } else if (m!=ZYDIS_MNEMONIC_RET || ins.operand_width!=64 || ins.operand_count_visible) return FrameStep::Reject;
            returned=true;
            return FrameStep::Exit;
        }
        const bool branch=ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR;
        if (branch && op.exit_import) return FrameStep::Reject;
        if (!state.allocation) {
            if (op.incoming || branch || ins.meta.category==ZYDIS_CATEGORY_CALL) return FrameStep::Reject;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                const auto reg=saved_register(op);
                if (reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) return FrameStep::Reject;
                if (pe && !proof.push(next-entry,reg)) return FrameStep::Reject;
                ++state.count;
                return FrameStep::Next;
            }
            if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
                const auto saved=state.depth();
                if (pdb && (n!=locals.frame || saved!=locals.saved)) return FrameStep::Reject;
                if (!locals.cfa.empty() && saved<locals.saved) return FrameStep::Reject;
                if (pe) {
                    if (!proof.allocate(next-entry,n) || !proof.aligned()) return FrameStep::Reject;
                    const auto end=register_exits || locals.cfa.empty() ? *code.bound : locals.cfa.back().ip;
                    // An RBP-relative frame must have the exact bias in
                    // the unwind code. The actual teardown still uses RSP.
                    const auto after=std::next(it);
                    if (local_writes && after!=code.ops.end() && after->first==next) {
                        const auto &lea=after->second;
                        if (const auto bias=proof.bias(lea); bias && !proof.anchor(next+lea.ins.length-entry,*bias))
                            return FrameStep::Reject;
                    }
                    const auto ops=proof.proof();
                    if (purpose==FramePurpose::CleanupWrites) {
                        if (!image.matches_cleanup_frame(entry,end,ops)) return FrameStep::Reject;
                    } else if (!image.matches_frame(entry,end,ops)) {
                        if (!local_writes) return FrameStep::Reject;
                        // Reuse the full prologue check for vector spills.
                        // It checks the last decoded op against the extent.
                        const auto &[last,tail]=*code.ops.rbegin();
                        if (std::uint64_t(last)+tail.ins.length!=end) return FrameStep::Reject;
                        const auto slots=checked_slots(image,code,{},true,spills,SlotUse::VectorPrefix);
                        if (!slots || !slots->xmm) return FrameStep::Reject;
                        restore_xmm=slots->xmm;
                    }
                }
                state.allocation=n;
                result={next,saved,n,false};
                return FrameStep::Next;
            }
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_ADD)) {
            if (n!=state.allocation) return FrameStep::Reject;
            auto before=it;
            for (auto pending=restore_xmm;pending;) {
                if (before==code.ops.begin() || before->second.incoming) return FrameStep::Reject;
                const auto next_ip=before->first;
                const auto &prior=*--before;
                const auto move=slot_move(prior.second);
                if (prior.first+prior.second.ins.length!=next_ip || !move || !move->load ||
                    !(pending&move->bit()) || spills[move->id]!=move->disp) return FrameStep::Reject;
                pending&=~move->bit();
            }
            state.allocation=0;
            state.closing=true;
            return FrameStep::Next;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!state.call(op,image.sysv_abi(),false)) return FrameStep::Reject;
            result.calls=true;
            if (op.no_return) return FrameStep::Exit;
        }
        if (terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
            ins.meta.category==ZYDIS_CATEGORY_SYSCALL || implicit_touches(image,code,ip,op,sp)) return FrameStep::Reject;
        if (inputs!=FrameInputs::Escaped)
            inputs=std::max(inputs,FrameAccess(op).inputs(image,code,ip,op,state.depth()+abi.entry_stack()));
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                full(v.reg.value)==ZYDIS_REGISTER_RSP) return FrameStep::Reject;
        }
        return FrameStep::Next;
    };
    if (!frame_paths(image,code,0,visit) || !returned || (register_exits && !indirect)) return {};
    result.inputs=inputs;
    return result;
}

// Distances from the CFA use the caller's stack pointer before CALL.
std::int64_t local_base(const Locals &locals,const Locals::Slot &slot,std::int64_t stack) {
    return locals.cfa.empty() ? stack+slot.offset : std::int64_t{8}-slot.offset;
}

// Display can omit an uncertain operand. Scalar replacement needs every
// overlapping access to denote the same complete, nonescaping object.
template<class Code,class Emit>
bool visit_fixed_locals(const Image &image,const Locals &locals,Code &code,const FixedFrame &frame,Emit emit,
                        const ScalarFrame *scalar=nullptr) {
    const auto &[first,saved,allocation,calls,inputs]=frame;
    const auto stack=-std::int64_t(saved)-allocation;
    if (scalar && (calls || stack!=scalar->sp || first!=scalar->body->first)) return false;
    const auto lower=stack+(calls && !image.sysv_abi() ? win64_abi.shadow : 0);
    for (auto it=code.ops.lower_bound(first);it!=code.ops.end() && (!scalar || it!=scalar->restore);++it) {
        auto &[ip,op]=*it;
        const bool address=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
        const bool eligible=(!op.names || op.names->field.empty()) && (address || local_operation(op.ins.mnemonic));
        if (!eligible && !scalar) continue;
        for (unsigned i=0;i<op.ins.operand_count_visible && (i<2 || scalar);++i) {
            const auto &v=op.ops[i];
            if (scalar && (operands(v)&sp) && !scalar->offset(v)) return false;
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.base!=ZYDIS_REGISTER_RSP ||
                v.mem.disp.value>=allocation || (!scalar && v.mem.disp.value<0)) continue;
            if (address) {
                if (i!=1 || op.ops[0].size!=64 || op.ins.address_width!=64 ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN || v.mem.index!=ZYDIS_REGISTER_NONE) continue;
            } else if (!frame_slot(v,op.ins.address_width) || !v.size || v.size%8) continue;
            const auto offset=stack+v.mem.disp.value;
            const auto bytes=address ? 0u : v.size/8u;
            const auto end=offset+(address ? 1 : bytes);
            const Locals::Slot *match=nullptr;
            U32 within=0;
            for (const auto &slot:locals.slots) {
                const auto base=local_base(locals,slot,stack);
                if (end<=base || offset>=base+slot.bytes) continue;
                if (scalar) {
                    if (slot.name.empty()) continue;
                    if (!eligible || i>=2 || offset!=base || bytes!=slot.bytes) return false;
                } else if (ip+op.ins.length<=slot.begin || ip>=slot.end) continue;
                if (match || ip<slot.begin || ip+op.ins.length>slot.end ||
                    base<lower || base+slot.bytes>stack+allocation || offset<base || end>base+slot.bytes) {
                    if (scalar) return false;
                    match=nullptr;
                    break;
                }
                match=&slot;
                within=static_cast<U32>(offset-base);
            }
            if (match && !match->name.empty() && !emit(ip,op,i,*match,within,bytes)) return false;
        }
    }
    return true;
}

std::optional<FixedFrame> bind_fixed_locals(const Image &image,const Locals &locals,FunctionCode &code,
                                            bool pdb) {
    if (locals.slots.empty()) return {};
    const auto frame=checked_frame(image,code,locals,pdb,FramePurpose::Locals);
    if (!frame) return {};
    visit_fixed_locals(image,locals,code,*frame,
        [&](U32 ip,FunctionOp &op,unsigned i,const Locals::Slot &slot,U32 within,U32 bytes) {
            auto name=local_access(slot.name,slot.fields,within,bytes,false);
            if (name.empty()) return true;
            auto &names=code.operand_names[ip];
            names.address_base=false;
            names.inputs[i]=std::move(name);
            op.names=&names;
            return true;
        });
    return frame;
}

} // namespace

unsigned immediate_frame_bytes(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    const auto n=frame_change(ins,v);
    return n>0 && n<=INT32_MAX ? static_cast<unsigned>(n) : 0;
}

bool copy_stack_base(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *v) {
    return ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
           v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP &&
           v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RSP;
}

bool Win64Prologue::push(unsigned off,ZydisRegister reg) {
    if (off>255 || frame.bytes || frame.count>=frame.saved.size() || !win64_nonvolatile_gpr(reg)) return false;
    const unsigned id=gpr_number(reg);
    if ((pushed|homes)&(1u<<id)) return false;
    pushed|=1u<<id;
    frame.saved[frame.count++]=reg;
    steps[count++]={Op::Push,off,id,0};
    return true;
}

bool Win64Prologue::home(unsigned off,unsigned id,unsigned slot) {
    if (off>255 || frame.bytes || pushed || id>=16 || slot<8 || slot>32 || (slot&7) ||
        !win64_nonvolatile_gpr(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id)) ||
        (homes&(1u<<id))) return false;
    for (const auto &op:proof()) if (op.value==slot) return false;
    homes|=1u<<id;
    steps[count++]={Op::Save,off,id,slot};
    return true;
}

bool Win64Prologue::allocate(unsigned off,unsigned bytes) {
    if (off>255 || !bytes || bytes>UINT32_MAX-8*frame.saved.size() || frame.bytes) return false;
    // Incoming homes precede every PUSH. Their unwind displacements
    // are relative to the final RSP, including all pushed GPRs.
    if (homes) for (auto &op:std::span(steps).first(count)) if (op.kind==Op::Save) {
        if (op.value>UINT32_MAX-8*frame.count-bytes) return false;
        op.value+=8*frame.count+bytes;
    }
    frame.bytes=bytes;
    steps[count++]={Op::Allocate,off,0,bytes};
    // SET_FPREG reports the displacement at MOV, not after later
    // pushes and the allocation. Compute the final RSP bias separately.
    if (base) frame.bias=bytes+8*(frame.count-base);
    return true;
}

bool Win64Prologue::anchor(unsigned off,unsigned bias) {
    if (off>255 || base || !(pushed&(1u<<5)) || bias>240 || bias>frame.bytes || (bias&15)) return false;
    base=frame.count;
    frame.bias=bias;
    steps[count++]={Op::SetFrame,off,5,bias};
    return true;
}

std::optional<unsigned> Win64Prologue::bias(const FunctionOp &op) const {
    const auto &dst=op.ops[0],&src=op.ops[1];
    if (op.incoming || based() || !(pushed&(1u<<5)) ||
        op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA || op.ins.address_width!=64 ||
        dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || dst.reg.value!=ZYDIS_REGISTER_RBP ||
        src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.base!=ZYDIS_REGISTER_RSP ||
        src.mem.index!=ZYDIS_REGISTER_NONE || src.mem.disp.value<0 || src.mem.disp.value>frame.bytes) return {};
    return unsigned(src.mem.disp.value);
}

bool Win64Prologue::spill(unsigned off,unsigned reg,unsigned slot) {
    if (off>255 || reg<6 || reg>15 || (slot&15) || slot>=frame.bytes || frame.bytes-slot<16 ||
        (vectors&(1u<<reg))) return false;
    for (const auto &op:proof()) if (op.kind==Op::SaveXmm && op.value==slot) return false;
    vectors|=1u<<reg;
    frame.first_save=std::min(frame.first_save,slot);
    steps[count++]={Op::SaveXmm,off,reg,slot};
    return true;
}

static bool verified_exits(const Image &image,const FunctionCode &code,FramePurpose purpose) {
    if (image.sysv_abi() || !code.bound || code.inferred || code.fragment || code.windowed ||
        code.overlap || code.resume_rva || code.switch_limited || code.ops.size()>1024 ||
        code.partial!="unresolved indirect jump") return false;
    return checked_frame(image,code,{},false,purpose).has_value();
}

bool restored_register_exits(const Image &image,const FunctionCode &code) {
    return verified_exits(image,code,FramePurpose::RegisterExits);
}

bool restored_cleanup_writes(const Image &image,const FunctionCode &code) {
    return verified_exits(image,code,FramePurpose::CleanupWrites);
}

bool restored_caller_writes(const Image &image,const FunctionCode &code) {
    return verified_exits(image,code,FramePurpose::CallWrites);
}

bool ScalarFrame::named_definitions(const Image &image,const FunctionCode &code,const Project &types,Definitions &out) const {
    if (bp || sp>=0 || code.has_targets || !code.jumps.empty()) return false;
    const auto &locals=types.local_variables();
    const auto &[ret,tail]=*code.ops.rbegin();
    unsigned names=0;
    for (const auto &s:locals.slots) {
        if (s.name.empty()) continue;
        const auto at=local_base(locals,s,sp);
        if (s.fields.size()!=1 || !s.fields[0].name.empty() || s.fields[0].count ||
            s.fields[0].offset || s.fields[0].bytes!=s.bytes || at<bottom || at+s.bytes>top || register_name(s.name) ||
            s.name.starts_with("arg") || s.name.starts_with("local") ||
            s.name.starts_with("mem") || s.name=="v0" || s.name=="return" ||
            s.end<std::uint64_t(ret)+tail.ins.length) return false;
        // Named and anonymous blockers forbid reuse even in disjoint scopes.
        for (const auto &p:locals.slots) if (&p!=&s) {
            const auto b=local_base(locals,p,sp);
            if (p.name==s.name || (b<at+s.bytes && at<b+p.bytes)) return false;
        }
        ++names;
    }
    if (!names) return false;
    Definitions definitions;
    std::vector<bool> defined(locals.slots.size());
    const auto observe=[&](U32 ip,const FunctionOp &op,unsigned i,const Locals::Slot &slot,U32,U32) {
        const auto index=&slot-locals.slots.data();
        const auto action=op.ops[i].actions;
        if (defined[index]) return action==ZYDIS_OPERAND_ACTION_READ;
        if (i || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || action!=ZYDIS_OPERAND_ACTION_WRITE) return false;
        defined[index]=true;
        return definitions.emplace(ip,slot.name).second;
    };
    const auto frame=checked_frame(image,code,locals,types.from_pdb(),FramePurpose::Locals);
    if (!frame || !visit_fixed_locals(image,locals,code,*frame,observe,this) || definitions.size()!=names) return false;
    out=std::move(definitions);
    return true;
}

// Only integer and pointer declarations have a complete sequence of
// eight-byte argument slots in both supported ABIs. Name intact reads
// while the entry RSP is known, before grouping any copies or conditions.
void bind_stack_inputs(const Image &image,const Project &types,FunctionCode &code) {
    const auto &locals=types.local_variables();
    bind_local_registers(locals,code);
    const auto start=code.ops.begin()->first;
    const auto &abi=abi_at(image,start);
    const unsigned regs=static_cast<unsigned>(abi.gprs.size());
    const bool declared=regs && types.parameter(start,regs).bits;
    auto frame=bind_fixed_locals(image,locals,code,types.from_pdb());
    if (!declared) return;
    auto next=start;
    std::int64_t first=abi.entry_stack();
    OriginCache cache;
    const FunctionCFG *proof=nullptr;
    unsigned remaining=0;
    bool fixed=false;
    for (auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto cat=ins.meta.category;
        const FrameAccess access(op);
        bool need_frame=!fixed;
        if (need_frame && ip==next && !op.incoming && cat!=ZYDIS_CATEGORY_CALL &&
            cat!=ZYDIS_CATEGORY_COND_BR && cat!=ZYDIS_CATEGORY_UNCOND_BR) {
            if (op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
                cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSCALL) break;
            next=ip+ins.length;
            if (ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
                const auto reg=saved_register(op);
                if (reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) break;
                first+=8;
                continue;
            }
            if (const auto n=frame_change(ins,op.ops); n>0 && !(n%8)) {
                first+=n;
                continue;
            }
            if (implicit_touches(image,code,ip,op,sp)) break;
            const auto effect=access.inputs(image,code,ip,op,first);
            if (effect==FrameInputs::Escaped) break;
            need_frame=effect==FrameInputs::Stores;
        }
        // A real join or a possible write requires the complete frame.
        // Keep the cheap straight-line prefix even without unwind info.
        if (need_frame) {
            if (!code.bound || code.inferred || code.windowed || code.resume_rva || code.switch_limited) break;
            if (locals.slots.empty()) frame=checked_frame(image,code,locals,types.from_pdb(),FramePurpose::Inputs);
            if (!frame || frame->inputs==FrameInputs::Escaped || ip<frame->body) break;
            fixed=true;
            first=abi.entry_stack()+frame->allocation+frame->saved;
            if (frame->inputs==FrameInputs::Stores) {
                proof=&function_cfg(image,code);
                remaining=origin_join_work(*proof);
            }
        }
        const auto *cell=access.slot;
        if (!cell || cell->actions!=ZYDIS_OPERAND_ACTION_READ ||
            !local_operation(ins.mnemonic,NameUse::Input) || (op.names && !op.names->field.empty())) continue;
        const auto delta=cell->mem.disp.value-first;
        if (delta<0 || delta%8 || delta>=64*8) continue;
        const auto arg=types.parameter(start,regs+static_cast<unsigned>(delta/8));
        if (arg.bits!=cell->size) continue;
        if (proof) {
            // Even with a fixed coordinate, every reaching edge must
            // retain the original bytes without a call-frame assumption.
            if (!remaining) break;
            const auto source=stack_origin(image,*proof,start,ip,{0,cell->size,0},remaining,cache);
            if (!source || source->assumes_call_frame || source->incoming.empty() ||
                source->incoming_address!=abi.entry_stack()+delta) continue;
        }
        auto &names=code.operand_names[ip];
        names.field=arg.reference ? "(&"+std::string(arg.name)+")" : std::string(arg.name);
        op.names=&names;
    }
}

// The ordinary frame pass may have to show a stack address or a live
// spill. A single, shared epilogue can still be written once as a rule
// for normal returns. Every operation remains visible, in machine order.
std::optional<U32> shared_epilogue(const Image &image,const FunctionCode &code,std::span<const RestoreRange> restores) {
    if (restores.empty() || image.sysv_abi() || image.project || !code.bound || code.inferred || code.windowed ||
        !code.local_dispatch_closed() || !code.jumps.empty() || !code.transfers.empty()) return {};
    Offsets offsets{};
    const auto saves=checked_slots(image,code,{},true,offsets,SlotUse::Epilogue);
    if (!saves || saves->frame.body>restores.front().first) return {};
    // No plain return can bypass the common actions. An independent
    // entry or an unrepresented RET keeps all restores at their sites.
    std::size_t found=0;
    for (const auto &[ip,op]:code.ops) {
        if (op.non_branch_entry) return {};
        if (op.ins.meta.category==ZYDIS_CATEGORY_RET &&
            (found==restores.size() || restores[found++].last!=ip)) return {};
    }
    if (found!=restores.size()) return {};

    auto check=[&](U32 first,U32 last) {
        unsigned count=saves->frame.count,allocation=saves->frame.bytes,spills=saves->xmm;
        auto it=code.ops.find(first);
        bool result=false;
        for (auto ip=first;;) {
            if (it==code.ops.end() || it->first!=ip) return false;
            const auto &op=it->second;
            const auto &ins=op.ins;
            if ((ip!=first && op.incoming) || op.folded || op.loop_head || op.loop_latch || op.names ||
                (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND))) return false;
            if (ip==last) {
                if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_width!=64 ||
                    ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible ||
                    ins.raw.prefix_count || count || allocation || spills) return false;
                return true;
            }
            if (ins.mnemonic==ZYDIS_MNEMONIC_POP) {
                if (allocation || !count || saved_register(op)!=saves->frame.saved[--count]) return false;
            } else if (const auto add=adjust(op,ZYDIS_MNEMONIC_ADD)) {
                if (add!=allocation || spills) return false;
                allocation=0;
            } else if (const auto move=slot_move(op); move && move->vector() && move->load) {
                if (!(spills&move->bit()) || offsets[move->id]!=move->disp) return false;
                spills^=move->bit();
            } else if (!result && ins.mnemonic==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 &&
                       op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                       (op.ops[0].reg.value==ZYDIS_REGISTER_EAX || op.ops[0].reg.value==ZYDIS_REGISTER_RAX) &&
                       op.ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER) {
                result=true;
            } else return false;
            ip+=ins.length;
            ++it;
        }
    };
    // Equal byte sequences are also checked at each location. The allowed
    // restores address only RSP slots and registers, never relative operands.
    const auto &base=restores.front();
    const auto length=base.last-base.first;
    const auto ref=image.at(base.first,true);
    if (length>ref.size()) return {};
    for (const auto &[first,last]:restores) {
        if (last-first!=length || code.intersects_dispatch(first,std::uint64_t(last)+1) ||
            !check(first,last)) return {};
        if (first==base.first) continue;
        const auto bytes=image.at(first,true);
        if (bytes.size()<length || !std::equal(ref.begin(),ref.begin()+length,bytes.begin())) return {};
    }
    return saves->frame.body;
}

// Recognize individual prologue stores even if the rest of the body
// is unsuitable for hiding the frame. The instruction and unwind
// record must agree on the register, displacement and instruction end.
std::vector<const FunctionOp *> prologue_vector_saves(const Image &image,const FunctionCode &code) {
    std::vector<const FunctionOp *> saves;
    Offsets offsets{};
    if (!code.ops.empty() && code.bound && !code.inferred && !code.overlap && !code.fragment &&
        !code.windowed && code.partial.empty() && !code.resume_rva && !image.sysv_abi() &&
        checked_slots(image,code,{},true,offsets,SlotUse::VectorPrefix,false,&saves)) return saves;
    return {};
}

// Keep the original body, assembly addresses and labels intact. Only
// the index used to paginate the compact explanation changes.
void compact_frame(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.ops.size()<4 || !code.jumps.empty()) return;
    unsigned depth=0;
    bool frame=false;
    auto hidden=frame_rows(image,code,body,depth,frame);
    if (hidden.empty()) {
        if (plain_leaf(image,code,body)) compact_results(image,code,body,{});
        return;
    }
    std::sort(hidden.begin(),hidden.end());
    std::vector<std::size_t> visible;
    auto keep=[&](std::size_t i) {
        const auto &row=body.rows[i];
        if (row.kind==BodyRowKind::Text || !std::binary_search(hidden.begin(),hidden.end(),row.rva))
            visible.push_back(i);
    };
    if (body.compact_rows.empty()) {
        for (std::size_t i=0;i<body.rows.size();++i) keep(i);
    } else for (auto i:body.compact_rows) keep(i);
    if (visible.size()<2) return;
    body.compact_rows=std::move(visible);
    if (frame) {
        body.stack_depth=static_cast<std::uint16_t>(depth);
        compact_results(image,code,body,hidden);
    }
}
} // namespace dfa::native
