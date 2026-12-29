#include "native_function.hpp"
#include "native_decode.hpp"
#include "native_leaf_slots.hpp"
#include "native_xmm.hpp"
#include <algorithm>
#include <array>
#include <set>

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
bool implicit_touches(const Image &image,U32 ip,const FunctionOp &op,unsigned forbidden) {
    const auto &ins=op.ins;
    if (ins.mnemonic==ZYDIS_MNEMONIC_CALL) return false;
    ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
    const auto values=data_operands(image,ip,op,args);
    if (!values.data()) return true;
    for (const auto &v:values.subspan(ins.operand_count_visible)) if (operands(v)&forbidden) return true;
    return false;
}
bool touches(const Image &image,U32 ip,const FunctionOp &op,unsigned forbidden) {
    const auto &ins=op.ins;
    for (unsigned i=0;i<ins.operand_count_visible;++i) if (operands(op.ops[i])&forbidden) return true;
    return implicit_touches(image,ip,op,forbidden);
}
constexpr unsigned allocation_limit=4096;
unsigned adjust(const FunctionOp &op,ZydisMnemonic m) {
    if (op.ins.mnemonic!=m || op.ins.operand_count_visible!=2 ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].reg.value!=ZYDIS_REGISTER_RSP ||
        op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return 0;
    const auto n=op.ops[1].imm.value.u;
    return n<=allocation_limit && !(n%8) ? static_cast<unsigned>(n) : 0;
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
bool consistent_entry(const Image &image,U32 target,unsigned args) {
    auto bytes=image.at(target,true);
    if (auto range=image.function_range(target)) {
        if (range->first!=target || range->second<=target) return false;
        bytes=bytes.first(std::min<std::size_t>(bytes.size(),range->second-target));
    }
    const bool sysv=image.sysv_abi();
    unsigned defined=0,seen=0,saved=0;
    bool frame=false;
    for (int r=ZYDIS_REGISTER_RAX;r<=ZYDIS_REGISTER_R15;++r)
        if (nonvolatile_gpr(Reg(r),sysv)) saved|=mask(Reg(r));
    for (unsigned n=0;n<16 && !bytes.empty();++n) {
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand v[ZYDIS_MAX_OPERAND_COUNT];
        if (!ZYAN_SUCCESS(ZydisDecoderDecodeFull(&intel_decoder().decoder,bytes.data(),bytes.size(),&ins,v)))
            return false;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(ins,image.pe.subsystem)) break;
        bytes=bytes.subspan(ins.length);
        if (address_hint(ins)) continue;
        const auto m=ins.mnemonic;
        const bool clear=(m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR) && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                         v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==v[1].reg.value;
        unsigned writes=0;
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &x=v[i];
            if (x.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if ((x.actions&ZYDIS_OPERAND_ACTION_WRITE) && x.size>=32) writes|=operands(x);
                if (clear || !(x.actions&ZYDIS_OPERAND_ACTION_MASK_READ) || m==ZYDIS_MNEMONIC_PUSH ||
                    (m==ZYDIS_MNEMONIC_MOV && i==1 && home(v[0]))) continue;
            } else if (x.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (sysv && x.mem.disp.value>0 && (x.mem.base==ZYDIS_REGISTER_RSP ||
                    (frame && x.mem.base==ZYDIS_REGISTER_RBP)))
                    return false;
            } else continue;
            const auto live=operands(x)&~defined;
            if (live&saved) return false;
            seen|=live&args;
        }
        if (m==ZYDIS_MNEMONIC_MOV && v[0].type==ZYDIS_OPERAND_TYPE_REGISTER && v[0].reg.value==ZYDIS_REGISTER_RBP &&
            v[1].type==ZYDIS_OPERAND_TYPE_REGISTER && v[1].reg.value==ZYDIS_REGISTER_RSP) frame=true;
        defined|=writes;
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
        if (accepted.size()>=8 || image.at(target,true).empty() ||
            (!image.sysv_abi() && image.vectorcall_entry(target)) ||
            !import_thunk_name(image,target).empty()) return false;
        auto types=Project::automatic(image,target);
        constexpr Reg windows[]={ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_RDX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        constexpr Reg unix_slots[]={ZYDIS_REGISTER_RDI,ZYDIS_REGISTER_RSI,ZYDIS_REGISTER_RDX,
                                    ZYDIS_REGISTER_RCX,ZYDIS_REGISTER_R8,ZYDIS_REGISTER_R9};
        const auto slots=image.sysv_abi() ? std::span<const Reg>(unix_slots) : std::span<const Reg>(windows);
        if (!types || types->parameter(target,static_cast<unsigned>(slots.size())).bits ||
            (image.project && image.project->typed(target))) return false;
        unsigned args=0;
        for (unsigned i=0;i<slots.size() && types->parameter(target,i).bits;++i) args|=mask(slots[i]);
        if (!args || !consistent_entry(image,target,args)) return false;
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
std::optional<SlotMove> slot_move(const FunctionOp &op) {
    const auto &ins=op.ins;
    const auto m=ins.mnemonic;
    if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVAPS &&
        m!=ZYDIS_MNEMONIC_MOVAPD && m!=ZYDIS_MNEMONIC_MOVDQA) return {};
    if (ins.operand_count_visible!=2 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY) return {};
    const bool load=op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
    const auto &mem=op.ops[load],&reg=op.ops[!load];
    if (!frame_slot(mem,ins.address_width) || mem.mem.base!=ZYDIS_REGISTER_RSP ||
        mem.mem.disp.value<0 || mem.mem.disp.value>4096+8*8+32 ||
        reg.type!=ZYDIS_OPERAND_TYPE_REGISTER || mem.size!=reg.size) return {};
    const auto r=reg.reg.value;
    unsigned id;
    if (m==ZYDIS_MNEMONIC_MOV && reg.size==64 && win64_nonvolatile_gpr(r))
        id=r-ZYDIS_REGISTER_RAX;
    else if (m!=ZYDIS_MNEMONIC_MOV && reg.size==128 && r>=ZYDIS_REGISTER_XMM6 && r<=ZYDIS_REGISTER_XMM15)
        id=16+r-ZYDIS_REGISTER_XMM0;
    else return {};
    return SlotMove{id,static_cast<unsigned>(mem.mem.disp.value),load};
}

// Require a straight-line prologue and exact agreement with the PE's
// independent unwind records. Keep one immutable offset per saved register.
// The path state below tracks which of these slots are still live.
using Offsets=std::array<unsigned,32>;
bool checked_slots(const Image &image,const FunctionCode &code,std::optional<unsigned> all,bool calls,Offsets &offsets,
                   bool pushes_only=false,bool recursive=false,std::vector<const FunctionOp *> *saves=nullptr) {
    using Op=Image::FrameOp;
    const auto start=code.ops.begin()->first;
    std::vector<Op> proof;
    proof.reserve(19);
    unsigned pushed=0,allocated=0,seen=0,prior_end=0;
    for (const auto &[ip,op]:code.ops) {
        const auto end=ip-start+op.ins.length;
        const auto cat=op.ins.meta.category;
        if (end>255 || (op.incoming && !(recursive && ip==start)) ||
            cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR ||
            cat==ZYDIS_CATEGORY_UNCOND_BR || op.ins.mnemonic==ZYDIS_MNEMONIC_RET) break;
        if (saves && (ip-start!=prior_end || op.non_branch_entry || op.remote_label)) break;
        prior_end=end;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (allocated || (saves && (!win64_nonvolatile_gpr(reg) || (seen&mask(reg))))) return false;
            seen|=mask(reg);
            pushed+=8;
            proof.push_back({Op::Push,end,unsigned(reg-ZYDIS_REGISTER_RAX),0});
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
            if (allocated || (pushed+n)%16!=8) return false;
            allocated=n;
            proof.push_back({Op::Allocate,end,0,n});
        } else if (const auto move=slot_move(op); move && !move->load) {
            if (pushes_only) continue;
            const auto kind=move->vector() ? Op::SaveXmm : Op::Save;
            const unsigned d=move->disp;
            if (move->vector()) {
                if (d%16 || d+16>allocated || (calls && d<32)) return false;
                if (saves) {
                    if (seen&move->bit()) return false;
                    saves->push_back(&op);
                }
            } else if (pushed || allocated || d<8 || d>32 || d%8) return false;
            for (const auto &prior:proof) if (prior.kind==kind && prior.value==d) return false;
            seen|=move->bit();
            offsets[move->id]=d;
            proof.push_back({kind,end,move->id%16,d});
        } else if (saves && !address_hint(op.ins) &&
                   (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                    full(op.ops[0].reg.value)==ZYDIS_REGISTER_RSP)) {
            break;
        }
    }
    if (!allocated || (all && seen!=*all)) return false;
    for (auto &op:proof) if (op.kind==Op::Save) op.value+=pushed+allocated;
    const auto &[last,op]=*code.ops.rbegin();
    if (code.separate_cleanup)
        return code.bound && std::uint64_t(last)+op.ins.length<=*code.bound && image.matches_cleanup_frame(start,*code.bound,proof);
    return image.matches_frame(start,last+op.ins.length,proof);
}

struct Frame {
    std::array<Reg,8> saves{};
    unsigned count=0,active=0,allocation=0;
    bool closing=false,padding=false;
    bool operator==(const Frame &) const =default;
};

// A direct recursive call can pass the address of a private slot in one
// Win64 argument register. Check every path where that address may still
// be live, including the callee's entry and the caller's continuation.
// A full overwrite ends the lifetime. Only a load inside the first eight
// bytes is allowed beforehand. Copies, partial writes and escapes fail.
unsigned recursive_input(const Image &image,const FunctionCode &code) {
    using It=decltype(code.ops)::const_iterator;
    const auto entry=code.ops.begin();
    if (!entry->second.non_branch_entry || !code.local_dispatch_closed()) return 0;
    unsigned pointer=0,calls=0;
    std::vector<It> pending{entry};
    std::optional<std::int64_t> slot;
    bool initialized=false;
    for (auto it=entry;it!=code.ops.end();++it) {
        const auto &[ip,op]=*it;
        const auto m=op.ins.mnemonic;
        // Require the address, initialization and call in the same block.
        // A pointer to a stale or partly initialized spill is insufficient.
        if (slot && (op.incoming || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
                     op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || terminal_instruction(op.ins,image.pe.subsystem)))
            return 0;
        if (m==ZYDIS_MNEMONIC_CALL) {
            if (!slot || !initialized || op.destination!=&entry->second || op.direct!=entry->first || op.no_return ||
                op.ins.raw.prefix_count || !op.ins.raw.imm[0].is_relative) return 0;
            ++calls;
            slot.reset();
        } else if (m==ZYDIS_MNEMONIC_LEA && op.ops[1].mem.base==ZYDIS_REGISTER_RSP) {
            const auto dst=op.ops[0].reg.value;
            if (dst!=ZYDIS_REGISTER_RCX && dst!=ZYDIS_REGISTER_RDX &&
                dst!=ZYDIS_REGISTER_R8 && dst!=ZYDIS_REGISTER_R9) return 0;
            if (slot || (pointer && pointer!=mask(dst))) return 0;
            pointer=mask(dst);
            slot=op.ops[1].mem.disp.value;
            initialized=false;
        } else {
            if (slot && m==ZYDIS_MNEMONIC_MOV && home(op.ops[0]) && op.ops[0].mem.disp.value==*slot)
                initialized=true;
            continue;
        }
        const auto next=std::next(it);
        if (next==code.ops.end() || next->first!=std::uint64_t(ip)+op.ins.length) return 0;
        pending.push_back(next);
    }
    if (slot || !pointer || !calls || calls!=entry->second.incoming) return 0;
    std::set<U32> seen;
    std::size_t dispatch_budget=code.ops.size()*8+256;
    while (!pending.empty()) {
        auto it=pending.back();
        pending.pop_back();
        for (;;) {
            const auto &[ip,op]=*it;
            const auto m=op.ins.mnemonic;
            if (m==ZYDIS_MNEMONIC_RET || m==ZYDIS_MNEMONIC_CALL || !seen.insert(ip).second) break;
            ZydisDecodedOperand storage[ZYDIS_MAX_OPERAND_COUNT];
            const auto args=data_operands(image,ip,op,storage);
            if (!args.data()) return 0;
            bool overwritten=false;
            for (const auto &v:args) if (operands(v)&pointer) {
                if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && v.actions==ZYDIS_OPERAND_ACTION_WRITE &&
                    v.size>=32) overwritten=true;
                else if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || m!=ZYDIS_MNEMONIC_MOV ||
                         v.actions!=ZYDIS_OPERAND_ACTION_READ || !v.size || v.size>64 ||
                         op.ins.address_width!=64 || v.mem.index!=ZYDIS_REGISTER_NONE ||
                         v.mem.segment!=ZYDIS_REGISTER_DS || v.mem.disp.value) return 0;
            }
            if (overwritten) break;
            const auto cat=op.ins.meta.category;
            if (cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR) {
                if (!op.direct && m==ZYDIS_MNEMONIC_JMP) {
                    const auto table=code.switches.find(ip);
                    if (table==code.switches.end() || table->second.possible() ||
                        table->second.targets.empty()) return 0;
                    bool complete=true;
                    table->second.each_transfer([&](U32 target,unsigned count) {
                        if (!complete || !dispatch_budget) { complete=false; return; }
                        --dispatch_budget;
                        const auto dest=code.ops.find(target);
                        if (dest==code.ops.end() || dest->second.incoming<count) complete=false;
                        else pending.push_back(dest);
                    });
                    if (!complete) return 0;
                    break;
                }
                if (!op.direct || !op.destination) return 0;
                pending.push_back(code.ops.find(*op.direct));
                if (cat==ZYDIS_CATEGORY_UNCOND_BR) break;
            }
            if (++it==code.ops.end() || it->first!=std::uint64_t(ip)+op.ins.length) return 0;
        }
    }
    return pointer;
}

// A recursive call starts a fresh frame. A jump to the prologue
// would instead repeat the saves in the current invocation.
// Account for every entry and exclude calls into the middle of the frame.
bool plain_recursion(const FunctionCode &code) {
    const auto &[start,entry]=*code.ops.begin();
    if (!entry.non_branch_entry || !code.local_dispatch_closed()) return false;
    unsigned calls=0;
    for (const auto &[ip,op]:code.ops) {
        if (ip!=start && op.non_branch_entry) return false;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_LEA && op.ops[1].mem.base==ZYDIS_REGISTER_RSP) return false;
        if (op.ins.meta.category!=ZYDIS_CATEGORY_CALL || !op.destination) continue;
        if (op.destination!=&entry || op.direct!=start || op.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
            op.no_return || op.ins.raw.prefix_count || !op.ins.raw.imm[0].is_relative) return false;
        ++calls;
    }
    return calls && calls==entry.incoming;
}

struct RecursiveFrame {
    bool plain=false;
    unsigned pointer=0,needed=0,available=UINT32_MAX;
    explicit operator bool() const {return plain || pointer;}
};

// Preserve the exact RSP coordinate system for ordinary data moves.
// An incoming stack argument starts beyond the return address and all
// four home slots. Private scalar slots are disjoint from those homes,
// but could alias an XMM save, so keep that combination unsupported.
bool separate_data(const FunctionOp &op,const Frame &state,unsigned slots) {
    const auto m=op.ins.mnemonic;
    if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVZX &&
        m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_MOVD && m!=ZYDIS_MNEMONIC_MOVQ) return false;
    if (op.ins.operand_count_visible!=2 || op.ins.operand_count!=2) return false;
    const bool load=op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER;
    const auto &mem=op.ops[load],&other=op.ops[!load];
    if (!frame_slot(mem,op.ins.address_width) || mem.mem.base!=ZYDIS_REGISTER_RSP ||
        (operands(other)&mask(ZYDIS_REGISTER_RSP)) || mem.mem.disp.value<0 ||
        !mem.size || mem.size>64 || mem.size%8) return false;
    const auto d=static_cast<std::uint64_t>(mem.mem.disp.value);
    return (load && d>=state.allocation+state.count*8+40) ||
           (!(slots&vectors) && d+mem.size/8<=state.allocation);
}

// With a corroborated push/allocation frame, [rsp+d] has a stable
// meaning if all visible accesses use exactly the same depth. Preserve
// each access, including outgoing stack arguments. Exclude the saves,
// the return address and any escape of the stack pointer.
bool fixed_access(const Image &image,U32 ip,const FunctionOp &op,const Frame &state,unsigned &depth,
                  unsigned slots,const Offsets &offsets,RecursiveFrame &recursive) {
    if (!state.allocation || state.closing || state.padding || image.project) return false;
    const auto &ins=op.ins;
    const unsigned here=state.count*8+state.allocation;
    if (depth && here!=depth) return false;
    if (recursive.pointer && ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
        const auto &src=op.ops[1].mem;
        if (ins.address_width!=64 || mask(op.ops[0].reg.value)!=recursive.pointer ||
            src.base!=ZYDIS_REGISTER_RSP || src.index!=ZYDIS_REGISTER_NONE ||
            src.disp.value<32 || src.disp.value%8 || src.disp.value>state.allocation-8) return false;
        depth=here;
        return true;
    }
    if (!ins.operand_count_visible || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
        bit_string_index(ins,op.ops)) return false;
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
    const ZydisDecodedOperand *slot=nullptr;
    for (unsigned n=0;n<ins.operand_count_visible;++n) {
        const auto &v=op.ops[n];
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            if (slot || !frame_slot(v,ins.address_width) || v.mem.base!=ZYDIS_REGISTER_RSP ||
                v.mem.disp.value<0 || !v.size || v.size>256 || v.size%8) return false;
            slot=&v;
        } else if (operands(v)&mask(ZYDIS_REGISTER_RSP)) return false;
    }
    if (!slot || implicit_touches(image,ip,op,mask(ZYDIS_REGISTER_RSP))) return false;
    const auto &mem=*slot;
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

// At every join, including a back edge, all incoming paths must agree on
// the complete live frame. Visit each instruction once. Interleaved ordinary
// arithmetic may not use hidden stack state or touch a register before its
// save or after its restoration.
std::vector<U32> frame_rows(const Image &image,const FunctionCode &code,Callees &checks,unsigned &depth) {
    const bool sysv=image.sysv_abi();
    unsigned all=0,slots=0;
    bool call=false,allocated=false,padding=false,initial=true,keep_stack=false,detached=false;
    for (const auto &[ip,op]:code.ops) {
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (reg==ZYDIS_REGISTER_RAX) {
                // Accept only the untouched incoming RAX after a sequence
                // of saves. A computed value may be a real stack argument.
                if (!sysv || padding || !initial || op.incoming || !code.automatic_types) return {};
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
            } else if (!sysv && op.ins.operand_count_visible==2 && op.ops[0].type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (const auto move=slot_move(op)) {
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
    if ((keep_stack && !slots) || (!call && !allocated && !saved_leaf) || (!all && !allocated && !padding)) return {};
    Offsets offsets{};
    if (slots && !checked_slots(image,code,all,call,offsets)) return {};
    // A fixed Win64 frame can contain both private data and XMM saves.
    // If an unknown callee could see those saves as stack arguments, keep
    // every vector transfer explicit while verifying the GPR frame.
    const bool fixed=!sysv && code.bound && !code.inferred && !code.windowed &&
                     !image.project && !(slots&~vectors);
    RecursiveFrame recursive;
    if (fixed && !slots && allocated) {
        recursive.plain=plain_recursion(code);
        if (!recursive.plain) recursive.pointer=recursive_input(image,code);
    }
    unsigned vector_depth=0;
    bool keep_vectors=false;
    using Iterator=decltype(code.ops)::const_iterator;
    std::vector<std::pair<Iterator,Frame>> pending{{code.ops.begin(),{}}};
    std::map<U32,Frame> joins;
    std::vector<U32> hidden;
    std::size_t visited=0;
    std::size_t dispatch_budget=code.ops.size()*8+256;
    bool exited=false;
    while (!pending.empty()) {
        auto [it,state]=pending.back();
        pending.pop_back();
        for (;;) {
            const auto &[ip,op]=*it;
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            if (op.incoming || it==code.ops.begin()) {
                auto [seen,fresh]=joins.emplace(ip,state);
                if (!fresh) {
                    if (seen->second!=state) return {};
                    break;
                }
            }
            if (++visited>code.ops.size()) return {};
            // Keep a push-only leaf's restore sequence contiguous. A case
            // can start at its first POP. An external direct tail still
            // needs frame_tail below and remains a visible transfer.
            if (saved_leaf) {
                if (op.incoming && (state.closing || m==ZYDIS_MNEMONIC_PUSH)) return {};
                if (state.closing && m!=ZYDIS_MNEMONIC_POP && m!=ZYDIS_MNEMONIC_RET &&
                    !(m==ZYDIS_MNEMONIC_JMP && op.direct && !op.destination)) return {};
            }
            if (m==ZYDIS_MNEMONIC_RET) {
                if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_width!=64 ||
                    ins.operand_count_visible || state.count || state.allocation || state.active) return {};
                exited=true;
                break;
            }
            if (op.no_return) {
                // A versioned ELF import at the exact end of the function
                // can terminate one path without an epilogue. Keep the call
                // visible, with the usual ABI checks. Exclude local helpers.
                if (!sysv || !image.is_elf() || image.project || !code.bound || code.inferred || code.windowed ||
                    std::uint64_t(ip)+ins.length!=*code.bound || m!=ZYDIS_MNEMONIC_CALL ||
                    ins.operand_count_visible!=1 || state.padding ||
                    (op.direct ? import_thunk_name(image,*op.direct) : import_target(image,ip,ins,op.ops[0])).empty())
                    return {};
            }
            if (terminal_instruction(ins,image.pe.subsystem) ||
                ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return {};
            bool hide=true;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                const auto reg=saved_register(op);
                if (state.closing || state.allocation || state.count>=state.saves.size() || (state.active&mask(reg)))
                    return {};
                if (reg==ZYDIS_REGISTER_RAX) {
                    state.allocation=8;
                    state.padding=true;
                } else {
                    state.saves[state.count++]=reg;
                    state.active|=mask(reg);
                }
            } else if (m==ZYDIS_MNEMONIC_POP) {
                const auto reg=saved_register(op);
                if (state.allocation || !state.count || state.saves[state.count-1]!=reg) return {};
                state.saves[--state.count]=ZYDIS_REGISTER_NONE;
                state.active&=~mask(reg);
                state.closing=true;
            } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
                if (state.closing || state.allocation) return {};
                state.allocation=n;
            } else if (const auto add=adjust(op,ZYDIS_MNEMONIC_ADD)) {
                if (state.allocation!=add || (state.active&vectors)) return {};
                state.allocation=0;
                state.padding=false;
                state.closing=true;
            } else if (const auto move=slots ? slot_move(op) : std::nullopt; move && (move->bit()&slots)) {
                const unsigned depth=move->vector() ? 0 : state.count*8+state.allocation;
                if (move->disp!=offsets[move->id]+depth || move->load!=bool(state.active&move->bit())) return {};
                if (fixed && move->vector()) {
                    const auto here=state.count*8+state.allocation;
                    if (!state.allocation || (vector_depth && here!=vector_depth)) return {};
                    vector_depth=here;
                }
                if (move->load) {
                    state.active&=~move->bit();
                    state.closing=true;
                } else {
                    if (state.closing) return {};
                    state.active|=move->bit();
                }
            } else {
                hide=false;
                if ((slots&vectors) && (m==ZYDIS_MNEMONIC_VZEROALL || restores_vector_state(m) ||
                    ins.meta.category==ZYDIS_CATEGORY_XSAVE || ins.meta.category==ZYDIS_CATEGORY_XSAVEOPT ||
                    m==ZYDIS_MNEMONIC_FXSAVE || m==ZYDIS_MNEMONIC_FXSAVE64)) return {};
                bool data=!fixed && slots && separate_data(op,state,slots);
                keep_stack|=data;
                unsigned visible=0;
                for (unsigned n=0;n<ins.operand_count_visible;++n) visible|=operands(op.ops[n]);
                if (fixed && state.allocation && (visible&mask(ZYDIS_REGISTER_RSP))) {
                    data=fixed_access(image,ip,op,state,depth,slots,offsets,recursive);
                    keep_vectors|=data && slots;
                }
                const auto forbidden=(data ? 0 : mask(ZYDIS_REGISTER_RSP))|(all&~state.active);
                if ((visible&forbidden) || implicit_touches(image,ip,op,forbidden)) return {};
                if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
                    if (state.closing || m!=ZYDIS_MNEMONIC_CALL || (op.destination && !recursive) ||
                        ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || (state.allocation+state.count*8)%16!=8 ||
                        (!sysv && state.allocation<32)) return {};
                    if (recursive.plain && op.destination)
                        recursive.available=std::min(recursive.available,state.allocation);
                    // Even beyond the shadow area a private slot might
                    // overlap a fifth or later argument to an unknown call.
                    if ((state.padding || (slots&vectors)) && (!op.direct || !checks.ordinary(*op.direct))) {
                        if (!fixed || state.padding) return {};
                        keep_vectors=true;
                    }
                    if (op.no_return) break;
                }
                if (op.exit_import) {
                    // An external throw arm has no normal successor. Only
                    // fall through with a complete Win64 call frame. Never
                    // hide stack state passed to the exit as an argument.
                    if (!fixed || slots || code.separate_cleanup || state.closing || state.padding || op.exit_stack ||
                        state.active!=all || state.allocation<32 || (state.count*8+state.allocation)%16!=8)
                        return {};
                    detached=true;
                } else if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                    if (!op.direct && !code.switches.empty()) {
                        const auto table=code.switches.find(ip);
                        if (table!=code.switches.end()) {
                            // A selector can have many aliases. Visit each
                            // destination with the frame at the dispatch,
                            // then check joins against ordinary branches.
                            const auto &s=table->second;
                            if (m!=ZYDIS_MNEMONIC_JMP || s.possible() || s.targets.empty()) return {};
                            bool complete=true;
                            s.each_transfer([&](U32 target,unsigned) {
                                if (!complete || !dispatch_budget) { complete=false; return; }
                                --dispatch_budget;
                                const auto entry=code.ops.find(target);
                                if (entry==code.ops.end() || !entry->second.incoming) { complete=false; return; }
                                pending.emplace_back(entry,state);
                            });
                            if (!complete) return {};
                            break;
                        }
                    }
                    if (!op.destination && !state.count && !state.allocation && !state.active &&
                        frame_tail(image,code,ip,op)) {
                        exited=true;
                        break;
                    }
                    if (!op.destination || !op.direct || !op.destination->incoming) return {};
                    const auto target=code.ops.find(*op.direct);
                    if (target==code.ops.end() || &target->second!=op.destination) return {};
                    pending.emplace_back(target,state);
                    if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
            }
            if (hide) {
                // A function signature names the entry even when its
                // first instruction is a save. Keep instruction comments,
                // stand-alone labels and all secondary entries anchored.
                const bool signature=it==code.ops.begin() && !op.incoming && image.project &&
                    image.project->return_width(ip) && image.project->comment(ip).empty();
                if (op.folded || op.loop_head || op.loop_latch ||
                    (op.non_branch_entry && !(recursive && it==code.ops.begin())) || code.transfers.contains(ip) ||
                    (!signature && marked(image,ip)) ||
                    (ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND))) return {};
                hidden.push_back(ip);
            }
            if (++it==code.ops.end() || std::uint64_t(ip)+ins.length!=it->first) return {};
        }
    }
    if (!exited || visited!=code.ops.size()) return {};
    if (recursive.plain && (recursive.available==UINT32_MAX || recursive.needed>recursive.available)) return {};
    if ((depth || recursive.plain || detached) && !slots && !checked_slots(image,code,all,call,offsets,true,bool(recursive))) return {};
    if (keep_vectors) {
        if (keep_stack || !vector_depth || (depth && depth!=vector_depth)) return {};
        depth=vector_depth;
        std::erase_if(hidden,[&](U32 ip){return bool(slot_move(code.ops.find(ip)->second));});
    }
    if (keep_stack) std::erase_if(hidden,[&](U32 ip){ return !slot_move(code.ops.find(ip)->second); });
    return hidden;
}

struct Copy {
    U32 ip;
    unsigned bit,bits;
    std::string_view name;
};

bool named_read(const FunctionOp &op,unsigned i,const Copy &copy) {
    if (!op.names || i>=op.names->inputs.size()) return false;
    switch (op.ins.mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_AND:
    case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_XOR: break;
    default: return false;
    }
    const auto &v=op.ops[i];
    if (v.type==ZYDIS_OPERAND_TYPE_REGISTER)
        return v.actions==ZYDIS_OPERAND_ACTION_READ && v.size==copy.bits && op.names->inputs[i]==copy.name;
    const std::string_view field=op.names->field;
    return v.type==ZYDIS_OPERAND_TYPE_MEMORY && copy.bits==64 && mask(v.mem.base)==copy.bit &&
           v.mem.index==ZYDIS_REGISTER_NONE && field.starts_with(copy.name) &&
           field.substr(copy.name.size()).starts_with("->");
}

// Project::bind names exact-width input reads and verified member accesses.
// An entry copy into a saved register is redundant only if all uses already
// refer to that very parameter, and each normal exit replaces the register.
void copy_rows(const Image &image,const FunctionCode &code,const FunctionBody &body,Callees &checks,
               std::vector<U32> &hidden) {
    if (!code.automatic_types || code.operand_names.empty() || code.ops.size()>512 ||
        (!image.sysv_abi() && image.vectorcall_entry(code.ops.begin()->first))) return;
    const bool sysv=image.sysv_abi();
    std::array<Copy,8> copies{};
    unsigned saved=0,active=0,n=0,restored=0,steps=0,assigned=0;
    bool prologue=true,returned=false;
    std::vector<U32> callees;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        const auto *v=op.ops;
        // Count only full-width kills in the straight block ending at a
        // return. A jump around even one restore invalidates that copy.
        if (op.incoming) restored=0;
        const bool selector=code.intersects_dispatch(ip,std::uint64_t(ip)+ins.length);
        if (op.incoming || selector || ++steps>24 || ins.meta.category==ZYDIS_CATEGORY_CALL ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)
            prologue=false;
        if (!prologue && !active) return;
        if (prologue && m==ZYDIS_MNEMONIC_PUSH) saved|=mask(saved_register(op));
        if (prologue && m==ZYDIS_MNEMONIC_MOV && home(v[0]) && v[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
            saved|=mask(v[1].reg.value);
        if (m==ZYDIS_MNEMONIC_RET && !ins.operand_count_visible && ins.operand_width==64 &&
            ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR) {
            active&=restored;
            returned=true;
            restored=0;
            prologue=false;
            continue;
        }
        if (op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
            ins.meta.category==ZYDIS_CATEGORY_INTERRUPT || ins.meta.category==ZYDIS_CATEGORY_SYSCALL) return;
        if (ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
            if ((!op.direct || !op.destination) &&
                (m!=ZYDIS_MNEMONIC_JMP || !code.switches.contains(ip) || code.switches.at(ip).possible())) return;
            if (ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) restored=0;
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (!op.direct || op.destination || m!=ZYDIS_MNEMONIC_CALL ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return;
            if (std::find(callees.begin(),callees.end(),*op.direct)==callees.end()) {
                if (callees.size()>=8) return;
                callees.push_back(*op.direct);
            }
        }
        if (active && implicit_touches(image,ip,op,active)) return;
        for (unsigned j=0;j<ins.operand_count_visible && active;++j) {
            const auto bits=active&operands(v[j]);
            if (!bits) continue;
            if (selector) {
                active&=~bits;
                continue;
            }
            if (!j && ((m==ZYDIS_MNEMONIC_POP && saved_register(op)!=ZYDIS_REGISTER_NONE) ||
                       (m==ZYDIS_MNEMONIC_MOV && home(v[1])))) {
                restored|=bits;
                continue;
            }
            for (unsigned i=0;i<n;++i) if ((bits&copies[i].bit) && !named_read(op,j,copies[i]))
                active&=~copies[i].bit;
        }
        if (!prologue || m!=ZYDIS_MNEMONIC_MOV || !op.names || op.names->inputs[1].empty() ||
            v[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || v[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            v[0].size<32 || v[0].size!=v[1].size || op.folded || marked(image,ip)) continue;
        const auto dest=full(v[0].reg.value),src=full(v[1].reg.value);
        const auto bit=mask(dest);
        if (!(saved&bit) || (assigned&bit) || !nonvolatile_gpr(dest,sysv) ||
            nonvolatile_gpr(src,sysv) || n==copies.size()) continue;
        if (src!=ZYDIS_REGISTER_RCX && src!=ZYDIS_REGISTER_RDX && src!=ZYDIS_REGISTER_R8 && src!=ZYDIS_REGISTER_R9 &&
            src!=ZYDIS_REGISTER_RDI && src!=ZYDIS_REGISTER_RSI) continue;
        assigned|=bit;
        active|=bit;
        copies[n++]={ip,bit,v[0].size,op.names->inputs[1]};
    }
    if (!active || !returned) return;
    // Raw assembly and register min/max can print physical operands
    // even when a name is available on the instruction.
    unsigned single=0;
    for (const auto &row:body.rows) {
        if (row.kind==BodyRowKind::Statement && row.compact_count==1 && !row.indented &&
            row.region==RegionForm::None)
            for (unsigned i=0;i<n;++i) if (copies[i].ip==row.rva) single|=copies[i].bit;
        if (row.kind==BodyRowKind::Assembly || row.kind==BodyRowKind::Select) {
            auto it=std::next(code.ops.find(row.rva),row.kind==BodyRowKind::Select ? row.count-1 : 0);
            if (row.kind==BodyRowKind::Select && row.op->compare_back) std::advance(it,-int(row.op->compare_back));
            const auto &op=it->second;
            for (unsigned j=0;j<op.ins.operand_count_visible;++j) active&=~operands(op.ops[j]);
        }
    }
    active&=single;
    if (!active) return;
    for (auto target:callees) if (!checks.ordinary(target)) return;
    for (unsigned i=0;i<n;++i) if (active&copies[i].bit) hidden.push_back(copies[i].ip);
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
        if (touches(image,ip,op,mask(ZYDIS_REGISTER_RSP)) &&
            (code.switches.empty() || image.sysv_abi() || !separate_data(op,Frame{},0))) return false;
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

bool local_operation(ZydisMnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVZX:
    case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
    case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_INC:
    case ZYDIS_MNEMONIC_DEC: case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR:
    case ZYDIS_MNEMONIC_XOR: return true;
    default: return false;
    }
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
};
enum class FramePurpose { Locals, RegisterExits, CallWrites, CleanupWrites };
std::optional<FixedFrame> checked_frame(const Image &image,const FunctionCode &code,
                                        const Locals &locals,bool pdb,FramePurpose purpose) {
    const bool register_exits=purpose!=FramePurpose::Locals;
    const bool local_writes=purpose==FramePurpose::CallWrites || purpose==FramePurpose::CleanupWrites;
    if (!code.jumps.empty() || !code.local_dispatch_closed() || code.ops.empty()) return {};
    const auto shadow=image.sysv_abi() ? 0u : 32u;
    unsigned saved=0,allocation=0,remaining=0;
    bool closing=false,returned=false,calls=false;
    // A MinGW frame must also agree with the indexed PE unwind table,
    // instruction by instruction. Reject other saves and dynamic frames.
    const bool pe=register_exits || (!image.symbols && !locals.cfa.empty());
    const auto entry=code.ops.begin()->first;
    using Op=Image::FrameOp;
    std::array<Op,10> proof; // Eight GPRs, allocation and optional frame pointer.
    unsigned restore_xmm=0;
    Offsets spills{};
    auto next=entry;
    U32 body=0;
    bool indirect=false;
    std::size_t row=0;
    for (auto it=code.ops.begin();it!=code.ops.end();++it) {
        const auto &[ip,op]=*it;
        if (register_exits && (op.remote_label || op.non_branch_entry)) return {};
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (!locals.cfa.empty()) {
            const auto &cfa=locals.cfa;
            while (row+1<cfa.size() && cfa[row+1].ip<=ip) ++row;
            const auto expected=8+(closing ? remaining : saved+allocation);
            if (row+1>=cfa.size() || cfa[row].ip>ip || cfa[row].bytes!=expected ||
                cfa[row+1].ip<ip+ins.length) return {};
        }
        if ((!allocation || closing) && ip!=next) return {};
        next=ip+ins.length;
        if (closing) {
            if (op.incoming) return {};
            if (remaining) {
                const auto reg=saved_register(op);
                if (m!=ZYDIS_MNEMONIC_POP || reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) return {};
                remaining-=8;
                if (pe && proof[remaining/8].reg!=unsigned(reg-ZYDIS_REGISTER_RAX)) return {};
            } else {
                if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return {};
                if (local_writes && m==ZYDIS_MNEMONIC_JMP && op.direct && !op.linked()) {
                    // Another epilogue may transfer directly to a
                    // separate routine. A local target is never an exit.
                    const auto dest=image.runtime_piece(*op.direct);
                    if (!dest || dest->entry!=*op.direct || dest->begin!=*op.direct ||
                        (*op.direct>=entry && *op.direct<*code.bound)) return {};
                } else if (register_exits && m==ZYDIS_MNEMONIC_JMP) {
                    const auto &target=op.ops[0];
                    if (op.direct || op.linked() || ins.operand_count_visible!=1 || target.size!=64 ||
                        (ins.attributes&ZYDIS_ATTRIB_HAS_BND)) return {};
                    if (target.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                        if (gpr_number(target.reg.value)<0 || target.reg.value==ZYDIS_REGISTER_RSP) return {};
                    } else if (!local_writes || target.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
                               target.mem.type!=ZYDIS_MEMOP_TYPE_MEM || ins.address_width!=64 ||
                               target.mem.index!=ZYDIS_REGISTER_NONE || target.mem.base==ZYDIS_REGISTER_RSP ||
                               target.mem.base==ZYDIS_REGISTER_NONE || (ins.attributes&ZYDIS_ATTRIB_HAS_SEGMENT)) return {};
                    indirect=true;
                } else if (m!=ZYDIS_MNEMONIC_RET || ins.operand_width!=64 || ins.operand_count_visible) return {};
                closing=false;
                returned=true;
            }
            continue;
        }
        const bool branch=ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR;
        if (!allocation) {
            if (op.incoming || branch || ins.meta.category==ZYDIS_CATEGORY_CALL) return {};
            if (m==ZYDIS_MNEMONIC_PUSH) {
                const auto reg=saved_register(op);
                if (reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) return {};
                if (pe) {
                    if (saved>=64 || !win64_nonvolatile_gpr(reg) || next-entry>255) return {};
                    const auto id=unsigned(reg-ZYDIS_REGISTER_RAX);
                    for (unsigned i=0;i<saved/8;++i) if (proof[i].reg==id) return {};
                    proof[saved/8]={Op::Push,next-entry,id,0};
                }
                saved+=8;
                continue;
            }
            if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
                if (pdb && (n!=locals.frame || saved!=locals.saved)) return {};
                if (!locals.cfa.empty() && saved<locals.saved) return {};
                if (pe) {
                    if ((saved+n)%16!=8 || next-entry>255) return {};
                    proof[saved/8]={Op::Allocate,next-entry,0,n};
                    const auto end=register_exits ? *code.bound : locals.cfa.back().ip;
                    unsigned count=saved/8+1;
                    // An RBP-relative frame must have the exact bias in
                    // the unwind code. The actual teardown still uses RSP.
                    const auto after=std::next(it);
                    if (local_writes && after!=code.ops.end() && after->first==next && !after->second.incoming) {
                        const auto &lea=after->second;
                        const auto &base=lea.ops[1];
                        if (lea.ins.mnemonic==ZYDIS_MNEMONIC_LEA &&
                            lea.ops[0].reg.value==ZYDIS_REGISTER_RBP &&
                            base.type==ZYDIS_OPERAND_TYPE_MEMORY && lea.ins.address_width==64 &&
                            base.mem.base==ZYDIS_REGISTER_RSP && base.mem.index==ZYDIS_REGISTER_NONE &&
                            base.mem.disp.value>=0 && base.mem.disp.value<=n &&
                            std::ranges::any_of(std::span(proof).first(saved/8),[](const auto &p) {return p.reg==5;}))
                            proof[count++]={Op::SetFrame,next+lea.ins.length-entry,5,static_cast<unsigned>(base.mem.disp.value)};
                    }
                    const auto ops=std::span(proof).first(count);
                    if (purpose==FramePurpose::CleanupWrites) {
                        if (!image.matches_cleanup_frame(entry,end,ops)) return {};
                    } else if (!image.matches_frame(entry,end,ops)) {
                        if (!local_writes) return {};
                        // Reuse the full prologue check for vector spills.
                        // It checks the last decoded op against the extent.
                        const auto &[last,tail]=*code.ops.rbegin();
                        if (std::uint64_t(last)+tail.ins.length!=end) return {};
                        std::vector<const FunctionOp *> saves;
                        if (!checked_slots(image,code,{},true,spills,false,false,&saves) || saves.empty()) return {};
                        for (auto *save:saves) restore_xmm|=slot_move(*save)->bit();
                    }
                }
                allocation=n;
                body=next;
                continue;
            }
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_ADD)) {
            if (n!=allocation) return {};
            auto before=it;
            for (auto pending=restore_xmm;pending;) {
                if (before==code.ops.begin() || before->second.incoming) return {};
                const auto next_ip=before->first;
                const auto &prior=*--before;
                const auto move=slot_move(prior.second);
                if (prior.first+prior.second.ins.length!=next_ip || !move || !move->load ||
                    !(pending&move->bit()) || spills[move->id]!=move->disp) return {};
                pending&=~move->bit();
            }
            remaining=saved;
            closing=true;
            continue;
        }
        if (branch && (!op.direct || !op.destination)) {
            const auto table=code.switches.find(ip);
            if (m!=ZYDIS_MNEMONIC_JMP || table==code.switches.end() || table->second.possible() ||
                table->second.targets.empty()) return {};
            // Every target is in the fixed part of this frame. The
            // epilogue checks above prohibit an entry after teardown.
            bool complete=true;
            table->second.each_transfer([&](U32 target,unsigned count) {
                if (!complete) return;
                const auto dest=code.ops.find(target);
                if (target<body || dest==code.ops.end() || dest->second.incoming<count) complete=false;
            });
            if (!complete) return {};
        }
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (m!=ZYDIS_MNEMONIC_CALL || op.destination || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                allocation<shadow || (saved+allocation)%16!=8) return {};
            calls=true;
        }
        if (terminal_instruction(ins,image.pe.subsystem) || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
            ins.meta.category==ZYDIS_CATEGORY_SYSCALL || implicit_touches(image,ip,op,mask(ZYDIS_REGISTER_RSP))) return {};
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) &&
                full(v.reg.value)==ZYDIS_REGISTER_RSP) return {};
        }
    }
    if (!returned || closing || (register_exits && !indirect)) return {};
    return FixedFrame{body,saved,allocation,calls};
}

template<class Code,class Emit>
void visit_fixed_locals(const Image &image,const Locals &locals,Code &code,bool pdb,Emit emit) {
    if (locals.slots.empty()) return;
    const auto frame=checked_frame(image,code,locals,pdb,FramePurpose::Locals);
    if (!frame) return;
    const auto &[first,saved,allocation,calls]=*frame;
    const auto shadow=image.sysv_abi() ? 0u : 32u;
    auto body=code.ops.lower_bound(first);
    for (auto it=body;it!=code.ops.end();++it) {
        auto &[ip,op]=*it;
        if (op.names && !op.names->field.empty()) continue;
        if (!local_operation(op.ins.mnemonic) && op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA) continue;
        for (unsigned i=0;i<op.ins.operand_count_visible && i<2;++i) {
            const auto &v=op.ops[i];
            if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.base!=ZYDIS_REGISTER_RSP ||
                v.mem.disp.value<0 || v.mem.disp.value>=allocation) continue;
            const bool address=op.ins.mnemonic==ZYDIS_MNEMONIC_LEA;
            if (address) {
                if (i!=1 || op.ops[0].size!=64 || op.ins.address_width!=64 ||
                    v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN || v.mem.index!=ZYDIS_REGISTER_NONE) continue;
            } else if (!frame_slot(v,op.ins.address_width) || !v.size || v.size%8) continue;
            const auto offset=static_cast<U32>(v.mem.disp.value);
            const auto bytes=address ? 0u : v.size/8u;
            const auto end=offset+(address ? 1 : bytes);
            const Locals::Slot *match=nullptr;
            U32 within=0;
            for (const auto &slot:locals.slots) {
                const auto base=locals.cfa.empty() ? std::int64_t(slot.offset) :
                    std::int64_t(saved)+allocation+8-slot.offset;
                if (ip+op.ins.length<=slot.begin || ip>=slot.end ||
                    end<=base || offset>=base+slot.bytes) continue;
                if (match || ip<slot.begin || ip+op.ins.length>slot.end ||
                    base<(calls ? shadow : 0) || base+slot.bytes>allocation ||
                    offset<base || end>base+slot.bytes) {
                    match=nullptr;
                    break;
                }
                match=&slot;
                within=offset-static_cast<U32>(base);
            }
            if (!match || match->name.empty()) continue;
            auto name=local_access(match->name,match->fields,within,bytes,false);
            if (name.empty()) continue;
            emit(ip,op,i,match,std::move(name));
        }
    }
}

void bind_fixed_locals(const Image &image,const Locals &locals,FunctionCode &code,bool pdb) {
    visit_fixed_locals(image,locals,code,pdb,
        [&](U32 ip,FunctionOp &op,unsigned i,const Locals::Slot *,std::string name) {
            auto &names=code.operand_names[ip];
            names.address_base=false;
            names.inputs[i]=std::move(name);
            op.names=&names;
        });
}

} // namespace

std::optional<Win64PointerFrame> checked_pointer_frame(const Image &image,U32 begin,U32 end,
                                                       const FunctionCode *code,FrameAnchor anchor) {
    if (image.sysv_abi() || begin>=end) return {};
    Win64PointerFrame frame;
    using Op=Image::FrameOp;
    std::array<Op,20> proof;
    unsigned count=0,offset=0,bytes=0,saved=0,base=0,anchored=0;
    unsigned requested=0;
    bool established=false,probed=false;
    // A call query already has the operations and their entry marks.
    // The independent switch proof can run before that map exists.
    auto at=code ? code->ops.begin() : decltype(code->ops.begin()){};
    FunctionOp raw;
    while (count<proof.size() && offset<end-begin) {
        const auto ip=begin+offset;
        const FunctionOp *picked=&raw;
        if (code) {
            if (at==code->ops.end() || at->first!=ip) break;
            picked=&at->second;
            ++at;
        } else if (!intel_decoder().read(image.at(ip,true),raw.ins,raw.ops)) break;
        const auto &op=*picked;
        if (established && !xmm_store_copy(op.ins,op.ops)) break;
        if (op.ins.length>end-ip || op.non_branch_entry || op.remote_label || op.incoming ||
            op.names || (op.ins.attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT))) return {};
        offset+=op.ins.length;
        const auto &dst=op.ops[0],&src=op.ops[1];
        if (established) {
            if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.size!=128 || !frame_slot(dst,op.ins.address_width) ||
                dst.mem.base!=ZYDIS_REGISTER_RBP || src.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                src.reg.value<ZYDIS_REGISTER_XMM6 || src.reg.value>ZYDIS_REGISTER_XMM15) return {};
            const auto slot=dst.mem.disp.value+base;
            const auto reg=static_cast<unsigned>(xmm_id(src.reg.value));
            if (slot<0 || (slot&15) || slot+16>bytes || (saved&(1u<<(16+reg)))) return {};
            for (unsigned i=frame.count+2;i<count;++i)
                if (proof[i].value==static_cast<unsigned>(slot)) return {};
            saved|=1u<<(16+reg);
            frame.first_save=std::min(frame.first_save,static_cast<unsigned>(slot));
            proof[count++]={Op::SaveXmm,offset,reg,static_cast<unsigned>(slot)};
        } else if (!bytes && !probed && op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH &&
            dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.size==64 && win64_nonvolatile_gpr(dst.reg.value)) {
            const unsigned reg=gpr_number(dst.reg.value);
            if (frame.count>=frame.saved.size() || (saved&(1u<<reg))) return {};
            frame.saved[frame.count++]=dst.reg.value;
            saved|=1u<<reg;
            proof[count++]={Op::Push,offset,reg,0};
        } else if (anchor==FrameAnchor::AnyVerified && !bytes && !anchored && !probed &&
                   (saved&(1u<<5)) && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                   dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==ZYDIS_REGISTER_RBP &&
                   src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_RSP) {
            anchored=frame.count;
            proof[count++]={Op::SetFrame,offset,5,0};
        } else if (!bytes && !requested && op.ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
                   dst.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   (dst.reg.value==ZYDIS_REGISTER_EAX || dst.reg.value==ZYDIS_REGISTER_RAX) &&
                   src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && src.imm.value.u>=4096 &&
                   src.imm.value.u<=INT32_MAX) {
            // Large allocations can materialize their size between saves.
            // Only pushes of distinct nonvolatile GPRs may intervene.
            requested=static_cast<unsigned>(src.imm.value.u);
        } else if (!bytes && requested && !probed && op.ins.mnemonic==ZYDIS_MNEMONIC_CALL &&
                   op.ins.length==5 && op.ins.raw.imm[0].is_relative && (saved&(1u<<5))) {
            const auto target=std::int64_t(begin)+offset+op.ins.raw.imm[0].value.s;
            if (target<=0 || target>UINT32_MAX || (target>=begin && target<end) ||
                !verified_probe_body(image,static_cast<U32>(target))) return {};
            frame.probe_call=ip;
            probed=true;
        } else if (!bytes && (op.ins.mnemonic==ZYDIS_MNEMONIC_SUB || op.ins.mnemonic==ZYDIS_MNEMONIC_ADD) &&
                   dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==ZYDIS_REGISTER_RSP &&
                   (saved&(1u<<5))) {
            if (probed && op.ins.mnemonic==ZYDIS_MNEMONIC_SUB &&
                src.type==ZYDIS_OPERAND_TYPE_REGISTER && src.reg.value==ZYDIS_REGISTER_RAX)
                bytes=requested;
            else if (!requested && src.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
                // ADD rsp,-128 fits a sign-extended byte. Its unwind
                // record still has to describe the same allocation.
                const auto amount=op.ins.mnemonic==ZYDIS_MNEMONIC_ADD ? 0-src.imm.value.u : src.imm.value.u;
                if (!amount || amount>INT32_MAX) return {};
                bytes=static_cast<unsigned>(amount);
            } else return {};
            proof[count++]={Op::Allocate,offset,0,bytes};
            if (anchored) {
                // SET_FPREG was at displacement zero, before the rest
                // of the pushes and the allocation lowered RSP.
                base=bytes+8*(frame.count-anchored);
                established=true;
            }
        } else if (bytes && op.ins.mnemonic==ZYDIS_MNEMONIC_LEA &&
                   dst.type==ZYDIS_OPERAND_TYPE_REGISTER && dst.reg.value==ZYDIS_REGISTER_RBP &&
                   src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.base==ZYDIS_REGISTER_RSP &&
                   src.mem.index==ZYDIS_REGISTER_NONE && op.ins.address_width==64 &&
                   src.mem.disp.value>0 && src.mem.disp.value<=240 && !(src.mem.disp.value&15) &&
                   src.mem.disp.value<=bytes) {
            base=static_cast<unsigned>(src.mem.disp.value);
            proof[count++]={Op::SetFrame,offset,5,base};
            established=true;
        } else return {};
    }
    if (!established || (bytes+8*frame.count)%16!=8) return {};
    const auto ops=std::span(proof).first(count);
    if (!image.matches_frame(begin,end,ops) && !image.matches_cleanup_frame(begin,end,ops)) return {};
    frame.body=begin+offset;
    frame.bytes=bytes;
    frame.bias=base;
    return frame;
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

FixedLocals fixed_local_operands(const Image &image,const FunctionCode &code,const Project &types) {
    FixedLocals result;
    visit_fixed_locals(image,types.local_variables(),code,types.from_pdb(),
        [&](U32 ip,const FunctionOp &,unsigned i,const Locals::Slot *s,const std::string &) {
            result.emplace(std::pair{ip,i},s);
        });
    return result;
}

// Only integer and pointer declarations have a complete sequence of
// eight-byte argument slots in both supported ABIs. Name intact reads
// while the entry RSP is known, before grouping any copies or conditions.
void bind_stack_inputs(const Image &image,const Project &types,FunctionCode &code) {
    bind_local_registers(types.local_variables(),code);
    bind_fixed_locals(image,types.local_variables(),code,types.from_pdb());
    const bool sysv=image.sysv_abi();
    const unsigned regs=sysv ? 6 : 4;
    const auto start=code.ops.begin()->first;
    if (!types.parameter(start,regs).bits || (!sysv && image.vectorcall_entry(start))) return;
    // Skip the return address and, on Win64, four home slots.
    std::int64_t first=sysv ? 8 : 40;
    const unsigned sp=mask(ZYDIS_REGISTER_RSP);
    auto next=start;
    for (auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (ip!=next || op.incoming || op.no_return || terminal_instruction(ins,image.pe.subsystem) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR || ins.meta.category==ZYDIS_CATEGORY_INTERRUPT ||
            ins.meta.category==ZYDIS_CATEGORY_SYSCALL) break;
        next=ip+ins.length;
        if (m==ZYDIS_MNEMONIC_PUSH) {
            const auto reg=saved_register(op);
            if (reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RSP) break;
            first+=8;
            continue;
        }
        if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
            op.ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && op.ops[0].reg.value==ZYDIS_REGISTER_RSP) {
            if (op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) break;
            const auto n=op.ops[1].imm.value.s;
            if (n%8 || n<INT32_MIN || n>INT32_MAX || (m==ZYDIS_MNEMONIC_SUB ? n<=0 : n>=0)) break;
            first+=m==ZYDIS_MNEMONIC_SUB ? n : -n;
            continue;
        }
        if (implicit_touches(image,ip,op,sp)) break;
        // An address escape, indexed access, or overlapping write ends
        // the proof. Ordinary outgoing stores below 'first' do not.
        const ZydisDecodedOperand *cell=nullptr;
        for (unsigned i=0;i<ins.operand_count_visible;++i) {
            const auto &v=op.ops[i];
            if (!(operands(v)&sp)) continue;
            if (cell || !frame_slot(v,ins.address_width) || !v.size || v.size%8 ||
                bit_string_index(ins,op.ops)) return;
            cell=&v;
        }
        if (!cell) continue;
        const auto delta=cell->mem.disp.value-first;
        if ((cell->actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) && delta+cell->size/8>0) break;
        if (delta<0 || delta%8 || delta>=64*8 || cell->actions!=ZYDIS_OPERAND_ACTION_READ ||
            (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD &&
             m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST)) continue;
        const auto arg=types.parameter(start,regs+static_cast<unsigned>(delta/8));
        if (arg.bits!=cell->size || (op.names && !op.names->field.empty())) continue;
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
    const auto entry=code.ops.begin()->first;
    unsigned count=0,allocation=0,saved=0,spills=0;
    std::array<Reg,8> pushes{};
    U32 resume=entry;
    for (const auto &[ip,op]:code.ops) {
        if (ip>=restores.front().first || ip-entry>=255 || op.incoming ||
            op.ins.meta.category==ZYDIS_CATEGORY_CALL || op.ins.meta.category==ZYDIS_CATEGORY_COND_BR ||
            op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) break;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_PUSH) {
            const auto r=saved_register(op);
            if (!win64_nonvolatile_gpr(r) || (saved&mask(r)) || count==pushes.size() || allocation) return {};
            pushes[count++]=r;
            saved|=mask(r);
        } else if (const auto n=adjust(op,ZYDIS_MNEMONIC_SUB)) {
            if (allocation) return {};
            allocation=n;
        } else if (const auto move=slot_move(op); move && move->vector() && !move->load) {
            if (!allocation || (spills&move->bit())) return {};
            spills|=move->bit();
        } else continue;
        resume=ip+op.ins.length;
    }
    Offsets offsets{};
    if (!allocation || !checked_slots(image,code,saved|spills,true,offsets)) return {};
    // No plain return can bypass the common actions. An independent
    // entry or an unrepresented RET keeps all restores at their sites.
    std::size_t found=0;
    for (const auto &[ip,op]:code.ops) {
        if (op.non_branch_entry) return {};
        if (op.ins.meta.category==ZYDIS_CATEGORY_RET &&
            (found==restores.size() || restores[found++].last!=ip)) return {};
    }
    if (found!=restores.size()) return {};

    auto check=[&](U32 first,U32 last,unsigned count,unsigned allocation,unsigned spills) {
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
                if (allocation || !count || saved_register(op)!=pushes[--count]) return false;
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
            !check(first,last,count,allocation,spills)) return {};
        if (first==base.first) continue;
        const auto bytes=image.at(first,true);
        if (bytes.size()<length || !std::equal(ref.begin(),ref.begin()+length,bytes.begin())) return {};
    }
    return resume;
}

// Recognize individual prologue stores even if the rest of the body
// is unsuitable for hiding the frame. The instruction and unwind
// record must agree on the register, displacement and instruction end.
std::vector<const FunctionOp *> prologue_vector_saves(const Image &image,const FunctionCode &code) {
    std::vector<const FunctionOp *> saves;
    Offsets offsets{};
    if (!code.ops.empty() && code.bound && !code.inferred && !code.overlap && !code.fragment &&
        !code.windowed && code.partial.empty() && !code.resume_rva && !image.sysv_abi() &&
        checked_slots(image,code,std::nullopt,true,offsets,false,false,&saves)) return saves;
    return {};
}

// Keep the original body, assembly addresses and labels intact. Only
// the index used to paginate the compact explanation changes.
void compact_frame(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.ops.size()<4 || !code.jumps.empty()) return;
    Callees checks{image,{}};
    unsigned depth=0;
    auto hidden=frame_rows(image,code,checks,depth);
    const bool frame=!hidden.empty();
    if (code.local_dispatch_closed()) copy_rows(image,code,body,checks,hidden);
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
