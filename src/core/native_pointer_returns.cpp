#include "native_pointer_returns.hpp"
#include "native_transfer_walk.hpp"
#include "native_function.hpp"
#include "native_micro_ir.hpp"
#include "native_callback_lanes.hpp"
#include "native_value_flags.hpp"
#include "native_abi.hpp"
#include "native_abi_summary.hpp"
#include "native_local.hpp"
#include "native_pe_runtime.hpp"
#include "native_xref_decode.hpp"
#include <algorithm>
#include <bit>

namespace dfa::native::xref {
namespace {
using Value=ReturnedPointer;
using Base=Value::Base;
using Operand=ZydisDecodedOperand;
using Instruction=ZydisDecodedInstruction;
using U32=std::uint32_t;
using U64=std::uint64_t;
using I64=std::int64_t;

unsigned index(ZydisRegister r) {
    const auto parent=ZydisRegisterGetLargestEnclosing(ZYDIS_MACHINE_MODE_LONG_64,r);
    return ZydisRegisterGetClass(parent)==ZYDIS_REGCLASS_GPR64 ? ZydisRegisterGetId(parent) : 16;
}
bool high(ZydisRegister r) {
    return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH;
}
U64 mask(unsigned width) { return width==64 ? UINT64_MAX : (U64{1}<<width)-1; }
Value number(U64 n) { return {Base::Literal,0,0,n}; }
Value plus(Value v,I64 amount) {
    // No accumulated offset can exceed the instruction budget times a
    // signed disp32. Keep machine-sized literal arithmetic unsigned.
    if (v.base==Base::Relative || v.base==Base::Arm) return {};
    if (v.base==Base::Literal && !v.depth) v.literal+=amount;
    else v.offset[v.depth]+=amount;
    return v;
}

using conditions::known_flags;

// Each inlined call owns its stack interval. Local push/spill data can
// flow back through a return. No read may reinterpret a return address.
struct Frame { U32 begin,end,resume; I64 top; };
struct SlotWatch { unsigned &work; std::optional<I64> at; bool hit=false; };
struct ContinuedCall { U32 site; unsigned kept; };
struct Path {
    U32 pc=0;
    unsigned level=0;
    std::array<Frame,4> frames{};
    std::array<Value,16> regs{};
    struct Cell { I64 offset; unsigned size; Value value; };
    std::vector<Cell> locals;
    // Allocate only the vector registers actually touched by the helper.
    using Pair=std::array<Value,2>;
    struct SavedPair {ZydisRegister reg; Pair values;};
    std::vector<SavedPair> packed;
    Value lane(ZydisRegister reg,unsigned n) const {
        for (const auto &v:packed) if (v.reg==reg) return v.values[n];
        return {};
    }
    void assign(ZydisRegister reg,Pair values) {
        for (auto &v:packed) if (v.reg==reg) {v.values=values;return;}
        packed.push_back({reg,values});
    }
    // Keep overwritten bytes separate from the live cells. A partial
    // overwrite must never resurrect the incoming stack argument.
    struct Range { I64 at,end; };
    std::vector<Range> modified;
    bool caller_frame=false,passed_callback=false;
    SlotWatch *watch=nullptr;
    bool changed(I64 at,unsigned width) const {
        for (const auto &span:modified) if (span.at<at+width && at<span.end) return true;
        return false;
    }
    struct Write { Value address,value; unsigned width; };
    std::vector<Write> writes;
    U32 flags=UINT32_MAX,comparison=UINT32_MAX;
    PointerChoice choice;

    bool enter(const Image &image,U32 dest,U32 resume,I64 top) {
        if (level>=frames.size()) return false;
        const auto fn=image.function_range(dest);
        if (fn && fn->first!=dest) return false;
        const auto bytes=image.at(dest,true);
        if (bytes.empty()) return false;
        const auto size=std::min<std::size_t>(bytes.size(),PointerReturns::body_bytes);
        const auto length=fn ? std::min<std::size_t>(fn->second-dest,size) : image.inferred_length(dest,size);
        if (!length || length>UINT32_MAX-dest || !image.contiguous_code(dest,length)) return false;
        for (unsigned i=0;i<level;++i) if (frames[i].begin==dest) return false;
        frames[level++]={dest,dest+static_cast<U32>(length),resume,top};
        pc=dest;
        return true;
    }
    bool set_sp(I64 pos) {
        if (pos>frames[level-1].top || pos< -65536) return false;
        auto &rsp=regs[4];
        if (pos>rsp.offset[0])
            std::erase_if(locals,[pos](const auto &slot){return slot.offset<pos;});
        rsp.offset[0]=pos;
        return true;
    }
    bool write(I64 at,unsigned width,Value v) {
        if (at<regs[4].offset[0] || !width) return false;
        if (watch && watch->at && at<*watch->at+8 && *watch->at<at+width) {
            watch->hit=true;
            return false;
        }
        if (at+width>frames[level-1].top) {
            if (!caller_frame || at+width>INT32_MAX) return false;
            // Nested calls can address homes or locals in an enclosing
            // frame. No write may straddle any saved return address.
            for (unsigned i=0;i<level;++i)
                if (at<frames[i].top+8 && frames[i].top<at+width) {
                    if (watch && watch->at) watch->hit=true;
                    return false;
                }
            if (at>=8) {
                if (modified.size()>=24) return false;
                modified.push_back({at,at+width});
            }
        }
        std::erase_if(locals,[&](const auto &slot){return slot.offset<at+width && slot.offset+slot.size>at;});
        if (width<=8 && v.base!=Base::Unknown) {
            if (locals.size()>=24) return false;
            locals.push_back({at,width,v});
        }
        return true;
    }
    // Consume only physical effects. The positive proof has already
    // failed. An opaque near call may return, a tail jump may not.
    bool skip_unknown(const Image &image,MicroOp op,I64 sp) {
        const auto &ins=*op.ins;
        const auto cat=ins.meta.category;
        auto killed=op.gprs().written&0xffffu;
        if (cat==ZYDIS_CATEGORY_CALL && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR && ins.operand_width==64) {
            if (!set_sp(sp)) return false;
            killed=(image.sysv_abi() ? sysv64_abi : win64_abi).volatile_gpr;
            locals.clear();
        } else {
            if (instruction_flow(ins,image.pe.subsystem)!=Flow::Next || (killed&(1u<<4)) ||
                cat==ZYDIS_CATEGORY_INTERRUPT || cat==ZYDIS_CATEGORY_SYSTEM || cat==ZYDIS_CATEGORY_SYSCALL)
                return false;
            if (op.memory().writes) {
                for (const auto &v:op.operands) {
                    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || !(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) ||
                        v.mem.type==ZYDIS_MEMOP_TYPE_AGEN || v.mem.index!=ZYDIS_REGISTER_NONE ||
                        ins.address_width!=64 || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS)
                        continue;
                    const auto id=index(v.mem.base);
                    if (id<16 && regs[id].base==Base::Stack &&
                        !write(regs[id].offset[0]+v.mem.disp.value,(v.size+7)/8,{})) return false;
                }
                locals.clear();
            }
        }
        for (;killed;killed&=killed-1) regs[std::countr_zero(killed)]={};
        packed.clear();
        flags=comparison=UINT32_MAX;
        return true;
    }
    Value read(I64 at,unsigned width=8) const {
        if (at<regs[4].offset[0]) return {};
        for (const auto &[slot,size,v]:locals) if (slot==at && width<=size) return v;
        if (at>=8 && at<=INT32_MAX && !changed(at,width)) return {Base::Argument,4,0,static_cast<U64>(at-8)};
        return {};
    }
    Value address(const Image &image,U32 ip,const Instruction &ins,const Operand &v) const {
        if (ins.address_width!=64 || v.type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            v.mem.index!=ZYDIS_REGISTER_NONE) return {};
        if (auto rva=static_address(image,ip,ins,v)) return number(image.pe.image_base+*rva);
        auto base=index(v.mem.base);
        if (base>=16 || (ins.mnemonic!=ZYDIS_MNEMONIC_LEA && !indexed_pointer(ins,v))) return {};
        return plus(regs[base],v.mem.disp.value);
    }
    Value source(const Image &image,U32 ip,const Instruction &ins,const Operand &v) const {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return number(v.imm.value.u);
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && index(v.reg.value)<16 && !high(v.reg.value))
            return regs[index(v.reg.value)];
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.size!=64 || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return {};
        auto a=address(image,ip,ins,v);
        if (a.base==Base::Stack) return read(a.offset[0]);
        if (a.base==Base::Unknown || a.depth+1>=a.offset.size()) return {};
        ++a.depth;
        return a;
    }
};

std::optional<U64> scalar(const Value &v,unsigned width,const ScalarInput &input) {
    if (!width || width>64 || v.depth) return {};
    if (v.base==Base::Literal) return v.literal&mask(width);
    if (v.base==Base::Input || v.base==Base::Argument) {
        if (auto n=input(v,width)) return (*n+v.offset[0])&mask(width);
    }
    return {};
}
bool near_target(const Image &image,U32 next,const Instruction &ins,U32 &target) {
    if (ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR || !ins.raw.imm[0].is_relative) return false;
    const auto dest=I64(next)+ins.raw.imm[0].value.s;
    if (dest<0 || dest>=image.pe.image_size) return false;
    target=static_cast<U32>(dest);
    return true;
}
} // namespace

// Fallback for helpers which cannot be expressed as one pointer-producing
// instruction. Keep all arms until return. An unknown arm, unbalanced frame,
// indirect tail or exhausted budget invalidates the entire summary.
static bool pointer_paths(const Image &image,FilePointers &slots,U32 start,TransferTargets &out,
                          PointerReturns &result,const ScalarInput &input,bool callback,const StoreQuery *store,
                          SlotWatch *watch=nullptr,const ContinuedCall *continuation=nullptr) {
    using Step=TransferStep;
    TransferFrontier<Path> work;
    auto &p=work.active;
    p.watch=watch;
    if (!p.enter(image,start,0,0)) return false;
    for (unsigned i=0;i<16;++i) p.regs[i]={i==4 ? Base::Stack : Base::Input,i};
    if (store && store->stack) {
        if (store->receiver!=4 || store->displacement<0 || store->displacement>INT32_MAX-16) return false;
        p.caller_frame=true;
        for (unsigned i=0;i<16;++i) {
            auto offset=(*store->stack)[i];
            if (i!=4 && offset!=INT64_MIN) {
                // The caller's RSP is one return address above our entry.
                if (offset<0 || offset>INT32_MAX-8) p.regs[i]={};
                else p.regs[i]=plus(p.regs[4],offset+8);
            }
        }
    }
    // Preserve a missing scalar as a selector only while following the
    // first dispatch for this specific caller. A narrowed pointer must
    // never be mistaken for the full incoming pointer.
    auto narrow=[&](Value v,unsigned width) -> Value {
        if (width==64) return v;
        if (auto n=scalar(v,width,input)) return number(*n);
        if (!callback || v.depth || (v.base!=Base::Input && v.base!=Base::Argument && v.base!=Base::Index))
            return {};
        if (width<v.input_bits) v.input_bits=static_cast<std::uint8_t>(width);
        if (width<v.wrap_bits) v.wrap_bits=static_cast<std::uint8_t>(width);
        v.base=Base::Index;
        return v;
    };
    unsigned forks=0;
    auto absolute=[&](Value v) {
        if (v.base==Base::Input && store->alias>=0 && v.reg==unsigned(store->alias))
            v.reg=static_cast<unsigned>(store->receiver);
        if (v.base==Base::Input || v.base==Base::Argument)
            if (const auto address=scalar(v,64,input)) return number(*address);
        return v;
    };
    auto record_write=[&](Value address,Value value,unsigned width) {
        if (store->observed_write && store->receiver<0) {
            const auto known=absolute(address);
            const auto watched=image.pe.image_base+store->slot;
            if (known.base==Base::Literal && !known.depth &&
                (known.literal-watched<8 || watched-known.literal<width)) *store->observed_write=true;
        }
        p.writes.push_back({address,value,width});
    };
    // No match leaves the entry memory intact. An unknown value means a
    // possible alias or partial write, and must invalidate the old value.
    auto recent=[&](const Value &target) -> std::optional<Value> {
        if (target.depth || target.base==Base::Unknown) return Value{};
        for (auto it=p.writes.rbegin();it!=p.writes.rend();++it) {
            const auto address=absolute(it->address);
            if (address.depth || address.base!=target.base) return Value{};
            if (address.base==Base::Input && address.reg!=target.reg) return Value{};
            if (address.base==Base::Argument && address.literal!=target.literal) return Value{};
            const auto addr=address.base==Base::Literal ? address.literal : U64(address.offset[0]);
            const auto field=target.base==Base::Literal ? target.literal : U64(target.offset[0]);
            // Modular distances also handle negative field offsets.
            if (addr-field>=8 && field-addr>=it->width) continue;
            if (addr!=field || it->width!=8) return Value{};
            return it->value;
        }
        return std::nullopt;
    };
    // Resolve only the selected slot. An index proved by this caller is
    // sufficient even when the callee has no range check of its own.
    auto source=[&](U32 at,const Instruction &ins,const Operand &v)->Value {
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY) return p.source(image,at,ins,v);
        if (ins.address_width!=64 || v.mem.segment==ZYDIS_REGISTER_FS || v.mem.segment==ZYDIS_REGISTER_GS ||
            v.mem.type!=ZYDIS_MEMOP_TYPE_MEM) return {};
        const auto base=index(v.mem.base);
        if (v.mem.index==ZYDIS_REGISTER_NONE) {
            if (store && !p.writes.empty() && (base>=16 || p.regs[base].base!=Base::Stack)) {
                if (v.size!=64) return {};
                if (auto value=recent(absolute(p.address(image,at,ins,v)))) return *value;
            }
            if (v.size<64 && base<16 && p.regs[base].base==Base::Stack)
                return narrow(p.read(p.regs[base].offset[0]+v.mem.disp.value,v.size/8),v.size);
            if (callback && !forks && p.level==1 && p.frames[0].begin==start && base<16 &&
                (ins.mnemonic==ZYDIS_MNEMONIC_MOV || ins.mnemonic==ZYDIS_MNEMONIC_MOVZX) &&
                (v.size==8 || v.size==16 || v.size==32)) {
                const auto &object=p.regs[base];
                const auto off=object.offset[0]+v.mem.disp.value;
                if (object.base==Base::Input && !object.depth && off>=0 && off<=(1<<20) &&
                    (object.reg==1 || object.reg==2 || object.reg==8 || object.reg==9)) {
                    Value index{Base::Index,object.reg,0,static_cast<U64>(off)};
                    index.member=true;
                    return narrow(index,v.size);
                }
            }
            return p.source(image,at,ins,v);
        }
        const auto idx=index(v.mem.index);
        if (base>=16 || idx>=16 || (v.size!=8 && v.size!=16 && v.size!=32 && v.size!=64)) return {};
        const auto ptr=scalar(p.regs[base],64,input);
        const auto subscript=scalar(p.regs[idx],64,input);
        if (callback && !subscript && ptr && !forks && p.level==1 && p.frames[0].begin==start &&
            ins.mnemonic==ZYDIS_MNEMONIC_MOVSXD && v.size==32 && v.mem.scale==4 && !v.mem.disp.value &&
            !result.relative && base!=idx && ins.operand_width==64) {
            auto selector=p.regs[idx];
            const auto rva=image.from_va(*ptr);
            if (rva && *rva && !selector.depth && (selector.base==Base::Index ||
                selector.base==Base::Input || selector.base==Base::Argument)) {
                result.relative=*rva;
                selector.base=Base::Relative;
                return selector;
            }
        }
        if (!ptr || !subscript) return {};
        const auto loc=image.from_va(*ptr+*subscript*v.mem.scale+v.mem.disp.value);
        if (!loc) return {};
        Value result;
        if (v.size==64) {
            const auto target=slots.mapped(*loc);
            if (!target) return {};
            result=number(image.pe.image_base+*target);
        } else {
            if (!slots.fixed_word(*loc,v.size/8)) return {};
            const auto *data=image.at(*loc).data();
            result=number(v.size==32 ? load_word<U32>(data) :
                          v.size==16 ? load_word<std::uint16_t>(data) : *data);
        }
        result.selected=true;
        return result;
    };
    auto split=[&](unsigned cc) {
        const auto yes=p.flags&conditions::condition_set(cc);
        const auto no=p.flags&~yes;
        if (yes && no) {
            ++forks;
            auto &other=work.schedule(p);
            other.flags=no;
            if (forks==1 && p.comparison!=UINT32_MAX) {
                p.choice={p.comparison,cc&15};
                other.choice={p.comparison,(cc&15)^1};
            }
        }
        if (yes) p.flags=yes;
        return yes!=0;
    };
    auto save=[&](Value v) {
        v.choice=p.choice;
        if (v.base==Base::Unknown || v.base==Base::Stack) return false;
        const auto end=result.values.begin()+result.count;
        if (std::find(result.values.begin(),end,v)!=end) return true;
        if (result.count==result.values.size()) return false;
        result.values[result.count++]=v;
        return true;
    };
    auto untouched=[&] {
        if (!result.optional) result.passthrough=p.choice;
        else if (result.passthrough!=p.choice) result.passthrough={};
        result.optional=true;
        return true;
    };
    auto stored_value=[&] {
        // Compare locations at the return point, after register copies,
        // restores and any pointer adjustments made inside the helper.
        if (p.caller_frame) {
            // An unknown non-frame store could alias the requested field.
            // Absolute image data is disjoint from the active stack.
            for (const auto &w:p.writes)
                if (w.address.base!=Base::Literal || !image.from_va(w.address.literal)) return false;
            const auto slot=store->displacement+8;
            if (p.changed(slot,8)) return save(p.read(slot));
            return untouched();
        }
        Value target;
        if (store->receiver<0) target=number(image.pe.image_base+store->slot);
        else {
            if (store->receiver>=16) return false;
            target=plus(p.regs[store->receiver],store->displacement);
            if (target.base==Base::Unknown || target.base==Base::Stack || target.depth) return false;
        }
        target=absolute(target);
        if (target.base==Base::Literal) {
            const auto rva=image.from_va(target.literal);
            if (!rva || !slots.writable(*rva)) return false;
        }
        if (auto value=recent(target)) return save(*value);
        if (store->receiver>=0 && p.regs[store->receiver]!=Value{Base::Input,unsigned(store->receiver)})
            return false;
        return untouched();
    };
    auto step=[&](U32 at,Frame frame,const Instruction &ins,const Operand *ops)->Step {
        p.pc+=ins.length;
        const auto m=ins.mnemonic;
        const auto cat=ins.meta.category;
        if (watch && store && store->observed_field && ins.address_width==64) {
            for (const auto &dst:std::span(ops,ins.operand_count)) {
                if (dst.type!=ZYDIS_OPERAND_TYPE_MEMORY || dst.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
                    !(dst.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE) || dst.mem.index!=ZYDIS_REGISTER_NONE ||
                    dst.mem.segment==ZYDIS_REGISTER_FS || dst.mem.segment==ZYDIS_REGISTER_GS) continue;
                const auto base=index(dst.mem.base);
                if (base>=p.regs.size()) continue;
                const auto address=plus(p.regs[base],dst.mem.disp.value);
                if (address.base!=Base::Input || address.depth) continue;
                const auto alias=(*store->observed_field)[address.reg];
                if (alias==INT64_MIN) continue;
                const auto offset=U64(alias)+U64(address.offset[0]);
                if (offset>=8 && U64(0)-offset>=(dst.size+7u)/8) continue;
                watch->hit=true;
                return Step::Reject;
            }
        }
        if (ins.cpu_flags && (ins.cpu_flags->modified|ins.cpu_flags->set_0|ins.cpu_flags->set_1|ins.cpu_flags->undefined))
            p.comparison=UINT32_MAX;
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) return Step::Advance;
        auto &sp=p.regs[4].offset[0];
        if (m==ZYDIS_MNEMONIC_RET) {
            if (ins.operand_width!=64 || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                ins.operand_count_visible || sp!=frame.top) return Step::Reject;
            if (--p.level) {
                if (!p.set_sp(sp+8)) return Step::Reject;
                p.pc=frame.resume;
                return Step::Advance;
            }
            if (store) {
                if (!stored_value()) return Step::Reject;
            } else if (callback) result.optional=true;
            else if (!save(p.regs[0])) return Step::Reject;
            return !work.empty() || store || result.count ? Step::Done : Step::Reject;
        }
        if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) {
            U32 dest;
            if (!near_target(image,p.pc,ins,dest)) {
                if (!callback || cat==ZYDIS_CATEGORY_COND_BR || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
                    ins.operand_count_visible!=1 || ops[0].size!=64 || ins.raw.imm[0].is_relative) return Step::Reject;
                if (continuation && at==continuation->site) {
                    if (cat!=ZYDIS_CATEGORY_CALL || p.level!=1 || p.passed_callback) return Step::Reject;
                    // The audited callees all return with the same stack
                    // pointer and leave memory intact. Keep only registers
                    // physically unchanged by every possible target.
                    for (unsigned reg=0;reg<p.regs.size();++reg)
                        if (reg!=4 && !(continuation->kept&(1u<<reg))) p.regs[reg]={};
                    p.flags=p.comparison=UINT32_MAX;
                    p.packed.clear();
                    p.passed_callback=true;
                    return Step::Advance;
                }
                if ((continuation && !p.passed_callback) || (result.site!=UINT32_MAX && result.site!=at))
                    return Step::Reject;
                // Stop as soon as this walk has a callback expression.
                auto v=source(at,ins,ops[0]);
                if (const auto slot=static_address(image,at,ins,ops[0]);slot && *slot) {
                    const auto &guards=image.guard_slots();
                    if (*slot==guards.dispatch && *slot!=guards.check) v=p.regs[0];
                }
                if (v.base==Base::Arm && !v.depth && result.relative && !forks &&
                    p.level==1 && frame.begin==start && !result.count && !result.optional) {
                    result.site=at;
                    result.values[0]=v;
                    return Step::Done;
                }
                const bool global=v.base==Base::Literal && v.depth>0;
                if ((v.base!=Base::Input && v.base!=Base::Argument && !v.selected && !global) || !save(v)) return Step::Reject;
                const unsigned data=image.sysv_abi() ? 7 : 1,table=image.sysv_abi() ? 6 : 2;
                const auto &receiver=p.regs[data];
                const bool pair=receiver==Value{Base::Input,data} && v.base==Base::Input && v.reg==table &&
                    v.depth==1 && !v.offset[1] && v.input_bits==64 && v.wrap_bits==64;
                result.receiver_pair=pair && (result.site==UINT32_MAX || result.receiver_pair);
                result.site=at;
                return Step::Done;
            }
            if (cat==ZYDIS_CATEGORY_CALL) {
                if (ins.operand_width!=64 || !p.set_sp(sp-8) || !p.enter(image,dest,p.pc,sp)) return Step::Reject;
                return Step::Advance;
            }
            if (cat==ZYDIS_CATEGORY_COND_BR) {
                if (!conditions::flag_branch(ins)) return Step::Reject;
                if (!split(ins.opcode)) return Step::Advance;
                if (forks>12) return Step::Reject;
                if (dest<frame.begin || dest>=frame.end) return Step::Reject;
            } else if (dest<frame.begin || dest>=frame.end) {
                if (sp!=frame.top) return Step::Reject;
                --p.level;
                if (!p.enter(image,dest,frame.resume,frame.top)) return Step::Reject;
                return Step::Advance;
            }
            p.pc=dest;
            return Step::Advance;
        }
        if (!ins.operand_count_visible) return Step::Reject;
        const auto &a=ops[0];
        const auto dst=a.type==ZYDIS_OPERAND_TYPE_REGISTER ? index(a.reg.value) : 16u;
        if (m==ZYDIS_MNEMONIC_PUSH || m==ZYDIS_MNEMONIC_POP) {
            if (ins.operand_width!=64 || dst==4) return Step::Reject;
            if (m==ZYDIS_MNEMONIC_PUSH) {
                const auto value=source(at,ins,a);
                if (!p.set_sp(sp-8) || !p.write(sp,8,value)) return Step::Reject;
            } else {
                if (dst>=16) return Step::Reject;
                p.regs[dst]=p.read(sp);
                if (!p.set_sp(sp+8)) return Step::Reject;
            }
            return Step::Advance;
        }
        if ((a.size==64 || a.size==128) && callback_lane(ins,0)) {
            // Preserve identity only for full qword copies. Evaluate both
            // sources before mutating an aliased destination (unpack).
            Path::Pair pair{};
            for (unsigned n=0;n<a.size/64;++n) {
                auto part=callback_lane(ins,n);
                if (!part) continue;
                auto operand=lane_operand(ops,*part);
                if (operand.size<64*(part->lane+1) || operand.size>128) return Step::Reject;
                if (operand.type==ZYDIS_OPERAND_TYPE_REGISTER &&
                    ZydisRegisterGetClass(operand.reg.value)==ZYDIS_REGCLASS_XMM) {
                    pair[n]=p.lane(operand.reg.value,part->lane);
                } else if (operand.type==ZYDIS_OPERAND_TYPE_MEMORY && operand.mem.index==ZYDIS_REGISTER_NONE) {
                    operand.size=64;
                    operand.mem.disp.value+=8*part->lane;
                    pair[n]=source(at,ins,operand);
                } else if (operand.type==ZYDIS_OPERAND_TYPE_REGISTER && !part->lane && operand.size==64 &&
                           index(operand.reg.value)<16) pair[n]=source(at,ins,operand);
                else return Step::Reject;
            }
            if (a.type==ZYDIS_OPERAND_TYPE_MEMORY) {
                if (ins.address_width!=64 || a.mem.index!=ZYDIS_REGISTER_NONE ||
                    a.mem.segment==ZYDIS_REGISTER_GS || a.mem.segment==ZYDIS_REGISTER_FS) return Step::Reject;
                auto memory=a;
                memory.size=64;
                auto addr=p.address(image,at,ins,memory);
                if (addr.base==Base::Unknown || addr.depth) return Step::Reject;
                for (unsigned n=0;n<a.size/64;++n) {
                    if (addr.base==Base::Stack) {
                        if (!p.write(addr.offset[0]+8*n,8,pair[n])) return Step::Reject;
                    } else {
                        if (!store || p.writes.size()>=16) return Step::Reject;
                        record_write(plus(addr,8*n),pair[n],8);
                    }
                }
            } else if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && ZydisRegisterGetClass(a.reg.value)==ZYDIS_REGCLASS_XMM)
                p.assign(a.reg.value,pair);
            else if (dst<16 && dst!=4 && a.size==64) p.regs[dst]=pair[0];
            else return Step::Reject;
            return Step::Advance;
        }
        if (ins.operand_count_visible!=2 || !a.size) return Step::Reject;
        const auto &b=ops[1];
        if (a.type==ZYDIS_OPERAND_TYPE_MEMORY && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) {
            // Discard unrelated SIMD saves, invalidating every overlapping
            // spill. Restrict stores to the active frame and to plain moves.
            const bool vector=m==ZYDIS_MNEMONIC_MOVDQA || m==ZYDIS_MNEMONIC_MOVDQU ||
                m==ZYDIS_MNEMONIC_MOVAPS || m==ZYDIS_MNEMONIC_MOVUPS ||
                m==ZYDIS_MNEMONIC_VMOVDQA || m==ZYDIS_MNEMONIC_VMOVDQU ||
                m==ZYDIS_MNEMONIC_VMOVAPS || m==ZYDIS_MNEMONIC_VMOVUPS;
            const auto base=index(a.mem.base);
            if ((!vector && m!=ZYDIS_MNEMONIC_MOV) || ins.address_width!=64 || a.mem.index!=ZYDIS_REGISTER_NONE ||
                a.mem.segment==ZYDIS_REGISTER_FS || a.mem.segment==ZYDIS_REGISTER_GS || (a.size&7)) return Step::Reject;
            const auto value=vector ? Value{} : source(at,ins,b);
            if (base<16 && p.regs[base].base==Base::Stack) {
                if (!p.write(p.regs[base].offset[0]+a.mem.disp.value,a.size/8,value)) return Step::Reject;
            } else {
                if (!store || p.writes.size()>=16) return Step::Reject;
                Value address;
                if (const auto slot=static_address(image,at,ins,a)) address=number(image.pe.image_base+*slot);
                else if (base<16) address=plus(p.regs[base],a.mem.disp.value);
                if (address.base==Base::Unknown || address.depth) return Step::Reject;
                record_write(address,value,a.size/8u);
            }
            return Step::Advance;
        }
        if (a.size>64) return Step::Reject;
        if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) {
            p.comparison=at;
            const auto lhs=source(at,ins,a),rhs=source(at,ins,b);
            auto x=scalar(lhs,a.size,input),y=scalar(rhs,a.size,input);
            p.flags=branch::operand_states(m,a.size,x,y,lhs==rhs && lhs.base!=Base::Unknown);
            return Step::Advance;
        }
        if (dst>=16 || a.size<32) return Step::Reject;
        Value v;
        if (m==ZYDIS_MNEMONIC_MOV || cat==ZYDIS_CATEGORY_CMOV || m==ZYDIS_MNEMONIC_MOVZX) {
            v=narrow(source(at,ins,b),m==ZYDIS_MNEMONIC_MOVZX ? b.size : a.size);
            if (cat==ZYDIS_CATEGORY_CMOV) {
                if (ins.opcode_map!=ZYDIS_OPCODE_MAP_0F || dst==4) return Step::Reject;
                // Both outcomes zero-extend a 32-bit CMOV. Fork from
                // that narrowed state, then replace only the taken value.
                p.regs[dst]=narrow(p.regs[dst],a.size);
                if (p.regs[dst]==v || !split(ins.opcode)) return Step::Advance;
                if (forks>12) return Step::Reject;
            }
        } else if ((m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVSX) &&
                   (b.size==8 || b.size==16 || b.size==32)) {
            const auto raw=source(at,ins,b);
            if (raw.base==Base::Relative && !raw.depth && a.size==64 && b.size==32 &&
                b.type==ZYDIS_OPERAND_TYPE_MEMORY && b.mem.index!=ZYDIS_REGISTER_NONE) v=raw;
            else if (const auto n=scalar(raw,b.size,input)) {
                const auto sign=U64{1}<<(b.size-1);
                v=number(((*n^sign)-sign)&mask(a.size));
                v.selected=raw.selected;
            }
        } else if (callback && dst!=4 && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) &&
                   b.type==ZYDIS_OPERAND_TYPE_MEMORY) {
            // A member-function adapter can adjust the receiver using a
            // separate word. This loses the receiver, not the function slot.
            v={};
            p.flags=UINT32_MAX;
        } else if (m==ZYDIS_MNEMONIC_ADD && b.type==ZYDIS_OPERAND_TYPE_REGISTER && dst!=4) {
            const auto rhs=source(at,ins,b);
            const auto x=scalar(p.regs[dst],a.size,input),y=scalar(rhs,a.size,input);
            if (a.size==64 && result.relative && p.regs[dst].base==Base::Relative && !p.regs[dst].depth &&
                rhs.base==Base::Literal && y && *y==image.pe.image_base+result.relative) {
                v=p.regs[dst];
                v.base=Base::Arm;
            } else if (x && y) {
                v=number((*x+*y)&mask(a.size));
                v.selected=p.regs[dst].selected || rhs.selected;
            }
            p.flags=branch::operand_states(m,a.size,x,y);
        } else if (m==ZYDIS_MNEMONIC_LEA) {
            v=narrow(p.address(image,at,ins,b),a.size);
            if (v.base==Base::Index && v.wrap_bits<a.size && b.mem.disp.value) {
                // Adding a displacement to a zero-extended value uses
                // the LEA width, not the width of the original load.
                if (v.offset[0]==b.mem.disp.value) v.wrap_bits=static_cast<std::uint8_t>(a.size);
                else v={};
            }
        } else if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB) &&
                   b.type==ZYDIS_OPERAND_TYPE_REGISTER && a.reg.value==b.reg.value) {
            v=number(0);
            p.flags=known_flags(a.size,0,0,true);
        } else if ((m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR) && dst!=4) {
            const auto x=scalar(p.regs[dst],a.size,input),y=scalar(source(at,ins,b),a.size,input);
            p.flags=branch::operand_states(m,a.size,x,y);
            if (x && y)
                v=number(m==ZYDIS_MNEMONIC_XOR ? *x^*y : m==ZYDIS_MNEMONIC_AND ? *x&*y : *x|*y);
        } else if ((m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB) && b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto delta=I64(static_cast<std::int32_t>(b.imm.value.u));
            const auto &old=p.regs[dst];
            if (old.base==Base::Index && !old.offset[0] && old.wrap_bits<a.size) {
                v=plus(old,m==ZYDIS_MNEMONIC_ADD ? delta : -delta);
                v.wrap_bits=static_cast<std::uint8_t>(a.size);
            } else if (old.base!=Base::Index || old.wrap_bits>=a.size)
                v=narrow(plus(old,m==ZYDIS_MNEMONIC_ADD ? delta : -delta),a.size);
            const auto x=old.base==Base::Literal && !old.depth ? std::optional{old.literal} : std::nullopt;
            p.flags=branch::operand_states(m,a.size,x,b.imm.value.u);
        } else return Step::Reject;
        if (dst==4) {
            if (v.base!=Base::Stack || !p.set_sp(v.offset[0])) return Step::Reject;
        } else p.regs[dst]=v;
        return Step::Advance;
    };
    const auto locate=[&](const Path &state) -> std::optional<TransferSite> {
        if (watch) {
            if (!watch->work) return {};
            --watch->work;
        }
        out.depends_on(state.pc);
        const auto &frame=state.frames[state.level-1];
        return TransferSite{state.pc,frame.begin,frame.end};
    };
    // After losing a proof, a saved-slot query may still find a
    // contradicting write. No such path can establish a value or an edge.
    return work.run<PointerReturns::instructions>(image,nullptr,locate,[&](U32 at,const TransferDecode::Data *row) {
        if (row && ((!watch && !continuation) || (image.readonly_section(at,row->ins.length,true) &&
                                                 image.loader_unchanged(at,row->ins.length)))) {
            const auto level=p.level;
            const auto sp=p.regs[4].offset[0];
            const auto outcome=step(at,p.frames[level-1],row->ins,row->ops);
            if (outcome!=Step::Reject || !watch || watch->hit) return outcome;
            out.complete=false;
            if (p.level==level && p.pc==at+row->ins.length &&
                p.skip_unknown(image,{&row->ins,{row->ops,row->ins.operand_count}},sp)) return Step::Advance;
        }
        if (!watch || watch->hit || work.empty()) return Step::Reject;
        out.complete=false;
        return Step::Done;
    });
}

bool pointer_returns(const Image &image,FilePointers &slots,U32 ip,const Instruction &call,TransferTargets &out,
                     PointerReturns &result,const ScalarInput &input,bool callback,const StoreQuery *store) {
    U32 start;
    return near_target(image,ip+call.length,call,start) && call.operand_width==64 &&
           pointer_paths(image,slots,start,out,result,input,callback,store);
}

bool callback_after(const Image &image,FilePointers &slots,U32 ip,const Instruction &call,
                    U32 first_dispatch,std::span<const U32> targets,TransferTargets &out,
                    PointerReturns &result,const ScalarInput &input) {
    U32 start;
    if (targets.empty() || targets.size()>PointerReturns::preview_targets ||
        !near_target(image,ip+call.length,call,start) || call.operand_width!=64 || image.go_code(start)) return false;
    Instruction first;
    if (!intel_decoder().read(image.at(first_dispatch,true),first,nullptr) || first.mnemonic!=ZYDIS_MNEMONIC_CALL)
        return false;
    if (const auto owner=image.runtime_piece(start);owner && (owner->entry!=start || owner->handler ||
        (image.is_elf() && elf_eh_frame(image,start,owner->end)))) return false;
    AbiBudget work{static_cast<unsigned>(targets.size())*DirectLeafCache::max_work};
    ContinuedCall continuation{first_dispatch,UINT32_MAX};
    for (const auto target:targets) {
        continuation.kept&=readonly_leaf_untouched(image,target,work);
        if (!(continuation.kept&0xffffu)) return false;
    }
    return pointer_paths(image,slots,start,out,result,input,true,nullptr,nullptr,&continuation) &&
           out.complete && result.count && !result.relative;
}

static std::optional<U64> unknown_input(const Value &,unsigned) {return {};}

bool observed_member_write(const Image &image,FilePointers &slots,U32 ip,
                           const std::array<I64,16> &aliases,unsigned &work) {
    Instruction call;
    U32 start;
    if (!work || !intel_decoder().read(image.at(ip,true),call,nullptr) ||
        call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.operand_width!=64 ||
        !near_target(image,ip+call.length,call,start)) return false;
    const StoreQuery field{.observed_field=&aliases};
    SlotWatch watch{work,std::nullopt};
    PointerReturns writes;
    TransferTargets trace;
    pointer_paths(image,slots,start,trace,writes,unknown_input,false,&field,&watch);
    return watch.hit;
}

bool TransferPaths::follow_saved_slot(const Image &image,U32 ip,const Instruction &call,
                                      unsigned offset,unsigned &work,bool &conditional) const {
    if (!work || image.sysv_abi() || offset<win64_abi.shadow || image.go_code(ip) ||
        call.mnemonic!=ZYDIS_MNEMONIC_CALL || call.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        call.operand_width!=64 || !image.readonly_section(ip,call.length,true) ||
        !image.loader_unchanged(ip,call.length)) return false;
    if (!call.raw.imm[0].is_relative && win64_private_call_mask(image,ip,work)) return true;
    TransferTargets trace;
    bool escaped=false;
    const auto offsets=stack_inputs(image,ip,trace,&work,&escaped);
    if (call.raw.imm[0].is_relative) {
        U32 start;
        if (!near_target(image,ip+call.length,call,start) || image.go_code(start)) return false;
        const StoreQuery slot{0,4,offset,-1,&offsets};
        PointerReturns writes;
        FilePointers slots(image);
        SlotWatch watch{work,I64(offset)+8};
        if (pointer_paths(image,slots,start,trace,writes,unknown_input,false,&slot,&watch) &&
            trace.complete && writes.optional && !writes.count) return true;
        if (watch.hit || writes.count) return false;
    }
    // Opaque helpers can still have aliases. Keep only a labelled
    // alternative, and abandon even that if a frame address was passed.
    if (!work || escaped) return false;
    for (unsigned r=0;r<offsets.size();++r)
        if (r!=4 && offsets[r]!=INT64_MIN) return false;
    conditional=true;
    return true;
}

bool callback_inputs(const Image &image,FilePointers &slots,U32 entry,U32 site,PointerReturns &result) {
    TransferTargets trace;
    if (!pointer_paths(image,slots,entry,trace,result,unknown_input,true,nullptr) || !trace.complete ||
        result.site!=site || !result.count || result.relative) return false;
    return std::all_of(result.values.begin(),result.values.begin()+result.count,[](const Value &v){
        return !v.selected && (v.base==Base::Input || v.base==Base::Argument);
    });
}
} // namespace dfa::native::xref
