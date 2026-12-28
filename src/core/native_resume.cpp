#include "native_resume.hpp"
#include "native_decode.hpp"
#include "native_conditions.hpp"
#include "native_dispatch_targets.hpp"
#include "native_function.hpp"
#include "native_xref_indirect.hpp"
#include "native_noreturn.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <map>

namespace dfa::native {
namespace {
using Word=std::uint32_t;
using Wide=std::uint64_t;
constexpr auto missing=UINT32_MAX;
constexpr Wide mask(unsigned n) { return n>=64 ? UINT64_MAX : (Wide{1}<<n)-1; }
constexpr unsigned defined(unsigned width) { return width==32 ? 64 : width; }
bool high_byte(ZydisRegister r) { return r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH; }
int reg(const ZydisDecodedOperand &v) {
    return v.type==ZYDIS_OPERAND_TYPE_REGISTER && !high_byte(v.reg.value) ? gpr_number(v.reg.value) : -1;
}

// Keep full pointer identity separate from a known low-order scalar.
// A write into CL can define a byte store but never an address in RCX.
struct Location {
    int root=-1;
    std::int64_t offset=0;
    bool operator==(const Location &) const=default;
    bool valid() const { return root>=0; }
    bool frame() const { return root==4; }
    Location plus(std::int64_t delta) const {
        if (!valid() || delta<INT32_MIN || delta>INT32_MAX) return {};
        const auto sum=offset+delta;
        return sum>=INT32_MIN && sum<=INT32_MAX ? Location{root,sum} : Location{};
    }
};
struct Value {
    enum Kind : std::uint8_t { Unknown, Address, Member, Number, ImageBase, Offset, Target, Result } kind=Unknown;
    std::uint8_t bits=0,member_bits=0;
    Location location;
    Wide number=0;
    bool operator==(const Value &) const=default;
    static Value pointer(Location p) {
        return p.valid() ? Value{Address,64,0,p} : Value{};
    }
    static Value literal(Wide n,unsigned width) {
        return {Number,static_cast<std::uint8_t>(defined(width)),0,{},n&mask(width)};
    }
    static Value member(Location p,unsigned width,unsigned result) {
        return {Member,static_cast<std::uint8_t>(defined(result)),static_cast<std::uint8_t>(width),p};
    }
    Location address() const { return kind==Address ? location : Location{}; }
    bool known(unsigned width) const { return kind==Number && bits>=width; }
    Value read(unsigned width,unsigned result) const {
        if (known(width)) return literal(number&mask(width),result);
        if ((kind==Address || kind==ImageBase || kind==Offset || kind==Target) && width==64 && result==64)
            return *this;
        if (kind==Result && width<=bits && result==width)
            return {Result,static_cast<std::uint8_t>(width),member_bits,{},number};
        if (kind==Member && width>=member_bits && width<=bits && result>=member_bits)
            return member(location,member_bits,result);
        return {};
    }
};

struct Frame {
    std::array<Value,16> regs{};
    struct Spill {
        std::int64_t offset=0;
        Value value;
        bool operator==(const Spill &) const=default;
    };
    std::array<Spill,6> saved{};
    Word flags=UINT32_MAX;
    Location recent;
    Value content;
    Word written=missing;
    Value state;
    bool operator==(const Frame &) const=default;

    Location address(const ZydisDecodedOperand &v) const {
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS) ||
            v.mem.index!=ZYDIS_REGISTER_NONE) return {};
        const auto base=gpr_number(v.mem.base);
        if (base<0 || ZydisRegisterGetClass(v.mem.base)!=ZYDIS_REGCLASS_GPR64) return {};
        return regs[base].address().plus(v.mem.disp.value);
    }
    Value read(const ZydisDecodedOperand &v,unsigned width,Location slot,unsigned field_width) const {
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return Value::literal(v.imm.value.u,width);
        if (const auto id=reg(v);id>=0) return regs[id].read(v.size,width);
        const auto p=address(v);
        if (p.valid() && !p.frame() && v.size<=32 && v.size<=width) {
            if (p==slot && v.size<=field_width && state.known(v.size)) return state.read(v.size,width);
            if (p==recent && content.known(v.size)) return content.read(v.size,width);
            return Value::member(p,v.size,width);
        }
        if (p.frame() && v.size==64 && width==64)
            for (const auto &slot:saved)
                if (slot.offset==p.offset && slot.value.kind!=Value::Unknown) return slot.value;
        return {};
    }
    void spill(Location p,unsigned bytes,Value v) {
        for (auto &slot:saved)
            if (slot.offset<p.offset+bytes && p.offset<slot.offset+8) slot={};
        if (bytes!=8 || v.kind==Value::Unknown) return;
        for (auto &slot:saved) if (slot.value.kind==Value::Unknown) {
            slot={p.offset,v};
            break;
        }
    }
    void clear_state() { written=missing; state={}; recent={}; content={}; }
    void call(bool sysv) {
        flags=UINT32_MAX;
        for (int i=0;i<16;++i) {
            const auto r=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+i);
            if (regs[i].kind==Value::Result || (i!=4 && !nonvolatile_gpr(r,sysv))) regs[i]={};
        }
        // Copies of the latest integer result can share a sign test.
        // Clear that identity even in saved registers across another call.
        regs[0]={Value::Result,64};
        const auto sp=regs[4].address();
        for (auto &slot:saved)
            if (slot.value.kind==Value::Result || !sp.frame() || slot.offset<sp.offset+(sysv ? 0 : 32)) slot={};
        // A callee may change the object. Only later stores can witness
        // a value present at the next normal return.
        clear_state();
    }
};

struct Step {
    ZydisMnemonic op;
    ZydisInstructionCategory category;
    ZydisDecodedOperand a{},b{};
    Word next,target=missing,condition=0;
    ZyanU32 changed=0;
    std::uint8_t address_width=0;
    std::uint16_t killed=0;
    bool stops=false,other_store=false;
};
struct Row {
    struct Call { Word site,target; };
    struct Write { Word ip,value; Location other; Value content; };
    struct Nested { Word ip; Location member; unsigned bits; };
    std::vector<Nested> nested;
    std::vector<Call> calls;
    std::vector<Write> writes;
    std::vector<Word> jumps;
    bool returned=false,unknown=false,trapped=false,incomplete=false;
};

class ResumeWalk {
    const Image &image;
    const ResumeSite site;
    NoReturnCalls exits;
    Frame entry;
    Location slot;
    unsigned width=0;
    std::map<Word,Step> steps;
    unsigned budget;
    bool conflict=false,prior_dispatch=false;
    Word first_test=0;
    // Only for the normal-flow summary. A compiler-generated frame
    // whose last operation is a call followed by a breakpoint has no
    // ordinary path to RET. A debugger or an exception handler may resume
    // execution, so never use this shortcut to justify global references.
    std::map<Word,bool> blocked;
    bool ends_in_trap(Word ip) {
        if (ip==missing || image.sysv_abi()) return false;
        auto [it,fresh]=blocked.try_emplace(ip,false);
        if (!fresh) return it->second;
        const auto part=image.runtime_piece(ip);
        if (!part || part->begin!=ip || part->entry!=ip || part->handler_data ||
            part->entry_end!=part->end || part->end-ip>160 || part->end-ip<6) return false;
        const auto n=part->end-ip;
        const auto code=image.at(ip,true);
        if (code.size()<n || code[n-1]!=0xcc || code[n-6]!=0xe8 ||
            !image.readonly_section(ip,n,true) || !image.contiguous_code(ip,n)) return false;
        const auto frame=image.fixed_stack_allocation(part->end-1);
        if (frame) {
            if (frame->begin!=ip || frame->end!=part->end || !frame->bytes) return false;
        } else {
            const auto saved=checked_pointer_frame(image,ip,part->end);
            if (!saved || !saved->bytes) return false;
        }
        for (Word off=0;off<n-1;) {
            ZydisDecodedInstruction ins;
            if (!intel_decoder().read(code.subspan(off,n-1-off),ins,nullptr) || !ins.length) return false;
            const auto cat=ins.meta.category;
            if (off+ins.length==n-1) {
                if (cat!=ZYDIS_CATEGORY_CALL || ins.length!=5 || !ins.raw.imm[0].is_relative) return false;
                it->second=true;
                return true;
            }
            if (cat==ZYDIS_CATEGORY_CALL || cat==ZYDIS_CATEGORY_COND_BR || cat==ZYDIS_CATEGORY_UNCOND_BR ||
                cat==ZYDIS_CATEGORY_RET || cat==ZYDIS_CATEGORY_INTERRUPT || terminal_instruction(ins,image.pe.subsystem))
                return false;
            off+=ins.length;
        }
        return false;
    }
    const Step *at(Word ip) {
        if (ip<site.function.first || ip>=site.function.second) return nullptr;
        auto it=steps.lower_bound(ip);
        if (it!=steps.end() && it->first==ip) return &it->second;
        if (steps.size()>=8192) return nullptr;
        ZydisDecodedInstruction ins;
        ZydisDecodedOperand args[ZYDIS_MAX_OPERAND_COUNT];
        if (!intel_decoder().read_data(image.at(ip,true),ins,args) || !ins.length ||
            ins.length>site.function.second-ip) return nullptr;
        if ((it!=steps.begin() && std::prev(it)->second.next>ip) ||
            (it!=steps.end() && ip+ins.length>it->first)) {
            conflict=true;
            return nullptr;
        }
        auto &s=steps.try_emplace(it,ip)->second;
        s.op=ins.mnemonic;
        s.category=ins.meta.category;
        s.next=ip+ins.length;
        s.address_width=ins.address_width;
        if (ins.cpu_flags) {
            const auto &f=*ins.cpu_flags;
            s.changed=f.modified|f.set_0|f.set_1|f.undefined;
        }
        if (xref::conditions::flag_branch(ins) ||
            (ins.opcode_map==ZYDIS_OPCODE_MAP_0F &&
             (s.category==ZYDIS_CATEGORY_CMOV || s.category==ZYDIS_CATEGORY_SETCC)))
            s.condition=xref::conditions::condition_set(ins.opcode);
        if (ins.operand_count_visible) s.a=args[0];
        if (ins.operand_count_visible>1) s.b=args[1];
        if (ins.raw.imm[0].is_relative) {
            const auto addr=std::int64_t(s.next)+ins.raw.imm[0].value.s;
            if (addr>=0 && addr<image.pe.image_size) s.target=static_cast<Word>(addr);
        }
        s.stops=terminal_instruction(ins,image.pe.subsystem) || s.category==ZYDIS_CATEGORY_INTERRUPT;
        if (s.category==ZYDIS_CATEGORY_CALL)
            s.stops=exits.stops(ip,s.target==missing ? std::nullopt : std::optional{s.target});
        for (unsigned i=0;i<ins.operand_count;++i) {
            const auto &v=args[i];
            if (!(v.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (v.type==ZYDIS_OPERAND_TYPE_REGISTER) {
                if (const auto id=gpr_number(v.reg.value);id>=0) s.killed|=1u<<id;
            } else if (v.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                       (i || !ins.operand_count_visible || ins.address_width!=64)) s.other_store=true;
        }
        return &s;
    }
    Value compute(const Step &s,const Frame &f,int dest,bool alternative) const {
        const auto bits=s.a.size;
        const auto &old=f.regs[dest];
        const auto prior=old.read(bits,bits);
        const auto v=f.read(s.b,bits,slot,width);
        const auto m=s.op;
        if (m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX) return v;
        if (m==ZYDIS_MNEMONIC_LEA) {
            if (s.b.type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
            // LEA often doubles or scales a materialized condition.
            // Numerical address arithmetic may narrow, object aliases may not.
            const auto &mem=s.b.mem;
            const auto w=std::min<unsigned>(bits,s.address_width);
            auto number=[&](ZydisRegister r) -> std::optional<Wide> {
                if (r==ZYDIS_REGISTER_NONE) return 0;
                const auto id=gpr_number(r);
                if (id<0 || !f.regs[id].known(w)) return {};
                return f.regs[id].number;
            };
            if (const auto base=number(mem.base);base && w)
                if (const auto index=number(mem.index))
                    return Value::literal((*base+*index*mem.scale+mem.disp.value)&mask(w),bits);
            if (bits!=64) return {};
            if (s.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                s.b.mem.base==ZYDIS_REGISTER_RIP && s.b.mem.index==ZYDIS_REGISTER_NONE) {
                const auto rva=std::int64_t(s.next)+s.b.mem.disp.value;
                if (rva>=0 && rva<image.pe.image_size)
                    return {Value::ImageBase,64,0,{},static_cast<Wide>(rva)};
            }
            return Value::pointer(f.address(s.b));
        }
        // An inner dispatcher can consume a member initialized in the
        // outer arm. Admit only the exact read from an immutable region
        // followed by addition of the same base.
        if (m==ZYDIS_MNEMONIC_MOVSXD && bits==64 && s.b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
            s.b.size==32 && s.b.mem.scale==4 && !s.b.mem.disp.value &&
            (s.b.mem.segment==ZYDIS_REGISTER_DS || s.b.mem.segment==ZYDIS_REGISTER_SS) &&
            ZydisRegisterGetClass(s.b.mem.base)==ZYDIS_REGCLASS_GPR64 &&
            ZydisRegisterGetClass(s.b.mem.index)==ZYDIS_REGCLASS_GPR64 &&
            gpr_number(s.b.mem.base)>=0 && gpr_number(s.b.mem.index)>=0) {
            const auto &base=f.regs[gpr_number(s.b.mem.base)];
            const auto &index=f.regs[gpr_number(s.b.mem.index)];
            if (base.kind==Value::ImageBase && index.kind==Value::Member && index.bits==64 &&
                index.location.root==slot.root && index.location!=slot)
                return {Value::Offset,64,index.member_bits,index.location,base.number};
            if (base.kind==Value::ImageBase && index.known(64) && index.number<256) {
                const auto addr=base.number+4*index.number;
                const auto pos=static_cast<Word>(addr);
                if (addr<image.pe.image_size && image.readonly_section(pos,4) &&
                    image.loader_unchanged(pos,4) && image.at(pos).size()>=4) {
                    std::int32_t delta;
                    std::memcpy(&delta,image.at(pos).data(),4);
                    const auto target=std::int64_t(base.number)+delta;
                    if (target>=site.function.first && target<site.function.second)
                        return {Value::Offset,64,0,{-1,std::int64_t(base.number)},static_cast<Wide>(target)};
                }
            }
            return {};
        }
        if (m==ZYDIS_MNEMONIC_ADD && bits==64) {
            const auto &offset=old.kind==Value::Offset ? old : v;
            const auto &base=old.kind==Value::Offset ? v : old;
            if (offset.kind==Value::Offset && base.kind==Value::ImageBase) {
                if (offset.member_bits && offset.number==base.number)
                    return {Value::Target,64,offset.member_bits,offset.location,base.number};
                if (!offset.member_bits && offset.location.offset==std::int64_t(base.number))
                    return {Value::Target,64,0,{},offset.number};
            }
        }
        if (s.category==ZYDIS_CATEGORY_CMOV) return alternative ? prior : v;
        if (s.category==ZYDIS_CATEGORY_SETCC) return Value::literal(alternative,bits);
        if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_XOR) && reg(s.b)==dest)
            return Value::literal(0,bits);
        if (m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC) {
            const int sign=m==ZYDIS_MNEMONIC_DEC ? -1 : 1;
            if (bits==64 && old.kind==Value::Address) return Value::pointer(old.address().plus(sign));
            if (old.known(bits)) return Value::literal(old.number+sign,bits);
        }
        if (!v.known(bits)) return {};
        if (m==ZYDIS_MNEMONIC_SHR && s.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const auto shift=v.number&(bits==64 ? 63 : 31);
            if (old.known(bits)) return Value::literal(prior.number>>shift,bits);
            if (shift+1==bits) {
                const bool bit=prior.kind==Value::Result && prior.member_bits==bits ? prior.number!=0 : alternative;
                return Value::literal(bit,bits);
            }
            return {};
        }
        if (bits==64 && old.kind==Value::Address && (m==ZYDIS_MNEMONIC_ADD || m==ZYDIS_MNEMONIC_SUB)) {
            const auto delta=static_cast<std::int64_t>(m==ZYDIS_MNEMONIC_ADD ? v.number : 0-v.number);
            return Value::pointer(old.address().plus(delta));
        }
        if (!old.known(bits)) return {};
        switch (m) {
        case ZYDIS_MNEMONIC_ADD: return Value::literal(prior.number+v.number,bits);
        case ZYDIS_MNEMONIC_SUB: return Value::literal(prior.number-v.number,bits);
        case ZYDIS_MNEMONIC_AND: return Value::literal(prior.number&v.number,bits);
        case ZYDIS_MNEMONIC_OR:  return Value::literal(prior.number|v.number,bits);
        case ZYDIS_MNEMONIC_XOR: return Value::literal(prior.number^v.number,bits);
        case ZYDIS_MNEMONIC_SHL: return Value::literal(prior.number<<(v.number&(bits==64 ? 63 : 31)),bits);
        default: return {};
        }
    }
    static bool two_results(const Step &s,const Frame &f) {
        const auto dst=reg(s.a);
        if (dst<0) return false;
        if (s.category==ZYDIS_CATEGORY_SETCC || s.category==ZYDIS_CATEGORY_CMOV) return true;
        return s.op==ZYDIS_MNEMONIC_SHR && s.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE &&
            s.b.imm.value.u+1==s.a.size && !f.regs[dst].known(s.a.size) &&
            !(f.regs[dst].kind==Value::Result && f.regs[dst].member_bits==s.a.size);
    }
    void store(Frame &f,const Step &s,Word ip) const {
        const auto address=f.address(s.a);
        const unsigned bytes=(s.a.size+7)/8;
        const auto data=s.op==ZYDIS_MNEMONIC_MOV ? f.read(s.b,s.a.size,slot,width) : Value{};
        if (address.frame()) {
            f.spill(address,bytes,data);
            return;
        }
        if (!width) {
            // A value loaded before a possibly aliasing write can no
            // longer establish the member read by the dispatcher.
            auto invalidate=[&](Value &v) {
                if (v.kind!=Value::Member) return;
                const auto p=v.location;
                if (address.root!=p.root || (p.offset<address.offset+bytes &&
                    address.offset<p.offset+v.member_bits/8)) v={};
            };
            for (auto &v:f.regs) invalidate(v);
            for (auto &cell:f.saved) invalidate(cell.value);
        }
        if (!address.valid()) {
            f.saved={};
            f.clear_state();
            return;
        }
        if (width && address.root!=slot.root) {
            f.clear_state(); // different arguments can alias
            return;
        }
        const auto delta=slot.offset-address.offset;
        const auto other=f.recent;
        if (other.valid() && (address.root!=other.root ||
            (other.offset<address.offset+bytes && address.offset<other.offset+f.content.bits/8))) {
            f.recent={};
            f.content={};
        }
        if (!width || delta>=bytes || delta<=-std::int64_t(width/8)) {
            // A nested machine can share the same allocation. Keep the
            // last independently written scalar through disjoint stores,
            // including the final write of the outer selector itself.
            if (data.known(s.a.size) && s.a.size && s.a.size<=32) {
                f.recent=address;
                f.content=data;
                f.content.bits=static_cast<std::uint8_t>(s.a.size);
            }
            return;
        }
        f.written=ip;
        f.state={};
        if (delta>=0 && s.a.size<=64 && 8*delta+width<=s.a.size && data.known(s.a.size))
            f.state=Value::literal(data.number>>(8*delta),width);
    }
    void apply(Frame &f,const Step &s,Word ip,bool alternative=false) const {
        if (s.category==ZYDIS_CATEGORY_CALL) {
            f.call(image.sysv_abi());
            return;
        }
        if (s.op==ZYDIS_MNEMONIC_PUSH || s.op==ZYDIS_MNEMONIC_POP) {
            auto sp=f.regs[4].address();
            const auto dest=reg(s.a);
            if (!sp.frame() || s.a.size==16) {
                f.saved={};
                f.regs[4]={};
                if (s.op==ZYDIS_MNEMONIC_POP && dest>=0) f.regs[dest]={};
                return;
            }
            if (s.op==ZYDIS_MNEMONIC_PUSH) {
                sp=sp.plus(-8);
                f.spill(sp,8,f.read(s.a,64,slot,width));
            } else {
                Value saved;
                for (auto &cell:f.saved) if (cell.offset==sp.offset) {saved=cell.value;cell={};}
                if (dest>=0) f.regs[dest]=saved;
                else {f.saved={};f.clear_state();}
                sp=dest==4 ? Location{} : sp.plus(8);
            }
            f.regs[4]=Value::pointer(sp);
            return;
        }
        if (s.changed) {
            using namespace xref::conditions;
            f.flags=forget(f.flags,s.changed);
            const auto bits=s.a.size;
            if (bits==8 || bits==16 || bits==32 || bits==64) {
                const auto a=f.read(s.a,bits,slot,width), b=f.read(s.b,bits,slot,width);
                if (a.known(bits) && b.known(bits) && (s.op==ZYDIS_MNEMONIC_TEST || s.op==ZYDIS_MNEMONIC_CMP))
                    f.flags=known_flags(bits,a.number,b.number,s.op==ZYDIS_MNEMONIC_TEST);
                else {
                    const bool same=reg(s.a)>=0 && reg(s.a)==reg(s.b);
                    f.flags=binary_states(f.flags,s.op,bits,s.b,same);
                    if (a.kind==Value::Result && a.member_bits==bits &&
                        ((s.op==ZYDIS_MNEMONIC_TEST && same) ||
                         (s.op==ZYDIS_MNEMONIC_CMP && b.known(bits) && !b.number)))
                        f.flags&=a.number ? sf&~zf : ~sf;
                }
            }
        }
        const auto dest=reg(s.a);
        const bool assign=dest>=0 && (s.killed&(1u<<dest));
        const auto value=assign ? compute(s,f,dest,alternative) : Value{};
        if (assign && s.op==ZYDIS_MNEMONIC_SHR && f.regs[dest].kind==Value::Result &&
            s.b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && s.b.imm.value.u+1==s.a.size &&
            value.known(s.a.size)) {
            // SHR and a later TEST of a saved copy observe the same sign.
            auto bind=[&](Value &v) {
                if (v.kind!=Value::Result || v.bits<s.a.size) return;
                v.member_bits=static_cast<std::uint8_t>(s.a.size);
                v.number=value.number;
            };
            for (auto &v:f.regs) bind(v);
            for (auto &cell:f.saved) bind(cell.value);
        }
        if (s.other_store) {f.saved={};f.clear_state();}
        else if (s.a.type==ZYDIS_OPERAND_TYPE_MEMORY && (s.a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) store(f,s,ip);
        for (unsigned bits=s.killed;bits;bits&=bits-1) f.regs[std::countr_zero(bits)]={};
        if (assign) f.regs[dest]=value;
    }

public:
    ResumeWalk(const Image &input,ResumeSite dispatch,unsigned limit)
        : image(input),site(dispatch),exits(input),budget(limit) {}
    void initialize() {
        entry={};
        width=0;
        slot={};
        for (unsigned i=0;i<16;++i) {
            const bool argument=image.sysv_abi() ? (i==1 || i==2 || (i>=6 && i<=9)) :
                                                 (i==1 || i==2 || i==8 || i==9);
            if (argument || i==4) entry.regs[i]=Value::pointer({static_cast<int>(i),0});
        }
    }
    bool prepare_from(Word begin) {
        if (site.index>=16 || site.load>site.jump || site.jump>=site.function.second ||
            begin<site.function.first || site.load<begin || site.jump-begin>4096) return false;
        initialize();
        // Only a single ordinary prologue can establish the object alias.
        // A register describing the jump is not its source after the load.
        if (begin!=site.function.first) {
            const auto *read=at(begin);
            if (!read || read->b.type!=ZYDIS_OPERAND_TYPE_MEMORY) return false;
            const auto base=gpr_number(read->b.mem.base);
            if (base<0 || base==4 || base==5) return false;
            entry.regs={};
            entry.regs[base]=Value::pointer({base,0});
            entry.regs[4]=Value::pointer({4,0});
        }
        for (auto ip=begin;ip<=site.jump;) {
            const auto *s=at(ip);
            if (!s || s->stops) return false;
            if (ip==site.load) {
                const auto &v=entry.regs[site.index];
                if (v.kind!=Value::Member || v.bits!=64 || (v.member_bits!=8 && v.member_bits!=16 && v.member_bits!=32))
                    return false;
                slot=v.location;
                width=v.member_bits;
                // While preparing, the load acts as a marker until a
                // clobber reaches the source field or one of its aliases.
                entry.written=ip;
            }
            if (ip==site.jump) {
                if (!width || entry.written!=site.load || s->category!=ZYDIS_CATEGORY_UNCOND_BR) return false;
                entry.clear_state();
                return true;
            }
            if (s->category==ZYDIS_CATEGORY_UNCOND_BR) {
                prior_dispatch=ip<site.anchor && s->target==missing;
                return false;
            }
            if (s->category==ZYDIS_CATEGORY_CALL || (s->other_store && s->op!=ZYDIS_MNEMONIC_PUSH) ||
                two_results(*s,entry)) return false;
            if (s->category==ZYDIS_CATEGORY_COND_BR && s->target<=site.jump) return false;
            apply(entry,*s,ip);
            ip=s->next;
        }
        return false;
    }
    // Some optimizers replace a small table with equality branches.
    // Discover only explicit values, leaving the fallback path unnamed.
    // Replay from the first comparison so prior flags and earlier failed
    // tests are applied to every selected state.
    bool prepare_tests(std::vector<Word> &values,std::vector<Word> &targets) {
        initialize();
        auto ip=site.function.first;
        for (unsigned i=0;i<64 && values.size()<32;++i) {
            const auto *s=at(ip);
            if (!s || s->stops) break;
            const auto n=s->a.size;
            const bool compare=s->op==ZYDIS_MNEMONIC_CMP && s->b.type==ZYDIS_OPERAND_TYPE_IMMEDIATE;
            const bool zero=s->op==ZYDIS_MNEMONIC_TEST && reg(s->a)>=0 && reg(s->a)==reg(s->b);
            if ((compare || zero) && (n==8 || n==16 || n==32 || n==64)) {
                const auto a=entry.read(s->a,n,slot,width);
                const auto *branch=at(s->next);
                if (a.kind!=Value::Member || !branch ||
                    (branch->op!=ZYDIS_MNEMONIC_JZ && branch->op!=ZYDIS_MNEMONIC_JNZ) ||
                    branch->target<=s->next || branch->target>=site.function.second) break;
                const auto value=zero ? 0 : s->b.imm.value.u&mask(n);
                if (value>UINT16_MAX || value>mask(a.member_bits) ||
                    std::ranges::find(values,value)!=values.end()) break;
                if (values.empty()) {
                    slot=a.location;
                    width=a.member_bits;
                    first_test=ip;
                } else if (a.location!=slot || a.member_bits!=width) break;
                const bool equal=branch->op==ZYDIS_MNEMONIC_JZ;
                values.push_back(static_cast<Word>(value));
                targets.push_back(equal ? branch->target : branch->next);
                ip=equal ? branch->next : branch->target;
                continue;
            }
            if (!values.empty() || s->category==ZYDIS_CATEGORY_CALL ||
                s->category==ZYDIS_CATEGORY_COND_BR || s->category==ZYDIS_CATEGORY_UNCOND_BR ||
                (s->other_store && s->op!=ZYDIS_MNEMONIC_PUSH) || two_results(*s,entry)) break;
            apply(entry,*s,ip);
            ip=s->next;
        }
        return values.size()>=2 && !conflict;
    }
    bool prepare() {
        return prepare_from(site.function.first) || (prior_dispatch && prepare_from(site.anchor));
    }
    bool overlaps() const { return conflict; }
    bool valid_entries(std::span<const Word> targets) {
        for (auto ip:targets) if (!at(ip)) return false;
        return true;
    }
    static std::string field(Location p,unsigned bits) {
        const auto base=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR64,static_cast<ZyanU8>(p.root));
        auto text="u"+std::to_string(bits)+"["+ZydisRegisterGetString(base);
        if (p.offset) text+=(p.offset>0 ? "+0x" : "-0x")+hex_rva(p.offset>0 ? p.offset : -p.offset);
        return text+"]";
    }
    std::string selector() const { return field(slot,width); }
    Row trace(Word start,Word index,bool proof=false,const Row::Write *retained=nullptr) {
        Row result;
        struct Point { Word ip; Frame context; };
        std::vector<Point> pending;
        std::map<Word,std::vector<Frame>> visited;
        unsigned queued=0;
        auto enqueue=[&](Word ip,const Frame &f) {
            if (ip<site.function.first || ip>=site.function.second) {
                result.incomplete=true;
                return;
            }
            auto &seen=visited[ip];
            if (std::find(seen.begin(),seen.end(),f)!=seen.end()) return;
            if (seen.size()>=64 || queued>=2048) {
                result.incomplete=true;
                return;
            }
            ++queued;
            seen.push_back(f);
            pending.push_back({ip,f});
        };
        auto initial=entry;
        // The physical arm is conditional on this selector. A repeated
        // test within it must not create paths for a different value.
        initial.state=Value::literal(index,width);
        if (retained) {
            initial.recent=retained->other;
            initial.content=retained->content;
        }
        auto bind=[&](Value &v) {
            if (v.kind==Value::Member && v.location==slot && v.member_bits==width)
                v=Value::literal(index,v.bits);
        };
        for (auto &v:initial.regs) bind(v);
        for (auto &cell:initial.saved) bind(cell.value);
        enqueue(first_test ? first_test : start,initial);
        unsigned left=8192;
        while (!pending.empty() && left && budget && !conflict) {
            auto [ip,f]=pending.back();
            pending.pop_back();
            while (left && budget) {
                --left;
                --budget;
                if (first_test ? ip<first_test : ip<=site.jump) { result.incomplete=true;break; }
                const auto *s=at(ip);
                if (!s) {result.incomplete=true;break;}
                if (s->category==ZYDIS_CATEGORY_RET) {
                    if (f.written==missing) result.returned=true;
                    else if (!f.state.known(width)) result.unknown=true;
                    else {
                        const auto value=static_cast<Word>(f.state.number);
                        if (std::ranges::none_of(result.writes,[&](const auto &x){
                                return x.ip==f.written && x.value==value &&
                                       (proof || (x.other==f.recent && x.content==f.content));}))
                            result.writes.push_back({f.written,value,f.recent,f.content});
                    }
                    break;
                }
                if (!proof && s->category==ZYDIS_CATEGORY_CALL &&
                    std::ranges::none_of(result.calls,[&](auto x){return x.site==ip;}))
                    result.calls.push_back({ip,s->target});
                if (s->stops || (!proof && s->category==ZYDIS_CATEGORY_CALL && ends_in_trap(s->target))) {
                    result.trapped=true;
                    break;
                }
                if (s->category==ZYDIS_CATEGORY_UNCOND_BR || s->category==ZYDIS_CATEGORY_COND_BR) {
                    const auto r=reg(s->a);
                    auto target=s->target;
                    if (target==missing && r>=0 && f.regs[r].kind==Value::Target) {
                        const auto &value=f.regs[r];
                        if (!value.member_bits) target=static_cast<Word>(value.number);
                        else if (!proof && result.nested.size()<16)
                            result.nested.push_back({ip,value.location,value.member_bits});
                    }
                    if (target==missing) {
                        if (std::ranges::find(result.jumps,ip)==result.jumps.end()) result.jumps.push_back(ip);
                    } else if (!s->condition) enqueue(target,f);
                    else {
                        const auto possible=f.flags;
                        f.flags&=s->condition;
                        if (f.flags) enqueue(target,f);
                        f.flags=possible&~s->condition;
                        if (!f.flags) break;
                    }
                    if (s->category==ZYDIS_CATEGORY_UNCOND_BR) break;
                }
                if (two_results(*s,f)) {
                    // CMOV takes its alternate when false, SETcc when true.
                    const auto alternate=s->category==ZYDIS_CATEGORY_CMOV ? ~s->condition : s->condition;
                    if (!s->condition || (f.flags&alternate)) {
                        auto other=f;
                        if (s->condition) other.flags&=alternate;
                        apply(other,*s,ip,true);
                        enqueue(s->next,other);
                    }
                    if (s->condition) f.flags&=~alternate;
                    if (!f.flags) break;
                }
                apply(f,*s,ip);
                ip=s->next;
            }
        }
        result.incomplete|=!left || !budget || conflict;
        return result;
    }
};
} // namespace

bool corroborate_resume_labels(const Image &image,ResumeSite site,std::span<const Word> targets,
                               std::span<const Word> fallthrough) {
    if (targets.empty() || fallthrough.empty() || targets.size()>256 || image.go_code(site.jump)) return false;
    ResumeWalk walk(image,site,8192);
    if (!walk.prepare()) return false;
    // A state cannot justify its own discovery. Start at the independent
    // first arm and require a write of each physical index at normal exit.
    const auto root=walk.trace(targets.front(),0,true);
    if (walk.overlaps() || root.incomplete) return false;
    return std::ranges::all_of(fallthrough,[&](const auto ip) {
        return std::ranges::any_of(root.writes,[&](auto w) {
            return w.value<targets.size() && targets[w.value]==ip;
        });
    });
}

namespace {
// Share only exact subsets of calls, never suffixes of the code itself.
// A row can refer to a later one, so the representation is acyclic even
// when the underlying state machine contains loops.
struct CallSet {
    std::vector<Wide> order,sorted;
    explicit CallSet(const Row &row) {
        for (auto [ip,target]:row.calls)
            order.push_back(target==missing ? (Wide{1}<<32)|ip : target);
        sorted=order;
        std::sort(sorted.begin(),sorted.end());
        const auto last=std::unique(sorted.begin(),sorted.end());
        if (last!=sorted.end()) {
            sorted.erase(last,sorted.end());
            std::vector<bool> seen(sorted.size());
            std::erase_if(order,[&](auto id) {
                const auto index=std::lower_bound(sorted.begin(),sorted.end(),id)-sorted.begin();
                if (seen[index]) return true;
                seen[index]=true;
                return false;
            });
        }
    }
    std::size_t shared(std::span<const CallSet> sets,std::size_t current) const {
        auto best=sets.size();
        // For a short list, spelling out the names is cheaper to read.
        if (sorted.size()<5) return best;
        std::size_t count=2;
        for (auto j=current+1;j<sets.size();++j) {
            const auto &other=sets[j].sorted;
            if (other.size()<=count || other.size()>=sorted.size() ||
                !std::includes(sorted.begin(),sorted.end(),other.begin(),other.end())) continue;
            count=other.size();
            best=j;
            if (count+1==sorted.size()) break;
        }
        return best;
    }
};
std::string callee_name(const Image &image,Word ip) {
    auto name=image.display_name(ip,40);
    if (name.empty()) name=import_thunk_name(image,ip,true);
    if (name.empty() || name.size()>48 || name.find_first_of("\r\n")!=name.npos) return "+0x"+hex_rva(ip);
    return name;
}

std::string describe_calls(const Image &image,std::span<const CallSet> sets,std::size_t current,
                           std::map<Word,std::string> &names,std::span<const Word> values,unsigned characters) {
    const auto &calls=sets[current];
    const auto shared=calls.shared(sets,current);
    const auto common=shared<sets.size() ? std::span<const Wide>(sets[shared].sorted) : std::span<const Wide>{};
    std::string text;
    std::size_t left=calls.order.size()-common.size();
    for (const auto id:calls.order) {
        if (std::binary_search(common.begin(),common.end(),id)) continue;
        if (text.size()>=characters) {
            text+=" +"+std::to_string(left)+" more";
            break;
        }
        if (!text.empty()) text+=',';
        --left;
        const auto ip=static_cast<Word>(id);
        if (id>UINT32_MAX) {
            text+="call@+0x"+hex_rva(ip);
            continue;
        }
        auto [it,fresh]=names.try_emplace(ip);
        if (fresh) it->second=callee_name(image,ip);
        text+=it->second;
    }
    if (!common.empty())
        text+=" +calls["+std::to_string(values.empty() ? static_cast<Word>(shared) : values[shared])+"]";
    return text;
}

std::string number_list(std::vector<Word> values) {
    std::sort(values.begin(),values.end());
    values.erase(std::unique(values.begin(),values.end()),values.end());
    std::string out;
    for (unsigned i=0;i<values.size();++i) {
        if (!out.empty()) out+=',';
        if (out.size()>64) {
            out+="...";
            break;
        }
        const auto first=values[i];
        while (i+1<values.size() && values[i+1]==values[i]+1) ++i;
        out+=std::to_string(first);
        if (values[i]!=first) {
            out+=values[i]==first+1 ? "," : "..";
            out+=std::to_string(values[i]);
        }
    }
    return out;
}

std::string write_values(const Row &row) {
    std::vector<Word> values;
    for (const auto &w:row.writes) values.push_back(w.value);
    auto out=number_list(std::move(values));
    if (row.unknown) out+=out.empty() ? "?" : ",?";
    return out;
}

struct Recovered {
    Word start,jump;
    bool prefix=true,overview=false;
    std::string selector;
    std::vector<Word> targets,values;
    Word value(Word i) const { return values.empty() ? i : values[i]; }
    bool distinct(Word i,Word selected) const {
        if (values.empty()) return selected<targets.size() && targets[selected]!=targets[i];
        const auto found=std::ranges::find(values,selected);
        return found!=values.end() && targets[found-values.begin()]!=targets[i];
    }
    std::vector<Row> rows;
    std::vector<std::string> retained;
};

std::optional<Recovered> recover_table(const Image &image,FlowRange range,const FlowListing &code,
                                        unsigned budget=131072) {
    if (code.overlapping || code.apx || code.resume || !range.end || code.ops.empty()) return {};
    const auto first=std::find_if(code.ops.begin(),code.ops.end(),[](const auto &op) {
        return op.stops() || op.flow==Flow::Call;
    });
    if (first==code.ops.end() || first->ip<=range.start || first->ip-range.start>4096 ||
        image.go_code(range.start)) return {};
    const auto jump=first->flow==Flow::IndirectJump ? first->ip : 0u;
    const auto after=jump+first->length;
    ResumeSite site{{range.start,*range.end},jump,0,16};
    Recovered result{range.start,jump};
    auto &targets=result.targets;
    if (!jump) {
        if (!std::any_of(code.ops.begin(),first,[](const auto &op){return op.flow==Flow::Conditional;}))
            return {};
        result.prefix=false;
    } else if (const auto it=code.conditional_tables.find(jump);it!=code.conditional_tables.end()) {
        const auto &table=it->second;
        const auto &p=table.preview;
        if (table.function!=site.function || table.conditional_base || !table.base ||
            p.count<2 || p.count>xref::relative_preview || p.remapped>=0 || p.bias ||
            !p.index_load || p.selector<0 || p.selector>=16) return {};
        site.load=p.index_load;
        site.index=p.selector;
        xref::FilePointers pointers(image);
        for (Word i=0;i<p.count;++i) {
            if (!p.candidate(i)) return {};
            const auto target=xref::conditional_target(image,pointers,site.function,table.base,code.ops,i);
            if (!target || *target<after) return {};
            targets.push_back(*target);
        }
    } else if (const auto it=code.switches.find(jump);it!=code.switches.end()) {
        const auto &table=it->second;
        if (table.remap_load || !table.table_load || table.subscript>=16 ||
            table.roots_only || table.possible() || table.targets.size()<2 ||
            table.targets.size()>xref::relative_preview) return {};
        site.load=table.table_load;
        site.index=table.subscript;
        result.prefix=table.prefix;
        targets=table.targets;
        for (auto ip:targets) if (ip<after || ip>=*range.end) return {};
    } else return {};

    ResumeWalk walk(image,site,budget);
    if (jump) {
        if (!walk.prepare()) return {};
        result.overview=result.prefix && std::all_of(code.ops.begin(),first,
            [](const auto &op){return op.flow==Flow::Next;});
    } else {
        if (!walk.prepare_tests(result.values,targets)) return {};
        for (auto ip:targets)
            if (!std::ranges::binary_search(code.ops,ip,{},&FlowInstruction::ip)) return {};
    }
    if (!walk.valid_entries(targets)) return {};
    result.selector=walk.selector();
    bool corroborated=false;
    auto &retained=result.retained;
    retained.resize(targets.size());
    auto &rows=result.rows;
    rows.reserve(targets.size());
    for (Word i=0;i<targets.size();++i) {
        auto &row=rows.emplace_back(walk.trace(targets[i],result.value(i)));
        if (walk.overlaps()) return {};
        if (row.incomplete) result.overview=false;
        for (const auto &w:row.writes) {
            if (result.distinct(i,w.value)) corroborated=true;
            if (w.value>=targets.size()) result.overview=false;
        }
    }
    if (!corroborated) return {};
    // Re-enter an inline inner dispatch only when an independent return
    // wrote both state fields. This is a conditional view, never a new
    // edge. Do not make a second assumption from a speculative run.
    std::vector<std::pair<Word,Row>> expanded;
    for (Word i=0;i<rows.size();++i) {
        const auto &row=rows[i];
        if (row.nested.empty() || row.jumps.size()!=1 || row.incomplete) continue;
        const auto &want=row.nested.front();
        const Row::Write *seed=nullptr;
        bool multiple=false;
        for (Word j=0;j<rows.size();++j) {
            if (j==i || rows[j].incomplete) continue;
            for (const auto &w:rows[j].writes) {
                if (w.value!=result.value(i) || w.other!=want.member || !w.content.known(want.bits)) continue;
                if (!seed) seed=&w;
                else if ((seed->content.number^w.content.number)&mask(want.bits)) multiple=true;
            }
        }
        if (!seed || multiple) continue;
        auto revised=walk.trace(targets[i],result.value(i),false,seed);
        if (walk.overlaps()) return {};
        if (revised.incomplete || !revised.jumps.empty() ||
            (revised.writes.empty() && revised.calls.empty())) continue;
        retained[i]=" if "+ResumeWalk::field(want.member,want.bits)+"="+
            std::to_string(seed->content.number&mask(want.bits));
        expanded.emplace_back(i,std::move(revised));
    }
    for (auto &[i,row]:expanded) rows[i]=std::move(row);
    for (auto &row:rows)
        std::sort(row.calls.begin(),row.calls.end(),[](const auto &a,const auto &b){return a.site<b.site;});
    return result;
}

bool has_dispatch(std::span<const std::uint8_t> bytes);
bool nested_candidate(std::span<const std::uint8_t> bytes) {
    if (has_dispatch(bytes)) return true;
    if (bytes.size()>4096) return false;
    // A negative probe only. Confirm each comparison using decoded
    // instructions before following either arm.
    unsigned tests=0;
    for (unsigned i=0;i<std::min<std::size_t>(bytes.size(),128);++i) {
        if (bytes[i]==0x74 || bytes[i]==0x75 ||
            (i && bytes[i-1]==0x0f && (bytes[i]==0x84 || bytes[i]==0x85)))
            if (++tests==2) return true;
    }
    return false;
}

// Keep calls inside a nested poll separate from direct calls. The child
// can be in any of its states. Only include calls from arms with a normal
// return, and never borrow that child's writes for the parent selector.
bool add_nested_calls(const Image &image,FlowSession &flow,const Recovered &outer,
                      std::map<Word,std::string> &names) {
    unsigned probes=0,walks=0;
    bool added=false;
    for (const auto &row:outer.rows) {
        if (row.writes.empty() && !row.returned && !row.unknown) continue;
        for (auto [ip,target]:row.calls) {
            if (target==missing || target==outer.start || names.contains(target)) continue;
            if (++probes>64 || walks==4) return added;
            auto &label=names.try_emplace(target,callee_name(image,target)).first->second;
            const auto entry=image.function_home(target);
            if (!entry || entry->first!=target || entry->second-target>65536) continue;
            const auto bytes=image.at(target,true);
            if (!nested_candidate(bytes.first(std::min<std::size_t>(entry->second-target,bytes.size())))) continue;
            ++walks;
            const FlowRange range{target,entry->second};
            const auto *listing=flow.body_listing(range,true);
            if (!listing) continue;
            const auto child=recover_table(image,range,*listing,32768);
            if (!child) continue;
            std::vector<Word> ids;
            std::string calls;
            bool abbreviated=false;
            for (const auto &arm:child->rows) {
                if (arm.incomplete || !arm.jumps.empty()) abbreviated=true;
                if (arm.writes.empty() && !arm.returned && !arm.unknown) continue;
                for (const auto &sub:arm.calls) {
                    if (sub.target==missing) {abbreviated=true;continue;}
                    if (std::ranges::find(ids,sub.target)!=ids.end()) continue;
                    if (ids.size()>=8 || calls.size()>=96) {abbreviated=true;break;}
                    ids.push_back(sub.target);
                    if (!calls.empty()) calls+=',';
                    calls+=callee_name(image,sub.target);
                }
            }
            if (calls.empty()) continue;
            if (abbreviated) calls+=",...";
            label+="{"+calls+"}";
            added=true;
        }
    }
    return added;
}

ResumeSummary describe_table(const Image &image,FlowSession &flow,const Recovered &table,Word call) {
    ResumeSummary summary;
    summary.jump=table.jump;
    summary.entry=table.start;
    summary.overview=table.overview;
    summary.selector=table.selector;
    const auto &targets=table.targets;
    const auto &rows=table.rows;
    std::vector<CallSet> sets;
    sets.reserve(rows.size());
    for (const auto &row:rows) sets.emplace_back(row);
    std::map<Word,std::string> names;
    const bool nested=add_nested_calls(image,flow,table,names);
    auto render=[&](Word i,unsigned characters) {
        const auto &row=rows[i];
        const auto value=table.value(i);
        auto text="["+std::to_string(value)+"]"+table.retained[i];
        if (auto calls=describe_calls(image,sets,i,names,table.values,characters);!calls.empty()) text+=" "+calls;
        if (auto writes=write_values(row);!writes.empty()) text+=" -> "+writes;
        if (row.returned) text+=" ret";
        if (row.trapped) text+=" stop";
        for (unsigned n=0;n<row.jumps.size();++n) {
            if (n==3) {text+=" ...";break;}
            text+=" jmp@+0x"+hex_rva(row.jumps[n]);
        }
        if (row.incomplete) text+=" ...";
        else if (!row.returned && !row.trapped && row.jumps.empty() && row.writes.empty() && !row.unknown)
            text+=" loop";
        return NativeLine{targets[i],std::move(text),UINT32_MAX,false,static_cast<std::uint16_t>(value)};
    };
    auto describe=[&](bool short_form,bool child_calls) {
        auto scope=table.selector+" +0x"+hex_rva(table.start)+"[*]";
        if (table.jump) {
            if (!short_form) scope+=" via +0x"+hex_rva(table.jump);
            scope+=", "+std::to_string(targets.size())+" slots";
        } else scope+=", tested values only";
        scope+="; possible calls -> writes on return";
        if (child_calls) scope+="; {callee calls}";
        if (table.prefix) scope+="; selector range unproven";
        if (call!=missing) scope+="; callee of +0x"+hex_rva(call);
        return scope;
    };
    summary.scope=describe(false,nested);
    summary.rows.reserve(rows.size());
    std::size_t total=0;
    for (Word i=0;i<rows.size();++i) total+=summary.rows.emplace_back(render(i,256)).text.size();
    // The implicit first page is for navigation. Keep the initial and
    // last active arms, fold trap-only rows by number, then spend any
    // remaining space on intermediate states. Explicit pages never change.
    if (summary.overview && (rows.size()>4 || total>180)) {
        std::vector<Word> active,stops;
        for (Word i=0;i<rows.size();++i) {
            const auto &row=rows[i];
            if (row.trapped && !row.incomplete && !row.returned && !row.unknown &&
                row.jumps.empty() && row.writes.empty() && row.calls.size()<=1) stops.push_back(i);
            else active.push_back(i);
        }
        if (active.size()>4) {
            active[3]=active.back();
            active.resize(4);
        }
        total=0;
        for (auto i:active) total+=summary.rows[i].text.size();
        const bool brief=total>180;
        if (brief) names.clear();
        total=0;
        for (auto i:active)
            total+=summary.front.emplace_back(brief ? render(i,48) : summary.rows[i]).text.size();
        while (total>180 && summary.front.size()>2) {
            const auto drop=summary.front.end()-2;
            total-=drop->text.size();
            summary.front.erase(drop);
        }
        summary.front_scope=describe(true,nested && !brief);
        if (!stops.empty()) summary.front_scope+="; stop["+number_list(stops)+"]";
        if (summary.front.size()+stops.size()<rows.size()) summary.front_scope+="; preview";
    }
    return summary;
}

bool has_dispatch(std::span<const std::uint8_t> bytes) {
    const auto n=std::min<std::size_t>(bytes.size(),256);
    if (!n || !std::memchr(bytes.data(),0x63,n)) return false;
    const auto *p=bytes.data();
    const auto *end=p+n;
    while (end-p>=2) {
        const auto *op=static_cast<const std::uint8_t *>(std::memchr(p,0xff,end-p-1));
        if (!op) return false;
        if ((op[1]&0xf8)==0xe0) return true;
        p=op+1;
    }
    return false;
}
} // namespace

// A cheap negative probe for the default entry page only. No byte hit
// certifies a jump. Verify the actual operands and owner in the listing.
bool possible_resume(const Image &image,FlowRange range) {
    if (!range.end || *range.end<=range.start) return false;
    const auto bytes=image.at(range.start,true);
    const auto n=std::min<std::size_t>(bytes.size(),*range.end-range.start);
    if (n>=16 && has_dispatch(bytes.first(n))) return true;
    if (n<6 || n>192 || bytes[n-1]!=0xc3) return false;
    const auto *call=static_cast<const std::uint8_t *>(std::memchr(bytes.data(),0xe8,std::min<std::size_t>(64,n-5)));
    if (!call) return false;
    std::int32_t delta;
    std::memcpy(&delta,call+1,4);
    const auto addr=std::int64_t(range.start)+(call-bytes.data())+5+delta;
    return addr>=0 && addr<image.pe.image_size && has_dispatch(image.at(static_cast<Word>(addr),true));
}

std::optional<ResumeSummary> summarize_resume(const Image &image,FlowSession &flow,FlowRange range) {
    if (!range.end || image.function_range(range.start)!=FunctionRegions::Span{range.start,*range.end}) return {};
    const auto *code=flow.body_listing(range,true);
    if (!code) return {};
    // Recover a self-contained model before loading any other function.
    // Session lookup can evict the previous listing.
    if (auto table=recover_table(image,range,*code)) return describe_table(image,flow,*table,missing);
    // Follow only a small straight-line wrapper around a single call.
    // The selector and state numbers belong to the callee, not the caller.
    if (code->overlapping || code->apx || code->resume || code->ops.empty() || code->ops.size()>64 ||
        code->ops.back().flow!=Flow::Stop || code->ops.back().interrupt) return {};
    ZydisDecodedInstruction tail;
    if (!intel_decoder().read(image.at(code->ops.back().ip,true),tail,nullptr) ||
        tail.meta.category!=ZYDIS_CATEGORY_RET) return {};
    Word dest=missing,call=missing;
    for (const auto &op:code->ops) {
        if (op.flow==Flow::Call) {
            if (call!=missing || op.target==missing || op.no_return) return {};
            dest=op.target;
            call=op.ip;
        } else if (op.flow!=Flow::Next && op.ip!=code->ops.back().ip) return {};
    }
    if (dest==missing || dest==range.start) return {};
    const auto callee=image.function_home(dest);
    if (!callee || callee->first!=dest) return {};
    const FlowRange inner{dest,callee->second};
    const auto bytes=image.at(dest,true);
    if (!nested_candidate(bytes.first(std::min<std::size_t>(bytes.size(),callee->second-dest)))) return {};
    // Loading the callee can evict the wrapper. Never access code again.
    const auto *body=flow.body_listing(inner,true);
    if (body) if (auto table=recover_table(image,inner,*body)) return describe_table(image,flow,*table,call);
    return {};
}

NativeAnswer ResumeSummary::page(unsigned limit,unsigned skip,bool preview) const {
    NativeAnswer out;
    const bool short_form=preview && !front.empty();
    const auto &lines=short_form ? front : rows;
    out.scope=short_form ? front_scope : scope;
    const auto first=std::min<std::size_t>(skip,lines.size());
    const auto end=first+std::min<std::size_t>(limit,lines.size()-first);
    out.lines.assign(lines.begin()+first,lines.begin()+end);
    out.state_origin=jump ? jump : entry;
    out.limited=end<lines.size();
    if (preview) {
        // State navigation is a preview, never a body offset. As with
        // switch outlines, next must start at the first unseen body row.
        out.outline_rows=static_cast<unsigned>(out.lines.size());
        out.preview_body_rows=0;
        out.limited=true;
    }
    return out;
}
} // namespace dfa::native
