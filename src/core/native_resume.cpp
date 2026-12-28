#include "native_resume.hpp"
#include "native_decode.hpp"
#include "native_conditions.hpp"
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
    enum Kind : std::uint8_t { Unknown, Address, Member, Number, ImageBase, Offset, Target } kind=Unknown;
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
            if (i!=4 && !nonvolatile_gpr(r,sysv)) regs[i]={};
        }
        const auto sp=regs[4].address();
        for (auto &slot:saved)
            if (!sp.frame() || slot.offset<sp.offset+(sysv ? 0 : 32)) slot={};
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
    std::uint16_t killed=0;
    bool stops=false,other_store=false;
};
struct Row {
    struct Call { Word site,target; };
    struct Write { Word ip,value; };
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
            if (offset.kind==Value::Offset && base.kind==Value::ImageBase && offset.location.offset==std::int64_t(base.number))
                return {Value::Target,64,0,{},offset.number};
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
            if (shift+1==bits) return Value::literal(alternative,bits);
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
            s.b.imm.value.u+1==s.a.size && !f.regs[dst].known(s.a.size);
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
        f.recent=address;
        f.content=data.known(s.a.size) && s.a.size<=32 ? data : Value{};
        if (!width) return;
        if (address.root!=slot.root) {
            f.clear_state(); // different arguments can alias
            return;
        }
        const auto delta=slot.offset-address.offset;
        if (delta>=bytes || delta<=-std::int64_t(width/8)) return;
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
                else f.flags=binary_states(f.flags,s.op,bits,s.b,reg(s.a)>=0 && reg(s.a)==reg(s.b));
            }
        }
        const auto dest=reg(s.a);
        const bool assign=dest>=0 && (s.killed&(1u<<dest));
        const auto value=assign ? compute(s,f,dest,alternative) : Value{};
        if (s.other_store) {f.saved={};f.clear_state();}
        else if (s.a.type==ZYDIS_OPERAND_TYPE_MEMORY && (s.a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) store(f,s,ip);
        for (unsigned bits=s.killed;bits;bits&=bits-1) f.regs[std::countr_zero(bits)]={};
        if (assign) f.regs[dest]=value;
    }

public:
    ResumeWalk(const Image &input,ResumeSite dispatch,unsigned limit)
        : image(input),site(dispatch),exits(input),budget(limit) {}
    bool prepare_from(Word begin) {
        entry={};
        width=0;
        if (site.index>=16 || site.load>site.jump || site.jump>=site.function.second ||
            begin<site.function.first || site.load<begin || site.jump-begin>4096) return false;
        for (unsigned i=0;i<16;++i) {
            const bool argument=image.sysv_abi() ? (i==1 || i==2 || (i>=6 && i<=9)) :
                                                 (i==1 || i==2 || i==8 || i==9);
            if (argument || i==4) entry.regs[i]=Value::pointer({static_cast<int>(i),0});
        }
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
    bool prepare() {
        return prepare_from(site.function.first) || (prior_dispatch && prepare_from(site.anchor));
    }
    bool overlaps() const { return conflict; }
    Row trace(Word start,Word index,bool proof=false) {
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
        auto bind=[&](Value &v) {
            if (v.kind==Value::Member && v.location==slot && v.member_bits==width)
                v=Value::literal(index,v.bits);
        };
        for (auto &v:initial.regs) bind(v);
        for (auto &cell:initial.saved) bind(cell.value);
        enqueue(start,initial);
        unsigned left=8192;
        while (!pending.empty() && left && budget && !conflict) {
            auto [ip,f]=pending.back();
            pending.pop_back();
            while (left && budget) {
                --left;
                --budget;
                if (ip<=site.jump) { result.incomplete=true;break; }
                const auto *s=at(ip);
                if (!s) {result.incomplete=true;break;}
                if (s->category==ZYDIS_CATEGORY_RET) {
                    if (f.written==missing) result.returned=true;
                    else if (!f.state.known(width)) result.unknown=true;
                    else {
                        const auto value=static_cast<Word>(f.state.number);
                        if (std::ranges::none_of(result.writes,[&](auto x){return x.ip==f.written && x.value==value;}))
                            result.writes.push_back({f.written,value});
                    }
                    break;
                }
                if (!proof && s->category==ZYDIS_CATEGORY_CALL &&
                    std::ranges::none_of(result.calls,[&](auto x){return x.site==ip;}))
                    result.calls.push_back({ip,s->target});
                if (s->stops) {result.trapped=true;break;}
                if (s->category==ZYDIS_CATEGORY_UNCOND_BR || s->category==ZYDIS_CATEGORY_COND_BR) {
                    const auto r=reg(s->a);
                    const auto target=s->target==missing && r>=0 && f.regs[r].kind==Value::Target ?
                        static_cast<Word>(f.regs[r].number) : s->target;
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
} // namespace dfa::native
