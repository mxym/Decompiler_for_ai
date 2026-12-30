#include "native_state_dispatch.hpp"
#include "native_branch.hpp"
#include "native_function_cfg.hpp"
#include "native_integer_select.hpp"
#include "native_leaf_slots.hpp"
#include "native_micro_ir.hpp"
#include "native_use.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <map>
#include <tuple>

namespace dfa::native::schedule_detail {
namespace {
using U=std::uint64_t;
using IP=std::uint32_t;
using Kind=BodyRowKind;
using Operand=ZydisDecodedOperand;
constexpr unsigned none=~0u;
constexpr auto prefixes=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                        ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
                        ZYDIS_ATTRIB_HAS_REPNE;

bool ordinary(const FunctionOp &op) {
    return !op.names && !op.non_branch_entry && !op.no_return && !op.remote_label &&
           op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY &&
           !(op.ins.attributes&(op.ins.mnemonic==ZYDIS_MNEMONIC_NOP ?
                                 prefixes&~ZYDIS_ATTRIB_HAS_SEGMENT : prefixes));
}

bool wide(const Operand &arg) { return arg.size==32 || arg.size==64; }
bool immediate(const Operand &arg) { return arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE; }
int number(const Operand &arg) {
    return arg.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(arg.reg.value) : -1;
}
using fixed_width::low;

struct Slot {
    ZydisRegister base;
    std::int64_t offset;
    unsigned bytes;

    bool operator==(const Slot &) const=default;
    bool overlaps(const Slot &other) const {
        return base==other.base && offset<other.offset+other.bytes && other.offset<offset+bytes;
    }
};
Slot slot(const Operand &arg) { return {arg.mem.base,arg.mem.disp.value,arg.size/8u}; }

// A CALL pushes its return address below the fixed frame. Unlike ordinary
// private locals, Win64 shadow space and outgoing arguments can be observed
// even when no explicit address escapes. Check both reads and writes of the
// actual callee, translating its RSP/RBP coordinates to the caller's RSP.
// Do not use a signature or a preserved-register claim as a memory proof.
bool disjoint_leaf(const Image &image,const FunctionCode &code,const FunctionOp &call,
                   std::span<const Slot> cells,unsigned allocated,unsigned &budget,
                   bool require_unused_flags=false) {
    if (!call.direct || call.linked() || call.ins.mnemonic!=ZYDIS_MNEMONIC_CALL ||
        call.ins.length!=5 || call.ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR ||
        !call.ins.raw.imm[0].is_relative) return false;
    const auto target=*call.direct;
    const auto extent=image.function_range(target);
    if ((extent && extent->first!=target) || code.ops.contains(target)) return false;
    const auto &ir=function_cfg(image,code).micro_ir();
    auto left=image.at(target,true).size();
    if (extent) left=std::min<std::size_t>(left,extent->second-target);
    std::pmr::monotonic_buffer_resource storage;
    FunctionCode child(&storage);
    std::pmr::vector<MicroOp> decoded(&storage);
    auto ip=target;
    while (left && budget && child.ops.size()<96) {
        --budget;
        const auto &data=decoded.emplace_back(ir.read(image,ip));
        if (!data || data.ins->length>left || ip>UINT32_MAX-data.ins->length || code.ops.contains(ip)) return false;
        const auto &ins=*data.ins;
        if (ins.address_width!=64 || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            ((ins.attributes&prefixes) && ins.mnemonic!=ZYDIS_MNEMONIC_ENDBR64)) return false;
        auto &op=child.ops[ip];
        op.ins=ins;
        std::copy_n(data.operands.begin(),ins.operand_count_visible,op.ops);
        ip+=ins.length;
        left-=ins.length;
        if (ins.mnemonic==ZYDIS_MNEMONIC_RET) {
            if (ins.length!=1 || ins.operand_count_visible || ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR)
                return false;
            child.bound=ip;
            break;
        }
        if (ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NONE) return false;
    }
    if (!child.bound || !image.contiguous_code(target,ip-target) ||
        !image.readonly_section(target,ip-target,true) || !image.loader_unchanged(target,ip-target)) return false;
    // Unregistered frameless leaves are common. If the prologue and
    // epilogue cannot be validated, account for every instruction directly.
    const auto frame=ScalarFrame::find(child,image,target).value_or(
        ScalarFrame{child.ops.begin(),std::prev(child.ops.end())});
    auto data=decoded.begin()+std::distance(child.ops.cbegin(),frame.body);
    for (auto it=frame.body;it!=frame.restore;++it,++data) {
        const auto &ins=*data->ins;
        if (require_unused_flags && ins.cpu_flags && ins.cpu_flags->tested) return false;
        switch (ins.mnemonic) {
        case ZYDIS_MNEMONIC_NOP: case ZYDIS_MNEMONIC_ENDBR64: continue;
        case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVZX:
        case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_CMP: case ZYDIS_MNEMONIC_TEST:
        case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_XOR:
        case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_SHL:
        case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: case ZYDIS_MNEMONIC_LEA:
        case ZYDIS_MNEMONIC_IMUL: case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT: break;
        default: return false;
        }
        auto stack=[](ZydisRegister reg) {
            return gpr_number(reg)==4 || gpr_number(reg)==5;
        };
        for (const auto &arg:data->operands) {
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && stack(arg.reg.value)) return false;
            if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            if (ins.mnemonic==ZYDIS_MNEMONIC_LEA) {
                if (stack(arg.mem.base) || stack(arg.mem.index)) return false;
                continue;
            }
            const auto offset=frame.offset(arg);
            if (!offset) return false;
            const auto end=*offset+arg.size/8;
            if (*offset>=frame.bottom && end<=frame.top) continue;
            if (*offset<8 || end>8+allocated) return false;
            for (const auto &cell:cells) {
                const auto at=cell.offset+(cell.base==ZYDIS_REGISTER_RBP ? allocated : 0u);
                if (at<end-8 && *offset-8<at+cell.bytes) return false;
            }
        }
    }
    return true;
}

// Only private, fixed local slots are candidates. Check all instructions,
// including implicit uses and accesses in arms not selected by the trace.
// A passed address, another spelling of a frame access, a partial store or
// a single surviving read prevents removal of the whole group.
bool private_slots(const Image &image,const FunctionCode &code,std::span<const Slot> cells,
                   const std::vector<IP> &removed,unsigned &budget) {
    if (cells.empty()) return true;
    enum { Prefix, Body, Exit } part=Prefix;
    bool frame=false,returned=false,detached=false;
    unsigned allocated=0;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (op.non_branch_entry || op.remote_label || op.no_return ||
            ((ins.attributes&prefixes) && (m!=ZYDIS_MNEMONIC_NOP || !ordinary(op)))) return false;
        if (detached && !op.incoming) return false;
        detached=false;
        if (ins.meta.category==ZYDIS_CATEGORY_CALL) {
            if (part!=Body || std::binary_search(removed.begin(),removed.end(),ip) ||
                !disjoint_leaf(image,code,op,cells,allocated,budget)) return false;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_NOP || m==ZYDIS_MNEMONIC_ENDBR64) continue;
        const auto &a=op.ops[0],&b=op.ops[1];
        if (part==Prefix && m==ZYDIS_MNEMONIC_PUSH && !op.incoming && !frame &&
            ins.operand_count_visible==1 && number(a)>=0 && a.size==64 && a.reg.value!=ZYDIS_REGISTER_RSP)
            continue;
        if (part==Prefix && m==ZYDIS_MNEMONIC_MOV && !op.incoming && !frame &&
            ins.operand_count_visible==2 && number(a)>=0 && number(b)>=0 &&
            a.reg.value==ZYDIS_REGISTER_RBP && b.reg.value==ZYDIS_REGISTER_RSP) {
            frame=true;
            continue;
        }
        if ((m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD) && ins.operand_count_visible==2 &&
            number(a)>=0 && a.reg.value==ZYDIS_REGISTER_RSP && immediate(b)) {
            if (part==Prefix && m==ZYDIS_MNEMONIC_SUB && !op.incoming &&
                b.imm.value.u>0 && b.imm.value.u<=65536) {
                allocated=static_cast<unsigned>(b.imm.value.u);
                for (const auto &cell:cells) {
                    if (cell.base==ZYDIS_REGISTER_RBP && !frame) return false;
                    const auto at=cell.offset+(cell.base==ZYDIS_REGISTER_RBP ? allocated : 0u);
                    if (at<0 || at+cell.bytes>allocated) return false;
                }
                part=Body;
            } else if (part==Body && !returned && m==ZYDIS_MNEMONIC_ADD && b.imm.value.u==allocated) part=Exit;
            else return false;
            continue;
        }
        if (part==Exit) {
            if (m==ZYDIS_MNEMONIC_POP && !op.incoming && ins.operand_count_visible==1 &&
                number(a)>=0 && a.size==64 && a.reg.value!=ZYDIS_REGISTER_RSP) continue;
            if (m!=ZYDIS_MNEMONIC_RET || op.incoming || ins.operand_count_visible ||
                ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR) return false;
            // A switch arm after the unique epilogue must have its own
            // incoming branch. No path can fall through past the RET.
            returned=detached=true;
            part=Body;
            continue;
        }
        if (m==ZYDIS_MNEMONIC_RET || (part==Prefix && (op.incoming ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR))) return false;
        const auto data=micro_op(image,code,ip,op);
        if (!data) return false;
        for (const auto &arg:data.operands) {
            auto stack=[&](ZydisRegister reg) {
                const auto full=enclosing64(reg);
                return full==ZYDIS_REGISTER_RSP || (full==ZYDIS_REGISTER_RBP && frame);
            };
            if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && stack(arg.reg.value)) return false;
            if (arg.type!=ZYDIS_OPERAND_TYPE_MEMORY) continue;
            if (stack(arg.mem.index)) return false;
            if (!stack(arg.mem.base)) continue;
            // frame_slot excludes address generation (including LEA to a
            // neighbouring slot). BT with a register bit index can access
            // words outside the operand's nominal width in either direction.
            if (!frame_slot(arg,ins.address_width) || !arg.size || arg.size%8) return false;
            if (bit_string_index(ins,op.ops)) return false;
            if (part==Prefix) {
                if (arg.mem.disp.value<0 || std::binary_search(removed.begin(),removed.end(),ip)) return false;
                continue;
            }
            const auto access=slot(arg);
            for (const auto &cell:cells) {
                if (access.base!=cell.base) return false;
                if (access.overlaps(cell) &&
                    (access!=cell || !std::binary_search(removed.begin(),removed.end(),ip))) return false;
            }
        }
    }
    return returned;
}

// Each path starts with known literals. Copies, translations and
// comparisons operate at the instruction's actual width.
struct Values {
    std::array<U,16> registers{};
    unsigned valid=0,written=0;
    std::array<Slot,4> cells{};
    std::array<U,4> contents{};
    unsigned count=0;

    bool put(const Operand &arg,unsigned address_width,U value) {
        if (!wide(arg)) return false;
        value&=low(arg.size);
        if (const auto reg=number(arg);reg>=0) {
            if (enclosing64(arg.reg.value)==ZYDIS_REGISTER_RSP) return false;
            valid|=1u<<reg;
            written|=1u<<reg;
            registers[reg]=value;
            return true;
        }
        if (!frame_slot(arg,address_width)) return false;
        const auto item=slot(arg);
        for (unsigned i=0;i<count;++i) {
            if (item==cells[i]) { contents[i]=value; return true; }
            if (item.overlaps(cells[i])) return false;
        }
        if (count==cells.size()) return false;
        cells[count]=item;
        contents[count++]=value;
        return true;
    }

    std::optional<U> get(const Operand &arg,unsigned address_width) const {
        if (!wide(arg)) return {};
        if (const auto reg=number(arg);reg>=0 && (valid&(1u<<reg))) return registers[reg]&low(arg.size);
        if (frame_slot(arg,address_width))
            for (unsigned i=0;i<count;++i) if (slot(arg)==cells[i]) return contents[i];
        return {};
    }
};

std::optional<bool> outcome(const ZydisDecodedInstruction &ins,std::uint32_t states) {
    if (ins.meta.category!=ZYDIS_CATEGORY_SETCC && !xref::conditions::flag_branch(ins)) return {};
    return branch::decide(states,xref::conditions::condition_set(ins.opcode));
}

bool evaluate(const FunctionOp &op,Values &values,std::uint32_t &flags) {
    const auto &ins=op.ins;
    const auto n=ins.operand_count_visible;
    if (n!=1 && n!=2) return false;
    const auto &a=op.ops[0],&b=op.ops[1];
    const auto m=ins.mnemonic;
    // A boolean materialized from a known state is still a byte
    // definition. Keep the prior high bytes and reject a missing
    // enclosing definition, even if a following TEST is byte-wide.
    const auto dst=number(a);
    if (dst>=0 && a.size==8 && (values.valid&(1u<<dst))) {
        const auto shift=fixed_width::byte_shift(a.reg.value);
        auto &reg=values.registers[dst];
        if (ins.meta.category==ZYDIS_CATEGORY_SETCC && n==1) {
            const auto result=outcome(ins,flags);
            if (!result) return false;
            reg=(reg&~(U{255}<<shift))|(U(*result)<<shift);
            values.written|=1u<<dst;
            return true;
        }
        if (m==ZYDIS_MNEMONIC_TEST && n==2 && number(b)==dst && a.reg.value==b.reg.value) {
            const auto byte=(reg>>shift)&255;
            flags=xref::conditions::known_flags(8,byte,byte,true);
            return true;
        }
    }
    if (m==ZYDIS_MNEMONIC_MOV && n==2) {
        const auto value=values.get(b,ins.address_width);
        return value && values.put(a,ins.address_width,*value);
    }
    if (m==ZYDIS_MNEMONIC_MOVZX && n==2 && dst>=0 && number(b)>=0 && b.size==8 &&
        (values.valid&(1u<<number(b)))) {
        const auto byte=values.registers[number(b)]>>fixed_width::byte_shift(b.reg.value);
        return values.put(a,ins.address_width,byte&255);
    }
    const auto x=values.get(a,ins.address_width);
    if (!x) return false;
    const auto bits=low(a.size);
    U y=0;
    if (n==2) {
        if (immediate(b)) y=b.imm.value.u&bits;
        else if (auto other=values.get(b,ins.address_width)) y=*other;
        else return false;
    }
    using fixed_width::Facts;
    const auto left=Facts::exact(*x),right=Facts::exact(y);
    if (n==1) {
        const auto result=fixed_width::unary<Facts>(m,a.size,[&] { return left; });
        if (!result.full()) return false;
        if (m!=ZYDIS_MNEMONIC_NOT) {
            auto states=branch::produced(m,a.size,left,right,false);
            if (m!=ZYDIS_MNEMONIC_NEG) states&=xref::conditions::forget(flags,~ZyanU32{ZYDIS_CPUFLAG_CF});
            flags=states;
        }
        return values.put(a,ins.address_width,result.value);
    }
    if (m!=ZYDIS_MNEMONIC_TEST && m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_ADD &&
        m!=ZYDIS_MNEMONIC_SUB && m!=ZYDIS_MNEMONIC_AND && m!=ZYDIS_MNEMONIC_OR &&
        m!=ZYDIS_MNEMONIC_XOR) return false;
    flags=branch::produced(m,a.size,left,right,false);
    if (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST) return true;
    const auto result=fixed_width::fold(m,a.size,*x,y);
    return result && values.put(a,ins.address_width,*result);
}

using Edge=FunctionCFG::Route;

// A compact step need not start at every physical instruction. Bind
// both views once, borrowing the decoded ops for this recovery only.
struct Site {
    const FunctionOp *op;
    unsigned step=none;
    bool removable=false;
};

const FunctionOp *paired(const FunctionCFG &cfg,std::span<const Site> sites,unsigned i,bool unique=true) {
    const auto &here=cfg.instructions[i];
    if (i+1>=sites.size() || cfg.instructions[i+1].ip!=here.ip+here.length) return nullptr;
    const auto &next=sites[i+1];
    return next.removable && (!unique || !next.op->incoming) ? next.op : nullptr;
}

// A two-way register assignment can select the next state without a Jcc.
// Keep the condition in both polarities, then trace both literal results
// independently. A comparison against another frame slot must survive
// as an explicit condition on that same slot.
struct Decision {
    Values state[2];
    std::array<std::string,2> tests;
    std::vector<IP> path;
    IP after=0;
    std::optional<Slot> observed;

    bool assign(const Operand &dst,U no,U yes) {
        return number(dst)>=0 && state[0].put(dst,64,no) && state[1].put(dst,64,yes);
    }
    bool available(const Operand &src) const {
        return number(src)>=0 && enclosing64(src.reg.value)!=ZYDIS_REGISTER_RSP &&
               !(state[0].written&(1u<<number(src)));
    }
    static std::string reg(const Operand &a) { return ZydisRegisterGetString(a.reg.value); }
    bool compare(const FunctionOp &cmp,ZydisMnemonic branch) {
        for (bool take:{false,true}) {
            auto text=register_condition(cmp,branch,!take);
            if (observed) {
                const auto right=scalar_source(cmp,cmp.ops[1]);
                if (right.empty() || branch==ZYDIS_MNEMONIC_INVALID) return false;
                text=comparison_condition(cmp.ins.mnemonic,branch,cmp.ops[0].size,
                                          reg(cmp.ops[0]),right,{},!take);
            }
            if (!text) return false;
            tests[take]=std::move(*text);
        }
        return true;
    }
    bool read(const FunctionCFG &cfg,std::span<const Site> sites,unsigned first,unsigned &budget) {
        const auto start=cfg.instructions[first].ip;
        const FunctionOp *cmp=nullptr;
        const Operand *copied=nullptr,*input=nullptr;
        const auto finish=[](bool ok) {return ok ? Edge::Done : Edge::Reject;};
        after=start;
        return cfg.project_from(first,budget,[&](unsigned pos,const FlowInstruction &site) {
            if (!sites[pos].removable || site.ip!=after) return Edge::Reject;
            const auto &op=*sites[pos].op;
            const auto ip=site.ip;
            if (op.object_inputs[0] || op.object_inputs[1] ||
                (ip!=start && (op.incoming || op.loop_head))) return Edge::Reject;
            const auto more=path.size()+1<7 ? Edge::Fall : Edge::Reject;
            path.push_back(ip);
            after+=op.ins.length;
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            const auto n=ins.operand_count_visible;
            const auto &a=op.ops[0],&b=op.ops[1];
            if (!n || number(a)<0 || enclosing64(a.reg.value)==ZYDIS_REGISTER_RSP) return Edge::Reject;

            // A private register copy can supply the input to NEG or a
            // low-bit test. Evaluate the predicate on the original source.
            if (ip==start && m==ZYDIS_MNEMONIC_MOV && n==2 && wide(a) && number(b)>=0 &&
                available(b) && a.size==b.size) {
                copied=&a;
                input=&b;
                return more;
            }
            if (copied && (a.reg.value!=copied->reg.value ||
                (m!=ZYDIS_MNEMONIC_NEG && m!=ZYDIS_MNEMONIC_AND))) return Edge::Reject;
            if (!cmp && m==ZYDIS_MNEMONIC_AND && n==2 && wide(a) && available(a) && immediate(b)) {
                const auto bit=b.imm.value.u&low(a.size);
                if (!std::has_single_bit(bit)) return Edge::Reject;
                const auto expr=reg(input ? *input : a)+" & "+(bit<=255 ? std::to_string(bit) : "0x"+hex_rva(bit));
                tests={"!("+expr+")",expr};
                return finish(assign(a,0,bit));
            }
            if (!cmp && m==ZYDIS_MNEMONIC_NEG && n==1 && wide(a) && available(a)) {
                const auto *next=paired(cfg,sites,pos);
                if (!next || next->loop_head) return Edge::Reject;
                const auto &s=*next;
                if (s.ins.mnemonic!=ZYDIS_MNEMONIC_SBB ||
                    s.ins.operand_count_visible!=2 || !wide(s.ops[0]) || number(s.ops[0])<0 ||
                    number(s.ops[1])<0 || s.ops[0].reg.value!=s.ops[1].reg.value) return Edge::Reject;
                path.push_back(after);
                after+=s.ins.length;
                const auto src=reg(input ? *input : a);
                tests={"!"+src,src+" != 0"};
                for (auto &v:state) v.written|=1u<<number(a);
                return finish(assign(s.ops[0],0,low(s.ops[0].size)));
            }
            if (!cmp && (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP) && n==2 &&
                available(a) && (immediate(b) || available(b))) {
                cmp=&op;
                return more;
            }
            if (ip==start && m==ZYDIS_MNEMONIC_CMP && n==2 && available(a) && wide(a) &&
                frame_slot(b,ins.address_width) && a.size==b.size) {
                cmp=&op;
                observed=slot(b);
                return more;
            }
            if (wide(a) && (!cmp || m==ZYDIS_MNEMONIC_MOV)) {
                if (auto value=direct_gpr_literal(ins,op.ops)) {
                    if (!assign(a,*value,*value)) return Edge::Reject;
                    return more;
                }
            }
            if (!cmp) return Edge::Reject;
            if (ins.meta.category==ZYDIS_CATEGORY_CMOV && n==2 && wide(a) && number(b)>=0) {
                const auto x=state[0].get(a,64),y=state[0].get(b,64);
                return finish(x && y && *x!=*y && compare(*cmp,branch_for_select(m)) && assign(a,*x,*y));
            }
            if (m==ZYDIS_MNEMONIC_SBB && n==2 && wide(a) && number(b)>=0 && a.reg.value==b.reg.value)
                return finish(cmp->ins.mnemonic==ZYDIS_MNEMONIC_CMP && compare(*cmp,ZYDIS_MNEMONIC_JB) &&
                       assign(a,0,low(a.size)));
            if (ins.meta.category!=ZYDIS_CATEGORY_SETCC || n!=1 ||
                (a.reg.value>=ZYDIS_REGISTER_AH && a.reg.value<=ZYDIS_REGISTER_BH) ||
                !compare(*cmp,branch_for_select(m))) return Edge::Reject;
            const auto index=number(a);
            if (state[0].valid&(1u<<index)) {
                for (unsigned k=0;k<2;++k) state[k].registers[index]=(state[k].registers[index]&~U{255})|k;
                return Edge::Done;
            }
            // SETcc alone leaves the rest of the register unchanged.
            // A MOVZX of that exact byte supplies a full-width state.
            const auto *next=paired(cfg,sites,pos);
            if (!next || next->loop_head) return Edge::Reject;
            const auto &ext=*next;
            if (ext.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX ||
                ext.ins.operand_count_visible!=2 || number(ext.ops[1])<0 ||
                ext.ops[1].reg.value!=a.reg.value) return Edge::Reject;
            path.push_back(after);
            after+=ext.ins.length;
            for (auto &v:state) v.written|=1u<<index;
            return finish(assign(ext.ops[0],0,1));
        })==Edge::Done;
    }
};

struct Route {
    unsigned seed,target=none;
    IP header=0;
    std::vector<IP> removed;
    std::vector<unsigned> preserved;
    std::vector<Slot> cells;
    std::optional<Slot> observed;
    unsigned alternate=none;
    unsigned guard=none;
    bool taken=false,backward=false;
    std::array<std::string,2> predicates;
};

struct Recovery {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::span<const std::size_t> ids;
    std::span<const Step> steps;
    unsigned root;
    const FunctionCFG *cfg=nullptr;
    std::vector<Site> sites;
    static constexpr unsigned max_hops=96;
    unsigned budget=8192;

    const BodyRow &row(unsigned i) const { return body.compact_at(ids.empty() ? i : ids[i]); }
    Site at(IP ip) const {
        const auto pos=cfg->index_at(ip);
        return pos==none ? Site{} : sites[pos];
    }

    // A hidden fall-through must bridge exactly ADD RSP,n; RET. A
    // default jump may also target a shared bare return.
    unsigned epilogue(unsigned pos,bool hidden) const {
        if (pos==none || !sites[pos].removable) return none;
        const auto &op=*sites[pos].op;
        if (bool(op.incoming)==hidden) return none;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_ADD && op.ins.operand_count_visible==2 &&
            number(op.ops[0])==4 && op.ops[0].size==64 && immediate(op.ops[1]) &&
            op.ops[1].imm.value.s>0) {
            if (!paired(*cfg,sites,pos,hidden)) return none;
            ++pos;
        } else if (hidden) return none;
        const auto &ins=sites[pos].op->ins;
        return ins.mnemonic==ZYDIS_MNEMONIC_RET && ins.length==1 ? pos : none;
    }
    unsigned arm_start(IP ip) const {
        const auto pos=cfg->index_at(ip);
        if (pos==none) return none;
        if (sites[pos].step!=none || body.compact_rows.empty()) return sites[pos].step;
        const auto end=epilogue(pos,true);
        if (end==none) return none;
        const auto step=sites[end].step;
        return step!=none && row(step).op==sites[end].op && steps[step].kind==StepKind::Stop ? step : none;
    }
    bool seed(unsigned i) const {
        const auto &r=row(i);
        if (steps[i].kind!=StepKind::Action || r.kind!=Kind::Statement || !r.op || r.saved_input ||
            r.count!=1 || r.compact_count!=1 || r.compact_exit() || !ordinary(*r.op)) return false;
        const auto &op=*r.op;
        return direct_gpr_literal(op.ins,op.ops).has_value() ||
               (op.ins.mnemonic==ZYDIS_MNEMONIC_MOV && op.ins.operand_count_visible==2 &&
                wide(op.ops[0]) && frame_slot(op.ops[0],op.ins.address_width) && immediate(op.ops[1]));
    }

    // A store to a private state cell can be scheduled before unrelated
    // register arithmetic. Keep these instructions, in order, and stop at
    // any shared entry or dependence on a temporary from the removed path.
    bool independent(unsigned i,const FunctionOp &op,const Values &values,bool stack) const {
        if (i==none || steps[i].incoming!=1 || steps[i].kind!=StepKind::Action ||
            row(i).kind!=Kind::Statement || row(i).op!=&op || row(i).compact_count!=1 ||
            row(i).count!=1 || row(i).saved_input || row(i).compact_exit() ||
            op.incoming || op.loop_head || op.ins.operand_count_visible==0) return false;
        const auto n=op.ins.operand_count_visible;
        const auto &a=op.ops[0],&b=op.ops[1];
        auto other=[&](const Operand &arg) {
            return number(arg)>=0 && wide(arg) && enclosing64(arg.reg.value)!=ZYDIS_REGISTER_RSP &&
                   !(values.written&(1u<<number(arg)));
        };
        if (stack && other(a)) {
            const auto independent_reg=[&](ZydisRegister reg) {
                const auto r=gpr_number(reg);
                return reg==ZYDIS_REGISTER_NONE || reg==ZYDIS_REGISTER_RIP ||
                    (r>=0 && r!=4 && !(values.written&(1u<<r)));
            };
            const auto address=[&]() {
                return n==2 && op.ins.address_width==64 && b.type==ZYDIS_OPERAND_TYPE_MEMORY &&
                       independent_reg(b.mem.base) && independent_reg(b.mem.index);
            };
            switch (op.ins.mnemonic) {
            case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
            case ZYDIS_MNEMONIC_NEG: case ZYDIS_MNEMONIC_NOT:
                return n==1;
            case ZYDIS_MNEMONIC_IMUL:
                return (n==2 && other(b)) || (n==3 && other(b) && immediate(op.ops[2]));
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_XOR:
            case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_AND:
                return n==2 && (other(b) || immediate(b));
            case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:
            case ZYDIS_MNEMONIC_ROL: case ZYDIS_MNEMONIC_ROR:
                return n==2 && immediate(b);
            case ZYDIS_MNEMONIC_LEA:
                return address();
            case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_MOVZX:
                return (n==2 && number(b)>=0 && independent_reg(b.reg.value)) || address();
            case ZYDIS_MNEMONIC_MOV:
                if (address()) return true;
                break;
            default: break;
            }
        }
        if (n!=2) return false;
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV)
            return other(a) && (direct_gpr_literal(op.ins,op.ops) || table_address(row(i).rva,op));
        if (!immediate(b) && !other(b)) return false;
        if (other(a)) return true;
        if (!frame_slot(a,op.ins.address_width) || !wide(a)) return false;
        for (unsigned k=0;k<values.count;++k)
            if (values.cells[k].base!=a.mem.base || values.cells[k].overlaps(slot(a))) return false;
        return true;
    }

    // A compact frame copy still owns two real accesses. Keep the row
    // only when both addresses are disjoint from the active cell. The
    // complete set of cells is checked again by private_slots.
    bool preserve_copy(unsigned i,unsigned pos,const Values &values,IP &resume) {
        if (!budget || values.written || i==none || steps[i].incoming!=1 ||
            steps[i].kind!=StepKind::Action || row(i).kind!=Kind::Copy || row(i).saved_input ||
            row(i).count!=1 || row(i).compact_count!=1 || row(i).compact_exit()) return false;
        const auto &load=*sites[pos].op;
        if (load.incoming || load.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || load.ins.operand_count_visible!=2 ||
            number(load.ops[0])<0 || !wide(load.ops[0]) || pos+1>=sites.size()) return false;
        --budget;
        const auto *next=paired(*cfg,sites,pos);
        if (!next) return false;
        const auto &store=*next;
        if (store.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || store.ins.operand_count_visible!=2 ||
            row(i).op!=&store || number(store.ops[1])<0 || store.ops[1].reg.value!=load.ops[0].reg.value ||
            !frame_slot(load.ops[1],load.ins.address_width) ||
            !frame_slot(store.ops[0],store.ins.address_width)) return false;
        for (unsigned n=0;n<values.count;++n) {
            const auto &cell=values.cells[n];
            if (cell.overlaps(slot(load.ops[1])) || cell.overlaps(slot(store.ops[0]))) return false;
        }
        resume=cfg->instructions[pos+1].ip+store.ins.length;
        return true;
    }

    // A compact conditional move may be anchored after one or more
    // flag-neutral copies. Keep the entire folded comparison and the
    // exact consumer together. No known state temporary participates.
    bool preserve_select(unsigned head,const Values &values,std::vector<unsigned> &kept,IP &resume) {
        if (values.written) return false;
        const auto &cmp=*sites[head].op;
        const auto m=cmp.ins.mnemonic;
        if ((m!=ZYDIS_MNEMONIC_CMP && m!=ZYDIS_MNEMONIC_TEST) || !cmp.folded || cmp.incoming ||
            cmp.ins.operand_count_visible!=2 || number(cmp.ops[0])<0 ||
            (!immediate(cmp.ops[1]) && number(cmp.ops[1])<0)) return false;
        auto next=cfg->instructions[head].ip+cmp.ins.length;
        return cfg->project_from(head+1,budget,[&](unsigned n,const FlowInstruction &item) {
            if (item.ip!=next || !sites[n].removable || sites[n].op->incoming) return Edge::Reject;
            const auto &op=*sites[n].op;
            const auto pos=sites[n].step;
            next+=item.length;
            if (op.ins.meta.category==ZYDIS_CATEGORY_CMOV) {
                if (pos==none || op.compare_back!=n-head || steps[pos].incoming!=1 ||
                    steps[pos].kind!=StepKind::Action || op.ins.operand_count_visible!=2 ||
                    number(op.ops[0])<0 || number(op.ops[1])<0) return Edge::Reject;
                const auto &r=row(pos);
                if (r.op!=&op || r.saved_input || r.kind!=Kind::Select || r.compact_count!=1 ||
                    r.count!=1 || r.compact_exit() || r.projected_calls) return Edge::Reject;
                kept.push_back(pos);
                resume=next;
                return Edge::Done;
            }
            if (!independent(pos,op,values,true) || number(op.ops[0])<0 ||
                number(op.ops[0])==number(cmp.ops[0]) || number(op.ops[0])==number(cmp.ops[1])) return Edge::Reject;
            switch (op.ins.mnemonic) {
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_MOVZX:
            case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD: case ZYDIS_MNEMONIC_LEA: break;
            default: return Edge::Reject;
            }
            kept.push_back(pos);
            return Edge::Fall;
        })==Edge::Done;
    }

    bool table_address(IP pc,const FunctionOp &op) const {
        if (code.switches.empty() || op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA ||
            op.ins.operand_count_visible!=2 || number(op.ops[0])<0 || op.ops[0].size!=64 ||
            op.ops[0].reg.value==ZYDIS_REGISTER_RSP || op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            op.ops[1].mem.base!=ZYDIS_REGISTER_RIP) return false;
        const auto &t=code.switches.begin()->second;
        const auto *load=at(t.table_load).op;
        return pc<t.table_load && load && load->ins.operand_count_visible==2 &&
               load->ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY && load->ops[1].mem.base==op.ops[0].reg.value;
    }

    // The existing table proof supplies the immutable reads and physical
    // slot order. Only the exact load(s) and register arithmetic can vanish.
    std::optional<IP> table(unsigned first,Values &values,std::vector<IP> &path) {
        if (code.switches.empty() || path.size()>=max_hops) return {};
        const auto start=cfg->instructions[first].ip;
        const auto &[ip,t]=*code.switches.begin();
        if (start!=(t.remap_load ? t.remap_load : t.table_load) || t.subscript>=16 ||
            !(values.valid&(1u<<t.subscript))) return {};
        const auto target=cfg->closed_target(code,ip,values.registers[t.subscript]);
        if (!target) return {};
        bool loaded=false;
        const auto edge=cfg->project_from(first,budget,[&](unsigned n,const FlowInstruction &item) {
            if (!sites[n].removable) return Edge::Reject;
            const auto &op=*sites[n].op;
            const auto pc=item.ip;
            path.push_back(pc);
            const auto &ins=op.ins;
            if (pc==ip) {
                if (!loaded || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.operand_count_visible!=1 ||
                    number(op.ops[0])<0) return Edge::Reject;
                return Edge::Done;
            }
            const auto &a=op.ops[0],&b=op.ops[1];
            if (ins.operand_count_visible!=2 || number(a)<0 || !wide(a) ||
                enclosing64(a.reg.value)==ZYDIS_REGISTER_RSP) return Edge::Reject;
            if (pc==t.table_load || pc==t.remap_load) {
                if ((ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
                     ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) || b.type!=ZYDIS_OPERAND_TYPE_MEMORY) return Edge::Reject;
                loaded|=pc==t.table_load;
            } else if (ins.mnemonic!=ZYDIS_MNEMONIC_ADD || number(b)<0) return Edge::Reject;
            values.written|=1u<<number(a);
            return path.size()<max_hops ? Edge::Fall : Edge::Reject;
        });
        return edge==Edge::Done ? target : std::nullopt;
    }

    std::optional<Route> follow(unsigned i) {
        const auto &r=row(i);
        const auto anchor=at(r.rva);
        if (!anchor.removable || anchor.op!=r.op) return {};
        const auto &op=*r.op;
        auto literal=direct_gpr_literal(op.ins,op.ops);
        Values values;
        if (!values.put(op.ops[0],op.ins.address_width,literal ? *literal : op.ops[1].imm.value.u)) return {};
        const auto after=r.rva+op.ins.length;
        if (auto route=trace(i,values,after,{r.rva},true)) return route;
        // TEST; MOV [state],A; Jcc dispatcher; MOV [state],B. The MOV
        // preserves the business comparison. Keep that conditional, and
        // only replace its edge carrying A. The other edge must overwrite
        // the exact same cell before any observation.
        if (values.count!=1 || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return {};
        const auto [gate,guard,visible]=at(after);
        if (!visible || guard==none || steps[i].yes!=guard || steps[guard].kind!=StepKind::Test ||
            steps[guard].incoming!=1 || steps[guard].compound!=none) return {};
        const auto &test=row(guard);
        if (test.op!=gate || !test.conditional() ||
            test.has_action() || test.saved_input || test.projected_calls ||
            test.compact_count!=1 || test.count!=1) return {};
        const auto &jump=*gate;
        if (jump.incoming || !jump.direct || !jump.destination ||
            jump.ins.meta.category!=ZYDIS_CATEGORY_COND_BR) return {};
        return guarded(i,values,guard,after+jump.ins.length,*jump.direct);
    }

    std::optional<Route> guarded(unsigned i,const Values &values,unsigned guard,IP fall,IP dest) {
        if (dest==fall) return {};
        for (const bool taken:{false,true}) {
            const auto overwrite=taken ? fall : dest;
            const auto [site,other,visible]=at(overwrite);
            if (!visible || other==none || !seed(other) || row(other).op!=site ||
                other!=(taken ? steps[guard].no : steps[guard].yes)) continue;
            const auto &slot_op=*site;
            if (!frame_slot(slot_op.ops[0],slot_op.ins.address_width) ||
                slot(slot_op.ops[0])!=values.cells[0]) continue;
            auto route=trace(i,values,taken ? dest : fall,{row(i).rva},true);
            if (!route || !route->preserved.empty()) continue;
            route->guard=guard;
            route->taken=taken;
            return route;
        }
        return {};
    }

    std::optional<Route> follow_choice(unsigned i,IP &covered) {
        const auto &r=row(i);
        if (r.rva<covered || steps[i].kind!=StepKind::Action || !r.op || r.saved_input || r.compact_exit() ||
            r.has_action() || r.projected_calls || r.conditional() || r.kind==Kind::Text) return {};
        // CMP; MOV; MOV; CMOV can have a folded comparison whose row is
        // anchored on the CMOV. Start at the comparison only when the
        // first visible initializer immediately follows it.
        auto pos=cfg->index_at(r.rva);
        if (pos==none) return {};
        if (pos && sites[pos].op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && sites[pos-1].step==none) {
            const auto *prev=sites[pos-1].op;
            if (prev->folded && (prev->ins.mnemonic==ZYDIS_MNEMONIC_CMP ||
                prev->ins.mnemonic==ZYDIS_MNEMONIC_TEST) && cfg->instructions[pos-1].ip+prev->ins.length==r.rva)
                --pos;
        }
        Decision branch;
        if (!branch.read(*cfg,sites,pos,budget)) return {};
        auto yes=trace(i,branch.state[1],branch.after,branch.path,false);
        if (!yes) return {};
        const auto no=trace(i,branch.state[0],branch.after,std::move(branch.path),false);
        if (!no || no->header!=yes->header || no->target==yes->target) return {};
        yes->alternate=no->target;
        yes->predicates=std::move(branch.tests);
        yes->removed.insert(yes->removed.end(),no->removed.begin(),no->removed.end());
        yes->cells.insert(yes->cells.end(),no->cells.begin(),no->cells.end());
        if (branch.observed && yes->cells.empty()) return {};
        yes->observed=branch.observed;
        covered=branch.after;
        return yes;
    }

    std::optional<Route> trace(unsigned i,Values values,IP resume,std::vector<IP> path,bool prefix) {
        Route route{i};
        route.removed=std::move(path);
        const bool choice=!prefix;
        const bool stack=prefix && values.count;
        std::uint32_t flags=UINT32_MAX;
        unsigned length=0,written=0;
        std::size_t kept=0;
        bool backward=false;
        unsigned hops=max_hops;
        // A preserved compact row can span several physical instructions.
        // Group its copies under one hop, still charging each probe. All
        // other transfers, including revisits, stay on the function CFG.
        const auto visit=[&](unsigned n,const FlowInstruction &item) {
            if (!budget) return Edge::Reject;
            --budget;
            if (!sites[n].removable) return Edge::Reject;
            const auto &x=*sites[n].op;
            const auto pc=item.ip;
            const auto &ins=x.ins;
            const auto m=ins.mnemonic;
            auto next=pc+item.length;
            if (prefix && (stack || hops>=max_hops-4)) {
                const auto pos=sites[n].step;
                if (stack && preserve_copy(pos,n,values,resume)) {
                    route.preserved.push_back(pos);
                    return Edge::Done;
                }
                if (stack && !values.written && x.folded && !x.incoming && pos==none &&
                    (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST)) {
                    if (!preserve_select(n,values,route.preserved,resume)) return Edge::Reject;
                    flags=UINT32_MAX;
                    return Edge::Done;
                }
                const auto prev=route.preserved.empty() ? i : route.preserved.back();
                if ((stack || steps[prev].yes==pos) && independent(pos,x,values,stack)) {
                    route.preserved.push_back(pos);
                    if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA) flags=UINT32_MAX;
                    return Edge::Fall;
                }
            }
            prefix=prefix && stack && !x.incoming && m!=ZYDIS_MNEMONIC_JMP;
            auto edge=Edge::Fall;
            bool decision=false;
            if (m==ZYDIS_MNEMONIC_JMP && !x.direct) return Edge::Reject;
            if (!code.switches.empty() && (pc==code.switches.begin()->second.table_load ||
                                           pc==code.switches.begin()->second.remap_load)) {
                const auto target=table(n,values,route.removed);
                if (!target) return Edge::Reject;
                decision=true;
                next=*target;
            } else {
                route.removed.push_back(pc);
                if (item.flow==Flow::Conditional) {
                    const auto taken=outcome(ins,flags);
                    if (!taken || !x.direct || !x.destination || item.target!=*x.direct) return Edge::Reject;
                    if (*taken) {
                        edge=Edge::Taken;
                        next=item.target;
                    }
                    decision=true;
                } else if (item.flow==Flow::Jump) {
                    if (!x.direct || !x.destination || item.target!=*x.direct) return Edge::Reject;
                    edge=Edge::Taken;
                    next=item.target;
                } else if (table_address(pc,x)) {
                    const auto bit=1u<<number(x.ops[0]);
                    values.written|=bit;
                    values.valid&=~bit;
                } else if (choice && !route.header && m==ZYDIS_MNEMONIC_MOV &&
                           ins.operand_count_visible==2 && immediate(x.ops[1]) && number(x.ops[0])>=0) {
                    if (!values.put(x.ops[0],ins.address_width,x.ops[1].imm.value.u)) return Edge::Reject;
                } else if (m!=ZYDIS_MNEMONIC_NOP && !evaluate(x,values,flags)) return Edge::Reject;
            }
            backward|=next<pc;
            if (decision) {
                if (!route.header) route.header=pc;
                route.backward=backward;
                route.target=arm_start(next);
                length=static_cast<unsigned>(route.removed.size());
                kept=route.preserved.size();
                written=values.written;
                route.cells.assign(values.cells.begin(),values.cells.begin()+values.count);
                if (next==pc || !x.direct) return Edge::Reject;
            }
            return edge;
        };
        while (budget && hops) {
            const auto pos=cfg->index_at(resume);
            if (pos==none) {--budget; break;}
            const auto result=cfg->project_from(pos,hops,visit);
            if (result==Edge::Done) continue;  // consumed a grouped row
            if (result==Edge::Fall && budget && hops) --budget;  // missing successor
            break;
        }
        if (route.target==none || route.target==i || !length) return {};
        route.removed.resize(length);
        route.preserved.resize(kept);
        const auto target=row(route.target).rva;
        const auto *arm=at(target).op;
        if (!arm) return {};
        if (flags_live_before(*arm)) {
            // The generic liveness query conservatively treats every
            // CALL as an observer. A closed straight-line helper can
            // discharge that observation if no flags survive its return.
            if (arm->ins.mnemonic!=ZYDIS_MNEMONIC_CALL || arm->live_flags_after ||
                !disjoint_leaf(image,code,*arm,{},0,budget,true)) return {};
        }
        while (written) {
            const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+std::countr_zero(written));
            if (!dead_after_dispatch(image,code,target,reg)) return {};
            written&=written-1;
        }
        return route;
    }

    // Some defaults return the accumulator through the same epilogue
    // as a real case. Only a single register copy and a direct jump
    // are admissible on this otherwise unreachable path.
    bool default_copy(unsigned pos) const {
        if (code.switches.empty() || code.switches.begin()->second.otherwise!=cfg->instructions[pos].ip ||
            !sites[pos].removable) return false;
        const auto &move=*sites[pos].op;
        if (move.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || move.ins.operand_count_visible!=2 ||
            number(move.ops[0])!=0 || !wide(move.ops[0]) ||
            number(move.ops[1])<0 || number(move.ops[1])==4) return false;
        const auto *jump=paired(*cfg,sites,pos);
        return jump && jump->ins.mnemonic==ZYDIS_MNEMONIC_JMP && jump->direct && jump->destination &&
            jump->ins.raw.imm[0].is_relative && epilogue(cfg->index_at(*jump->direct),false)!=none;
    }

    // Calls, other predicates, stores and annotated transfers cannot
    // disappear just because their arm is unreachable in the trial.
    bool default_exit(unsigned i) const {
        const auto &r=row(i);
        if ((r.kind!=Kind::Statement && r.kind!=Kind::ReturnValue) ||
            !r.op || r.saved_input || r.compact_count!=1 || r.count!=1) return false;
        const auto pos=cfg->index_at(r.rva);
        if (pos==none || !sites[pos].removable || sites[pos].op!=r.op) return false;
        const auto &op=*r.op;
        if (steps[i].kind==StepKind::Jump) return true;
        if (default_copy(pos)) return true;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && r.compact_exit() && pos && default_copy(pos-1)) return true;
        if (r.compact_exit() && op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.destination &&
            op.destination->ins.mnemonic==ZYDIS_MNEMONIC_RET && !op.destination->ins.operand_count_visible)
            return true;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET && !op.ins.operand_count_visible) return true;
        if (op.ins.operand_count_visible!=2 || number(op.ops[0])!=0 || !wide(op.ops[0])) return false;
        return direct_gpr_literal(op.ins,op.ops).has_value() ||
               (op.ins.mnemonic==ZYDIS_MNEMONIC_OR && immediate(op.ops[1]) &&
                (op.ops[1].imm.value.u&low(op.ops[0].size))==low(op.ops[0].size));
    }

    StateGraph connect(std::span<const Route> routes) {
        StateGraph result;
        auto &out=result.steps;
        out.assign(steps.begin(),steps.end());
        std::vector<IP> removed;
        std::vector<Slot> cells;
        std::vector<unsigned> targets;
        std::vector<bool> redirected(steps.size());
        for (const auto &r:routes) {
            if (redirected[r.seed]) return {};
            redirected[r.seed]=true;
            auto &s=out[r.seed];
            if (r.alternate==none) s.kind=StepKind::Jump;
            else {
                if (!r.preserved.empty()) return {};
                s.kind=StepKind::Test;
                s.no=r.alternate;
                s.compound=static_cast<unsigned>(result.predicates.size());
                result.predicates.push_back(r.predicates);
                targets.push_back(r.alternate);
            }
            s.redirected=true;
            if (r.guard!=none) {
                if (redirected[r.guard]) return {};
                redirected[r.guard]=true;
                auto &branch=out[r.guard];
                (r.taken ? branch.yes : branch.no)=r.target;
                branch.redirected=true;
            }
            auto prev=r.seed;
            for (const auto kept:r.preserved) {
                if (redirected[kept]) return {};
                redirected[kept]=true;
                out[prev].yes=kept;
                out[kept].redirected=true;
                prev=kept;
            }
            out[prev].yes=r.guard==none ? r.target : r.guard;
            targets.push_back(r.target);
            removed.insert(removed.end(),r.removed.begin(),r.removed.end());
            cells.insert(cells.end(),r.cells.begin(),r.cells.end());
        }
        std::ranges::sort(targets);
        const auto last=std::unique(targets.begin(),targets.end());
        // With only state-to-state hops followed by a constant exit the
        // table is itself the useful evidence. Require distinct case work.
        if (last-targets.begin()<3 || std::count_if(targets.begin(),last,[&](unsigned i) {
                return out[i].kind==StepKind::Action || out[i].kind==StepKind::Test;
            })<2) return {};
        std::ranges::sort(removed);
        std::ranges::sort(cells,{},&Slot::offset);
        cells.erase(std::unique(cells.begin(),cells.end()),cells.end());
        for (const auto &r:routes) if (r.observed &&
            std::ranges::any_of(cells,[&](const auto &cell) {
                return r.observed->base!=cell.base || r.observed->overlaps(cell);
            })) return {};
        if (cells.size()>8 || !private_slots(image,code,cells,removed,budget)) return {};
        // Thread the synthetic jumps before partitioning. A remaining
        // explicit goto should name its actual business instruction.
        for (auto &s:out) {
            if (s.kind==StepKind::Skip || s.kind==StepKind::Stop) continue;
            auto bypass=[&](unsigned &to) {
                for (unsigned n=0;n<16 && to!=none && to!=root;++n) {
                    const auto &next=out[to];
                    if (next.kind!=StepKind::Jump || !next.redirected) break;
                    s.redirected=true;
                    to=next.yes;
                }
            };
            bypass(s.yes);
            bypass(s.no);
        }
        // Recompute reachability and predecessor counts. Every entry to
        // the dispatcher must have been redirected. A remaining switch,
        // independent entry, unknown write or competing path vetoes it.
        std::vector<unsigned> work{root};
        std::vector<bool> seen(steps.size());
        seen[root]=true;
        for (auto &s:out) {
            s.incoming=0;
            s.case_entry=false;
        }
        for (unsigned j=0;j<work.size();++j) {
            const auto i=work[j];
            const auto &s=out[i];
            if (s.kind==StepKind::Skip || row(i).kind==Kind::SwitchPage ||
                (s.kind!=StepKind::Jump && s.compound==none &&
                 std::binary_search(removed.begin(),removed.end(),row(i).rva))) return {};
            for (auto v:{s.yes,s.no}) {
                if (v==none) continue;
                if (v>=out.size()) return {};
                auto &dest=out[v];
                ++dest.incoming;
                if (s.kind!=StepKind::Action || v!=i+1) dest.leader=true;
                if (!seen[v]) { seen[v]=true; work.push_back(v); }
            }
        }
        // Only the chosen compact layout should inherit dispatch
        // evidence. A condition belongs to its own row. A fixed edge
        // belongs to the first surviving operation of the selected arm.
        std::vector<unsigned> guard_owner;
        if (body.track_sources) {
            guard_owner.assign(steps.size(),none);
            for (const auto &r:routes) if (r.guard!=none) {
                const auto &gate=steps[r.guard];
                guard_owner[r.taken ? gate.no : gate.yes]=r.guard;
            }
        }
        if (body.track_sources) for (const auto &r:routes) {
            auto where=r.guard!=none ? r.guard : r.alternate!=none ? r.seed : r.target;
            if (guard_owner[r.seed]!=none) where=guard_owner[r.seed];
            if (out[where].kind==StepKind::Jump && out[where].redirected) where=out[where].yes;
            if (where==none || !seen[where] || out[where].kind==StepKind::Jump) continue;
            for (const auto ip:r.removed) {
                const auto source=at(ip).step;
                if (source!=none) result.sources.emplace_back(where,source);
            }
            if (row(where).projected_calls) result.sources.emplace_back(where,where);
        }
        if (!result.sources.empty()) {
            std::ranges::sort(result.sources);
            const auto last_source=std::unique(result.sources.begin(),result.sources.end());
            result.sources.erase(last_source,result.sources.end());
        }
        for (unsigned i=root;i<out.size();++i) {
            auto &s=out[i];
            if (seen[i] || s.kind==StepKind::Skip) continue;
            if (!std::binary_search(removed.begin(),removed.end(),row(i).rva) && !default_exit(i)) return {};
            s.kind=StepKind::Skip;
        }
        return result;
    }

    StateGraph run() {
        unsigned seeds=0;
        for (unsigned i=root;i<steps.size();++i) seeds+=seed(i);
        if (!seeds || seeds>256) return {};
        cfg=&function_cfg(image,code);
        if (cfg->instructions.size()!=code.ops.size()) return {};
        sites.reserve(code.ops.size());
        for (const auto &[ip,op]:code.ops) {
            const auto pos=sites.size();
            if (cfg->instructions[pos].ip!=ip) return {};
            const bool allow=ordinary(op) && !code.transfers.contains(ip) && !cfg->external(cfg->owner[pos]);
            sites.push_back({&op,none,allow});
        }
        IP previous=0;
        for (unsigned i=root;i<steps.size();++i) {
            if (steps[i].kind==StepKind::Skip) continue;
            if (row(i).rva<previous) return {};
            previous=row(i).rva;
            const auto pos=cfg->index_at(previous);
            if (pos!=none && sites[pos].step==none) sites[pos].step=i;
        }
        std::map<IP,std::vector<Route>> groups;
        // A compiler may peel the first guard out of the loop. Its
        // condition then has a different PC, but the exact cell and
        // every reachable access to it must still pass private_slots.
        std::map<std::tuple<ZydisRegister,std::int64_t,unsigned>,IP> headers;
        const auto header_of=[&](const Route &route) {
            if (route.cells.empty()) return route.header;
            const auto &s=route.cells[0];
            if (!std::ranges::all_of(route.cells,[&](const Slot &slot){return slot==s;})) return route.header;
            return headers.try_emplace(std::tuple{s.base,s.offset,s.bytes},route.header).first->second;
        };
        for (unsigned i=root;i<steps.size() && budget;++i) if (seed(i)) {
            if (auto route=follow(i)) groups[header_of(*route)].push_back(std::move(*route));
        }
        if (!budget || groups.empty()) return {};
        auto try_groups=[&](bool conditional)->StateGraph {
            for (const auto &[header,group]:groups) {
                if (group.size()<3 || std::ranges::count_if(group,[&](const Route &r) {
                        // A rotated private dispatcher can test the latch
                        // beyond every store and branch back to its header.
                        return row(r.seed).rva>header || (!r.cells.empty() && r.backward);
                    })<2) continue;
                if (conditional && std::ranges::none_of(group,[](const Route &r){return r.alternate!=none;}))
                    continue;
                if (auto out=connect(group);!out.steps.empty()) return out;
            }
            return {};
        };
        if (auto graph=try_groups(false);!graph.steps.empty()) return graph;
        IP covered=0;
        for (unsigned i=root;i<steps.size() && budget;++i) {
            if (auto route=follow_choice(i,covered)) {
                if (++seeds>256) return {};
                if (auto it=groups.find(header_of(*route));it!=groups.end()) it->second.push_back(std::move(*route));
            }
        }
        if (budget) return try_groups(true);
        return {};
    }
};
}

StateGraph state_dispatch(const Image &image,const FunctionCode &code,FunctionBody &body,
                          std::span<const std::size_t> ids,std::span<const Step> steps,unsigned root) {
    if (!code.back_edge || !code.partial.empty() || code.overlap || code.fragment || code.windowed ||
        body.split_entry || !code.jumps.empty() || code.switches.size()>1 || code.ops.size()>2048 ||
        code.separate_cleanup || !code.operand_names.empty() || code.ops.empty()) return {};
    if ((!code.bound || code.inferred) && !exported_loop(image,code.ops.begin()->first,code)) return {};
    return Recovery{image,code,body,ids,steps,root}.run();
}
}
