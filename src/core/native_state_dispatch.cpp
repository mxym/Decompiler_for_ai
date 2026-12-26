#include "native_state_dispatch.hpp"
#include "native_use.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <map>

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
           op.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !(op.ins.attributes&prefixes);
}

bool wide(const Operand &arg) { return arg.size==32 || arg.size==64; }
bool immediate(const Operand &arg) { return arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE; }
int number(const Operand &arg) {
    return arg.type==ZYDIS_OPERAND_TYPE_REGISTER ? gpr_number(arg.reg.value) : -1;
}
U mask(unsigned bits) { return ~U{}>>(64-bits); }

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

// Only private, fixed local slots are candidates. Check all instructions,
// including implicit uses and accesses in arms not selected by the trace.
// A passed address, another spelling of a frame access, a partial store or
// a single surviving read prevents removal of the whole group.
bool private_slots(const Image &image,const FunctionCode &code,std::span<const Slot> cells,
                   const std::vector<IP> &removed) {
    if (cells.empty()) return true;
    enum { Prefix, Body, Exit } part=Prefix;
    bool frame=false;
    unsigned allocated=0;
    for (const auto &[ip,op]:code.ops) {
        const auto &ins=op.ins;
        const auto m=ins.mnemonic;
        if (op.non_branch_entry || (ins.attributes&prefixes) ||
            ins.meta.category==ZYDIS_CATEGORY_CALL || op.no_return) return false;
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
            } else if (part==Body && m==ZYDIS_MNEMONIC_ADD && b.imm.value.u==allocated) part=Exit;
            else return false;
            continue;
        }
        if (part==Exit) {
            if (m==ZYDIS_MNEMONIC_POP && !op.incoming && ins.operand_count_visible==1 &&
                number(a)>=0 && a.size==64 && a.reg.value!=ZYDIS_REGISTER_RSP) continue;
            return m==ZYDIS_MNEMONIC_RET && !op.incoming && ip==code.ops.rbegin()->first &&
                   !ins.operand_count_visible && ins.meta.branch_type==ZYDIS_BRANCH_TYPE_NEAR;
        }
        if (m==ZYDIS_MNEMONIC_RET || (part==Prefix && (op.incoming ||
            ins.meta.category==ZYDIS_CATEGORY_COND_BR || ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR))) return false;
        ZydisDecodedOperand all[ZYDIS_MAX_OPERAND_COUNT];
        const auto args=data_operands(image,ip,op,all);
        if (!args.data()) return false;
        for (const auto &arg:args) {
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
            if ((m==ZYDIS_MNEMONIC_BT || m==ZYDIS_MNEMONIC_BTS || m==ZYDIS_MNEMONIC_BTR ||
                 m==ZYDIS_MNEMONIC_BTC) && number(b)>=0) return false;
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
    return false;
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
        value&=mask(arg.size);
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
        if (const auto reg=number(arg);reg>=0 && (valid&(1u<<reg))) return registers[reg]&mask(arg.size);
        if (frame_slot(arg,address_width))
            for (unsigned i=0;i<count;++i) if (slot(arg)==cells[i]) return contents[i];
        return {};
    }
};

struct Flags {
    U left=0,right=0,result=0,sign=0;
    bool ordered=false;
    std::optional<bool> test(ZydisMnemonic m) const {
        if (!sign) return {};
        switch (m) {
        case ZYDIS_MNEMONIC_JZ: return !result;
        case ZYDIS_MNEMONIC_JNZ: return result!=0;
        case ZYDIS_MNEMONIC_JS: return bool(result&sign);
        case ZYDIS_MNEMONIC_JNS: return !(result&sign);
        default: break;
        }
        if (!ordered) return {};
        switch (m) {
        case ZYDIS_MNEMONIC_JB: return left<right;
        case ZYDIS_MNEMONIC_JNB: return left>=right;
        case ZYDIS_MNEMONIC_JBE: return left<=right;
        case ZYDIS_MNEMONIC_JNBE: return left>right;
        case ZYDIS_MNEMONIC_JL: return (left^sign)<(right^sign);
        case ZYDIS_MNEMONIC_JNL: return (left^sign)>=(right^sign);
        case ZYDIS_MNEMONIC_JLE: return (left^sign)<=(right^sign);
        case ZYDIS_MNEMONIC_JNLE: return (left^sign)>(right^sign);
        default: return {};
        }
    }
};

bool evaluate(const FunctionOp &op,Values &values,Flags &flags) {
    const auto &ins=op.ins;
    const auto n=ins.operand_count_visible;
    if (n!=1 && n!=2) return false;
    const auto &a=op.ops[0],&b=op.ops[1];
    const auto m=ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_MOV && n==2) {
        const auto value=values.get(b,ins.address_width);
        return value && values.put(a,ins.address_width,*value);
    }
    if (m==ZYDIS_MNEMONIC_MOVZX && n==2 && number(a)>=0 && number(b)>=0 &&
        b.size==8 && (b.reg.value<ZYDIS_REGISTER_AH || b.reg.value>ZYDIS_REGISTER_BH) &&
        (values.valid&(1u<<number(b))))
        return values.put(a,ins.address_width,values.registers[number(b)]&255);
    const auto x=values.get(a,ins.address_width);
    if (!x) return false;
    const auto bits=mask(a.size);
    U y=0;
    if (n==2) {
        if (immediate(b)) y=b.imm.value.u&bits;
        else if (auto other=values.get(b,ins.address_width)) y=*other;
        else return false;
    }
    U result;
    bool ordered=false;
    if (n==2 && (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_AND ||
                 m==ZYDIS_MNEMONIC_OR || m==ZYDIS_MNEMONIC_XOR)) {
        result=m==ZYDIS_MNEMONIC_OR ? (*x|y) : m==ZYDIS_MNEMONIC_XOR ? (*x^y) : (*x&y);
        flags={result,0,result,U{1}<<(a.size-1),true};
        return m==ZYDIS_MNEMONIC_TEST || values.put(a,ins.address_width,result);
    } else if (n==2 && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB)) {
        result=(*x-y)&bits;
        ordered=true;
    } else if (n==2 && m==ZYDIS_MNEMONIC_ADD) result=(*x+y)&bits;
    else if (n==1 && m==ZYDIS_MNEMONIC_NOT) return values.put(a,ins.address_width,~*x);
    else if (n==1 && m==ZYDIS_MNEMONIC_NEG) {
        result=(0-*x)&bits;
        flags={0,*x,result,U{1}<<(a.size-1),true};
        return values.put(a,ins.address_width,result);
    }
    else if (n==1 && m==ZYDIS_MNEMONIC_INC) result=(*x+1)&bits;
    else if (n==1 && m==ZYDIS_MNEMONIC_DEC) result=(*x-1)&bits;
    else return false;
    flags={*x,y,result,U{1}<<(a.size-1),ordered};
    return m==ZYDIS_MNEMONIC_CMP || values.put(a,ins.address_width,result);
}

// A two-way register assignment can select the next state without a Jcc.
// Keep the condition in both polarities, then trace both literal results
// independently. Nothing here reads memory or assumes an incoming value.
struct Decision {
    Values state[2];
    std::array<std::string,2> tests;
    std::vector<IP> path;
    IP after=0;

    bool assign(const Operand &dst,U no,U yes) {
        return number(dst)>=0 && state[0].put(dst,64,no) && state[1].put(dst,64,yes);
    }
    bool available(const Operand &src) const {
        return number(src)>=0 && enclosing64(src.reg.value)!=ZYDIS_REGISTER_RSP &&
               !(state[0].written&(1u<<number(src)));
    }
    static std::string reg(const Operand &a) { return ZydisRegisterGetString(a.reg.value); }
    bool compare(const FunctionOp &cmp,ZydisMnemonic branch) {
        if (branch==ZYDIS_MNEMONIC_INVALID || !comparison_supported(cmp,branch)) return false;
        const auto &a=cmp.ops[0],&b=cmp.ops[1];
        const auto literal=immediate(b) ? std::optional<U>{b.imm.value.u&mask(a.size)} : std::nullopt;
        const auto rhs=literal ? (*literal<1000 ? std::to_string(*literal) : "0x"+hex_rva(*literal)) : reg(b);
        for (bool take:{false,true}) {
            auto text=comparison_condition(cmp.ins.mnemonic,branch,a.size,reg(a),rhs,literal,!take);
            if (!text) return false;
            tests[take]=std::move(*text);
        }
        return true;
    }
    bool read(const FunctionCode &code,IP start,unsigned &budget) {
        const FunctionOp *cmp=nullptr;
        const Operand *copied=nullptr,*input=nullptr;
        after=start;
        for (auto it=code.ops.find(start);it!=code.ops.end() && path.size()<7 && budget;++it) {
            --budget;
            const auto &[ip,op]=*it;
            if (ip!=after || !ordinary(op) || op.object_inputs[0] || op.object_inputs[1] || code.transfers.contains(ip) ||
                (ip!=start && (op.incoming || op.loop_head))) return false;
            path.push_back(ip);
            after+=op.ins.length;
            const auto &ins=op.ins;
            const auto m=ins.mnemonic;
            const auto n=ins.operand_count_visible;
            const auto &a=op.ops[0],&b=op.ops[1];
            if (!n || number(a)<0 || enclosing64(a.reg.value)==ZYDIS_REGISTER_RSP) return false;

            // A private register copy can supply the input to NEG or a
            // low-bit test. Evaluate the predicate on the original source.
            if (ip==start && m==ZYDIS_MNEMONIC_MOV && n==2 && wide(a) && number(b)>=0 &&
                available(b) && a.size==b.size) {
                copied=&a;
                input=&b;
                continue;
            }
            if (copied && (a.reg.value!=copied->reg.value ||
                (m!=ZYDIS_MNEMONIC_NEG && m!=ZYDIS_MNEMONIC_AND))) return false;
            if (!cmp && m==ZYDIS_MNEMONIC_AND && n==2 && wide(a) && available(a) && immediate(b)) {
                const auto bit=b.imm.value.u&mask(a.size);
                if (!std::has_single_bit(bit)) return false;
                const auto expr=reg(input ? *input : a)+" & "+(bit<=255 ? std::to_string(bit) : "0x"+hex_rva(bit));
                tests={"!("+expr+")",expr};
                return assign(a,0,bit);
            }
            if (!cmp && m==ZYDIS_MNEMONIC_NEG && n==1 && wide(a) && available(a)) {
                const auto next=std::next(it);
                if (next==code.ops.end() || next->first!=after || code.transfers.contains(after)) return false;
                const auto &s=next->second;
                if (!ordinary(s) || s.incoming || s.loop_head || s.ins.mnemonic!=ZYDIS_MNEMONIC_SBB ||
                    s.ins.operand_count_visible!=2 || !wide(s.ops[0]) || number(s.ops[0])<0 ||
                    number(s.ops[1])<0 || s.ops[0].reg.value!=s.ops[1].reg.value) return false;
                path.push_back(after);
                after+=s.ins.length;
                const auto src=reg(input ? *input : a);
                tests={"!"+src,src+" != 0"};
                for (auto &v:state) v.written|=1u<<number(a);
                return assign(s.ops[0],0,mask(s.ops[0].size));
            }
            if (!cmp && (m==ZYDIS_MNEMONIC_TEST || m==ZYDIS_MNEMONIC_CMP) && n==2 &&
                available(a) && (immediate(b) || available(b))) {
                cmp=&op;
                continue;
            }
            if (wide(a) && (!cmp || m==ZYDIS_MNEMONIC_MOV)) {
                if (auto value=direct_gpr_literal(ins,op.ops)) {
                    if (!assign(a,*value,*value)) return false;
                    continue;
                }
            }
            if (!cmp) return false;
            if (ins.meta.category==ZYDIS_CATEGORY_CMOV && n==2 && wide(a) && number(b)>=0) {
                const auto x=state[0].get(a,64),y=state[0].get(b,64);
                return x && y && *x!=*y && compare(*cmp,branch_for_select(m)) && assign(a,*x,*y);
            }
            if (m==ZYDIS_MNEMONIC_SBB && n==2 && wide(a) && number(b)>=0 && a.reg.value==b.reg.value)
                return cmp->ins.mnemonic==ZYDIS_MNEMONIC_CMP && compare(*cmp,ZYDIS_MNEMONIC_JB) &&
                       assign(a,0,mask(a.size));
            if (ins.meta.category!=ZYDIS_CATEGORY_SETCC || n!=1 ||
                (a.reg.value>=ZYDIS_REGISTER_AH && a.reg.value<=ZYDIS_REGISTER_BH) ||
                !compare(*cmp,branch_for_select(m))) return false;
            const auto index=number(a);
            if (state[0].valid&(1u<<index)) {
                for (unsigned k=0;k<2;++k) state[k].registers[index]=(state[k].registers[index]&~U{255})|k;
                return true;
            }
            // SETcc alone leaves the rest of the register unchanged.
            // A MOVZX of that exact byte supplies a full-width state.
            const auto next=std::next(it);
            if (next==code.ops.end() || next->first!=after || code.transfers.contains(after)) return false;
            const auto &ext=next->second;
            if (!ordinary(ext) || ext.incoming || ext.loop_head || ext.ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX ||
                ext.ins.operand_count_visible!=2 || number(ext.ops[1])<0 ||
                ext.ops[1].reg.value!=a.reg.value) return false;
            path.push_back(after);
            after+=ext.ins.length;
            for (auto &v:state) v.written|=1u<<index;
            return assign(ext.ops[0],0,1);
        }
        return false;
    }
};

struct Route {
    unsigned seed,cut,target=none;
    IP header=0;
    std::vector<IP> removed;
    std::vector<Slot> cells;
    unsigned alternate=none;
    std::array<std::string,2> predicates;
};

struct Recovery {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::span<const std::size_t> ids;
    std::span<const Step> steps;
    unsigned root;
    struct Anchor { IP ip; unsigned step; };
    std::vector<Anchor> anchors;
    unsigned budget=8192;

    const BodyRow &row(unsigned i) const { return body.compact_at(ids.empty() ? i : ids[i]); }
    unsigned at(IP ip) const {
        const auto it=std::ranges::lower_bound(anchors,ip,{},&Anchor::ip);
        return it!=anchors.end() && it->ip==ip ? it->step : none;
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

    // A second local initializer between the state write and the header
    // stays visible. Its outgoing edge can change only on a private prefix.
    bool independent(unsigned i,const FunctionOp &op,const Values &values) const {
        if (i==none || steps[i].incoming!=1 || steps[i].kind!=StepKind::Action ||
            row(i).kind!=Kind::Statement || row(i).op!=&op || row(i).compact_count!=1 ||
            row(i).count!=1 || row(i).saved_input || row(i).compact_exit() ||
            op.incoming || op.ins.operand_count_visible!=2) return false;
        const auto &a=op.ops[0],&b=op.ops[1];
        auto other=[&](const Operand &arg) {
            return number(arg)>=0 && wide(arg) && enclosing64(arg.reg.value)!=ZYDIS_REGISTER_RSP &&
                   !(values.written&(1u<<number(arg)));
        };
        if (op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV) return other(a) && table_address(row(i).rva,op);
        if (!immediate(b) && !other(b)) return false;
        if (other(a)) return true;
        if (!frame_slot(a,op.ins.address_width) || !wide(a)) return false;
        for (unsigned k=0;k<values.count;++k)
            if (values.cells[k].base!=a.mem.base || values.cells[k].overlaps(slot(a))) return false;
        return true;
    }

    bool table_address(IP pc,const FunctionOp &op) const {
        if (code.switches.empty() || op.ins.mnemonic!=ZYDIS_MNEMONIC_LEA ||
            op.ins.operand_count_visible!=2 || number(op.ops[0])<0 || op.ops[0].size!=64 ||
            op.ops[0].reg.value==ZYDIS_REGISTER_RSP || op.ops[1].type!=ZYDIS_OPERAND_TYPE_MEMORY ||
            op.ops[1].mem.base!=ZYDIS_REGISTER_RIP) return false;
        const auto &t=code.switches.begin()->second;
        const auto load=code.ops.find(t.table_load);
        return pc<t.table_load && load!=code.ops.end() && load->second.ins.operand_count_visible==2 &&
               load->second.ops[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
               load->second.ops[1].mem.base==op.ops[0].reg.value;
    }

    // The existing table proof supplies the immutable reads and physical
    // slot order. Only the exact load(s) and register arithmetic can vanish.
    std::optional<IP> table(IP start,Values &values,std::vector<IP> &path) {
        if (code.switches.empty()) return {};
        const auto &[ip,t]=*code.switches.begin();
        if (start!=(t.remap_load ? t.remap_load : t.table_load) || t.subscript>=16 ||
            !(values.valid&(1u<<t.subscript)) || t.possible() || t.prefix || t.roots_only) return {};
        const auto idx=values.registers[t.subscript];
        if (idx>=t.targets.size()) return {};
        auto next=start;
        bool loaded=false;
        for (auto it=code.ops.find(start);it!=code.ops.end() && path.size()<96 && budget;++it) {
            --budget;
            const auto &[pc,op]=*it;
            if (pc!=next || !ordinary(op) || code.transfers.contains(pc)) return {};
            path.push_back(pc);
            const auto &ins=op.ins;
            if (pc==ip) {
                if (!loaded || ins.mnemonic!=ZYDIS_MNEMONIC_JMP || ins.operand_count_visible!=1 ||
                    number(op.ops[0])<0) return {};
                return t.targets[static_cast<std::size_t>(idx)];
            }
            const auto &a=op.ops[0],&b=op.ops[1];
            if (ins.operand_count_visible!=2 || number(a)<0 || !wide(a) ||
                enclosing64(a.reg.value)==ZYDIS_REGISTER_RSP) return {};
            if (pc==t.table_load || pc==t.remap_load) {
                if ((ins.mnemonic!=ZYDIS_MNEMONIC_MOV && ins.mnemonic!=ZYDIS_MNEMONIC_MOVZX &&
                     ins.mnemonic!=ZYDIS_MNEMONIC_MOVSXD) || b.type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
                loaded|=pc==t.table_load;
            } else if (ins.mnemonic!=ZYDIS_MNEMONIC_ADD || number(b)<0) return {};
            values.written|=1u<<number(a);
            next+=ins.length;
        }
        return {};
    }

    std::optional<Route> follow(unsigned i) {
        const auto &r=row(i);
        auto it=code.ops.find(r.rva);
        if (it==code.ops.end() || &it->second!=r.op || code.transfers.contains(r.rva)) return {};
        const auto &op=it->second;
        auto literal=direct_gpr_literal(op.ins,op.ops);
        Values values;
        if (!values.put(op.ops[0],op.ins.address_width,literal ? *literal : op.ops[1].imm.value.u)) return {};
        return trace(i,values,r.rva+op.ins.length,{r.rva},true);
    }

    std::optional<Route> follow_choice(unsigned i,IP &covered) {
        const auto &r=row(i);
        if (r.rva<covered || steps[i].kind!=StepKind::Action || !r.op || r.saved_input || r.compact_exit() ||
            r.has_action() || r.projected_calls || r.conditional() || r.kind==Kind::Text) return {};
        // CMP; MOV; MOV; CMOV can have a folded comparison whose row is
        // anchored on the CMOV. Start at the comparison only when the
        // first visible initializer immediately follows it.
        auto start=r.rva;
        const auto op=code.ops.find(start);
        if (op!=code.ops.end() && op!=code.ops.begin() && op->second.ins.mnemonic==ZYDIS_MNEMONIC_MOV) {
            const auto &[pc,prev]=*std::prev(op);
            if (prev.folded && (prev.ins.mnemonic==ZYDIS_MNEMONIC_CMP || prev.ins.mnemonic==ZYDIS_MNEMONIC_TEST) &&
                pc+prev.ins.length==start && at(pc)==none) start=pc;
        }
        Decision branch;
        if (!branch.read(code,start,budget)) return {};
        auto yes=trace(i,branch.state[1],branch.after,branch.path,false);
        if (!yes) return {};
        const auto no=trace(i,branch.state[0],branch.after,std::move(branch.path),false);
        if (!no || no->header!=yes->header || no->target==yes->target) return {};
        yes->alternate=no->target;
        yes->predicates=std::move(branch.tests);
        yes->removed.insert(yes->removed.end(),no->removed.begin(),no->removed.end());
        yes->cells.insert(yes->cells.end(),no->cells.begin(),no->cells.end());
        covered=branch.after;
        return yes;
    }

    std::optional<Route> trace(unsigned i,Values values,IP pc,std::vector<IP> path,bool prefix) {
        Route route{i,i};
        route.removed=std::move(path);
        const bool choice=!prefix;
        Flags flags;
        unsigned length=0,written=0;
        for (unsigned hops=0;hops<96 && budget;++hops) {
            --budget;
            const auto it=code.ops.find(pc);
            if (it==code.ops.end() || !ordinary(it->second) || code.transfers.contains(pc)) break;
            const auto &x=it->second;
            const auto &ins=x.ins;
            const auto m=ins.mnemonic;
            auto next=pc+ins.length;
            if (prefix && hops<4) {
                const auto pos=at(pc);
                if (steps[route.cut].yes==pos && independent(pos,x,values)) {
                    route.cut=pos;
                    pc=next;
                    continue;
                }
            }
            prefix=false;
            bool decision=false;
            if (m==ZYDIS_MNEMONIC_JMP && !x.direct) break;
            if (!code.switches.empty() && (pc==code.switches.begin()->second.table_load ||
                                           pc==code.switches.begin()->second.remap_load)) {
                const auto target=table(pc,values,route.removed);
                if (!target) break;
                decision=true;
                next=*target;
            } else {
                route.removed.push_back(pc);
                if (ins.meta.category==ZYDIS_CATEGORY_COND_BR) {
                    const auto taken=flags.test(m);
                    if (!taken || !x.direct || !x.destination) break;
                    if (*taken) next=*x.direct;
                    decision=true;
                } else if (m==ZYDIS_MNEMONIC_JMP && x.direct && x.destination) next=*x.direct;
                else if (table_address(pc,x)) {
                    const auto bit=1u<<number(x.ops[0]);
                    values.written|=bit;
                    values.valid&=~bit;
                } else if (choice && !route.header && m==ZYDIS_MNEMONIC_MOV &&
                           ins.operand_count_visible==2 && immediate(x.ops[1]) && number(x.ops[0])>=0) {
                    if (!values.put(x.ops[0],ins.address_width,x.ops[1].imm.value.u)) break;
                } else if (m!=ZYDIS_MNEMONIC_NOP && !evaluate(x,values,flags)) break;
            }
            if (decision) {
                if (!route.header) route.header=pc;
                route.target=at(next);
                length=static_cast<unsigned>(route.removed.size());
                written=values.written;
                route.cells.assign(values.cells.begin(),values.cells.begin()+values.count);
                if (next==pc || !x.direct) break;
            }
            pc=next;
        }
        if (route.target==none || route.target==i || !length) return {};
        route.removed.resize(length);
        const auto target=row(route.target).rva;
        const auto arm=code.ops.find(target);
        if (arm==code.ops.end() || flags_live_before(arm->second)) return {};
        while (written) {
            const auto reg=static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+std::countr_zero(written));
            if (!dead_after_dispatch(image,code,target,reg)) return {};
            written&=written-1;
        }
        return route;
    }

    // A literal return on the impossible default is the only independent
    // arm we may drop. In particular, calls, other predicates, memory
    // writes and annotated transfers cannot disappear as dead cases.
    bool default_exit(unsigned i) const {
        const auto &r=row(i);
        if ((r.kind!=Kind::Statement && r.kind!=Kind::ReturnValue) ||
            !r.op || r.saved_input || r.compact_count!=1 || r.count!=1 || !ordinary(*r.op) ||
            code.transfers.contains(r.rva)) return false;
        const auto it=code.ops.find(r.rva);
        if (it==code.ops.end() || &it->second!=r.op) return false;
        const auto &op=*r.op;
        if (steps[i].kind==StepKind::Jump) return true;
        if (r.compact_exit() && op.ins.mnemonic==ZYDIS_MNEMONIC_JMP && op.destination &&
            op.destination->ins.mnemonic==ZYDIS_MNEMONIC_RET && !op.destination->ins.operand_count_visible)
            return true;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_RET && !op.ins.operand_count_visible) return true;
        if (op.ins.operand_count_visible!=2 || number(op.ops[0])!=0 || !wide(op.ops[0])) return false;
        return direct_gpr_literal(op.ins,op.ops).has_value() ||
               (op.ins.mnemonic==ZYDIS_MNEMONIC_OR && immediate(op.ops[1]) &&
                (op.ops[1].imm.value.u&mask(op.ops[0].size))==mask(op.ops[0].size));
    }

    StateGraph connect(std::span<const Route> routes) const {
        StateGraph result;
        auto &out=result.steps;
        out.assign(steps.begin(),steps.end());
        std::vector<IP> removed;
        std::vector<Slot> cells;
        std::vector<unsigned> targets;
        for (const auto &r:routes) {
            auto &s=out[r.seed];
            if (r.alternate==none) s.kind=StepKind::Jump;
            else {
                s.kind=StepKind::Test;
                s.no=r.alternate;
                s.compound=static_cast<unsigned>(result.predicates.size());
                result.predicates.push_back(r.predicates);
                targets.push_back(r.alternate);
            }
            s.redirected=true;
            out[r.cut].yes=r.target;
            out[r.cut].redirected=true;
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
        if (cells.size()>8 || !private_slots(image,code,cells,removed)) return {};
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
        anchors.reserve(steps.size());
        for (unsigned i=root;i<steps.size();++i) {
            if (steps[i].kind==StepKind::Skip) continue;
            if (!anchors.empty() && anchors.back().ip>row(i).rva) return {};
            anchors.push_back({row(i).rva,i});
        }
        std::map<IP,std::vector<Route>> groups;
        for (unsigned i=root;i<steps.size() && budget;++i) if (seed(i)) {
            if (auto route=follow(i)) groups[route->header].push_back(std::move(*route));
        }
        if (!budget || groups.empty()) return {};
        auto try_groups=[&](bool conditional)->StateGraph {
            for (const auto &[header,group]:groups) {
                if (group.size()<3 || std::ranges::count_if(group,[&](const Route &r) {
                        return row(r.seed).rva>header;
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
                if (auto it=groups.find(route->header);it!=groups.end()) it->second.push_back(std::move(*route));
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
