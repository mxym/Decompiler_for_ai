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

// The only simulated values originate at one literal write. Copies,
// translations and comparisons operate at the instruction's actual width.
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
    const auto x=values.get(a,ins.address_width);
    if (!x) return false;
    const auto bits=mask(a.size);
    U y=n==2 && immediate(b) ? b.imm.value.u&bits : 0;
    U result;
    bool ordered=false;
    if (n==2 && m==ZYDIS_MNEMONIC_TEST && number(a)>=0 && number(b)==number(a)) {
        result=*x;
        ordered=true;
    } else if (n==2 && immediate(b) && (m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_SUB)) {
        result=(*x-y)&bits;
        ordered=true;
    } else if (n==2 && immediate(b) && m==ZYDIS_MNEMONIC_ADD) result=(*x+y)&bits;
    else if (n==1 && m==ZYDIS_MNEMONIC_INC) result=(*x+1)&bits;
    else if (n==1 && m==ZYDIS_MNEMONIC_DEC) result=(*x-1)&bits;
    else return false;
    flags={*x,y,result,U{1}<<(a.size-1),ordered};
    return m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST || values.put(a,ins.address_width,result);
}

struct Route {
    unsigned seed,cut,target=none;
    IP header=0;
    std::vector<IP> removed;
    std::vector<Slot> cells;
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
            op.incoming || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV || op.ins.operand_count_visible!=2) return false;
        const auto &a=op.ops[0],&b=op.ops[1];
        auto other=[&](const Operand &arg) {
            return number(arg)>=0 && wide(arg) && enclosing64(arg.reg.value)!=ZYDIS_REGISTER_RSP &&
                   !(values.written&(1u<<number(arg)));
        };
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
        Route route{i,i};
        Flags flags;
        route.removed.push_back(r.rva);
        auto pc=r.rva+op.ins.length;
        bool prefix=true;
        unsigned length=0,written=0;
        for (unsigned hops=0;hops<96 && budget;++hops) {
            --budget;
            it=code.ops.find(pc);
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
            if (!dead_from(image,code,target,reg)) return {};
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

    std::vector<Step> connect(std::span<const Route> routes) const {
        std::vector<Step> out(steps.begin(),steps.end());
        std::vector<IP> removed;
        std::vector<Slot> cells;
        std::vector<unsigned> targets;
        for (const auto &r:routes) {
            auto &s=out[r.seed];
            s.kind=StepKind::Jump;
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
                (s.kind!=StepKind::Jump && std::binary_search(removed.begin(),removed.end(),row(i).rva))) return {};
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
        return out;
    }

    std::vector<Step> run() {
        unsigned seeds=0;
        for (unsigned i=root;i<steps.size();++i) seeds+=seed(i);
        if (seeds<3 || seeds>256) return {};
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
        if (!budget) return {};
        for (const auto &[header,group]:groups) {
            if (group.size()<3 || std::ranges::count_if(group,[&](const Route &r) {
                    return row(r.seed).rva>header;
                })<2) continue;
            if (auto out=connect(group);!out.empty()) return out;
        }
        return {};
    }
};
}

std::vector<Step> state_dispatch(const Image &image,const FunctionCode &code,FunctionBody &body,
                                std::span<const std::size_t> ids,std::span<const Step> steps,unsigned root) {
    if (!code.back_edge || !code.partial.empty() || code.overlap || code.fragment || code.windowed ||
        body.split_entry || !code.jumps.empty() || code.switches.size()>1 || code.ops.size()>2048 ||
        !code.bound || code.inferred || code.separate_cleanup || !code.operand_names.empty()) return {};
    return Recovery{image,code,body,ids,steps,root}.run();
}
}
