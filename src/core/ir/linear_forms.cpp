#include "local_expressions.hpp"
#include "../native_abi_summary.hpp"
#include "../native_abi.hpp"
#include "../native_function.hpp"
#include "../native_micro_ir.hpp"
#include <bit>

namespace dfa::native::ir {
namespace {
using Word=std::uint64_t;
using U32=std::uint32_t;
using Arg=ZydisDecodedOperand;
using Column=std::array<Word,LinearLimits::columns>;
using Kind=BodyRowKind;
// Linear combination of whole-word Boolean functions and a constant,
// modulo 2^width. A column evaluates an assignment of 0 or all ones to
// each input. For a general input, select one column per bit and sum
// -column[pattern] * 2^bit. This reconstructs even the constant term
// because -sum(2^bit) == 1. Thus column equality is an identity proof.
// Bitwise operators on arithmetic results would violate this invariant.
struct Value {
    Column values{};
    bool boolean=false;
};
bool plain(const FunctionOp &op) {
    const auto &ins=op.ins;
    return !op.incoming && !op.guard && !op.guard_end && !op.non_branch_entry && !op.indirect_entry &&
        !op.loop_head && !op.loop_latch && !op.folded && !op.names && !op.fixed_index &&
        !op.object_inputs[0] && !op.object_inputs[1] && !op.inline_guard &&
        ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && ins.address_width==64 &&
        !(ins.attributes&(ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|
                          ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_BND));
}
bool eligible(const BodyRow &row) {
    return (row.kind==Kind::Statement || row.kind==Kind::Expression || row.kind==Kind::Update ||
            row.kind==Kind::Assembly || row.kind==Kind::ShortAssembly) &&
           row.count && row.op && !row.compact_exit() && !row.result_bits && !row.source_rows &&
           !row.saved_input && !row.preview_input && !row.late_preview && !row.projected_calls &&
           row.region==RegionForm::None;
}
using Name=std::string;
struct Linear {
    std::array<Value,16> current{};
    std::array<Column,LinearLimits::inputs> vars{};
    std::array<unsigned,LinearLimits::inputs> ids{};
    unsigned count=0,inputs=0,defined=0,assigned=0,last=0,bits=0;
    unsigned flags=0,boolean_ops=0,arithmetic=0;
    Word mask=0;
    bool valid=true;
    const AbiDescriptor *abi=nullptr;
    Value input(int id) {
        if (id<0 || id>=16 || id==4) {valid=false;return {};}
        if (defined&(1u<<id)) return current[id];
        if (inputs==ids.size()) {valid=false;return {};}
        auto &value=current[id];
        value.boolean=true;
        for (unsigned i=0;i<value.values.size();++i) value.values[i]=((i>>inputs)&1) ? mask : 0;
        ids[inputs]=unsigned(id);
        vars[inputs++]=value.values;
        defined|=1u<<id;
        return value;
    }
    Value operand(const Arg &arg) {
        if (arg.type==ZYDIS_OPERAND_TYPE_REGISTER && arg.size==bits) return input(gpr_number(arg.reg.value));
        if (arg.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            const Word value=arg.imm.value.u&mask;
            // Preserve literal annotations and symbolic constants on
            // the ordinary path. No mixed-bit mask enters a Boolean op.
            if (value<=8 || value==mask) {
                Value v;
                v.values.fill(value);
                v.boolean=!value || value==mask;
                return v;
            }
        }
        valid=false;
        return {};
    }
    bool append(const Image &image,const FunctionCode &code,U32 ip,const FunctionOp &op) {
        if (!plain(op) || count>=LinearLimits::operations || !op.ins.operand_count_visible ||
            code.transfers.contains(ip) || code.intersects_dispatch(ip,std::uint64_t(ip)+op.ins.length)) return false;
        const auto &dst=op.ops[0];
        if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || (dst.size!=32 && dst.size!=64)) return false;
        const int id=gpr_number(dst.reg.value);
        if (id<0 || id>=16 || id==4 || (bits && bits!=dst.size)) return false;
        bits=dst.size;
        mask=bits==64 ? UINT64_MAX : UINT32_MAX;
        const auto m=op.ins.mnemonic;
        const auto n=op.ins.operand_count_visible;
        Value v;
        if (n==2 && m==ZYDIS_MNEMONIC_MOV) v=operand(op.ops[1]);
        else if (n==2 && m==ZYDIS_MNEMONIC_LEA) {
            const auto &a=op.ops[1];
            if (a.type!=ZYDIS_OPERAND_TYPE_MEMORY || a.mem.type!=ZYDIS_MEMOP_TYPE_AGEN ||
                a.mem.disp.value || a.mem.index==ZYDIS_REGISTER_NONE || !a.mem.scale) return false;
            // Truncating an address sum to 32 bits is itself a ring map.
            if (a.mem.base!=ZYDIS_REGISTER_NONE) v=input(gpr_number(a.mem.base));
            const auto index=input(gpr_number(a.mem.index));
            for (unsigned i=0;i<v.values.size();++i)
                v.values[i]=(v.values[i]+index.values[i]*a.mem.scale)&mask;
            v.boolean=false;
            ++arithmetic;
        } else if (n==1 && (m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_NOT)) {
            v=input(id);
            for (auto &x:v.values) x=(m==ZYDIS_MNEMONIC_NEG ? 0-x : ~x)&mask;
            if (m==ZYDIS_MNEMONIC_NEG) {v.boolean=false;++arithmetic;}
            else ++boolean_ops;
        } else if (n==2 && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_AND || m==ZYDIS_MNEMONIC_OR ||
                            m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD)) {
            v=input(id);
            const auto rhs=operand(op.ops[1]);
            const bool sum=m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_ADD;
            if (!sum && (!v.boolean || !rhs.boolean)) return false;
            for (unsigned i=0;i<v.values.size();++i) {
                auto &x=v.values[i];
                const auto y=rhs.values[i];
                if (sum) x=(m==ZYDIS_MNEMONIC_ADD ? x+y : x-y)&mask;
                else x=m==ZYDIS_MNEMONIC_XOR ? x^y : m==ZYDIS_MNEMONIC_AND ? x&y : x|y;
            }
            v.boolean=!sum;
            if (sum) ++arithmetic;
            else ++boolean_ops;
        } else if (n==3 && m==ZYDIS_MNEMONIC_IMUL && op.ops[2].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) {
            v=operand(op.ops[1]);
            const auto k=operand(op.ops[2]);
            for (auto &x:v.values) x=(x*k.values[0])&mask;
            v.boolean=false;
            ++arithmetic;
        } else return false;
        if (!valid) return false;
        const auto micro=micro_op(image,code,ip,op);
        if (!micro || micro.gpr(id).replaced!=UINT64_MAX || micro.flags().read) return false;
        flags|=micro.flags().written;
        defined|=1u<<id;
        assigned|=1u<<id;
        last=unsigned(id);
        current[id]=v;
        ++count;
        return true;
    }
    Name reg(unsigned id) const {
        if (abi) return "arg"+std::to_string(abi->ordinal(id)+1);
        return ZydisRegisterGetString(static_cast<ZydisRegister>((bits==32 ? ZYDIS_REGISTER_EAX : ZYDIS_REGISTER_RAX)+id));
    }
    Name simple(const Column &f) const {
        const auto matches=[&](auto expression) {
            for (unsigned k=0;k<(1u<<inputs);++k) if ((expression(k)&mask)!=f[k]) return false;
            return true;
        };
        if (matches([](unsigned){return Word{};})) return "0";
        for (unsigned a=0;a<inputs;++a) {
            const auto &x=vars[a];
            if (f==x) return reg(ids[a]);
            if (matches([&](unsigned k){return ~x[k];})) return "~"+reg(ids[a]);
            if (matches([&](unsigned k){return 0-x[k];})) return "-"+reg(ids[a]);
        }
        for (unsigned a=0;a<inputs;++a) for (unsigned b=0;b<inputs;++b) {
            const auto &x=vars[a],&y=vars[b];
            const auto expr=[&](char c){return reg(ids[a])+c+reg(ids[b]);};
            if (matches([&](unsigned k){return x[k]+y[k];})) return expr('+');
            if (matches([&](unsigned k){return x[k]-y[k];})) return expr('-');
            if (matches([&](unsigned k){return x[k]^y[k];})) return expr('^');
            if (matches([&](unsigned k){return x[k]&y[k];})) return expr('&');
            if (matches([&](unsigned k){return x[k]|y[k];})) return expr('|');
            if (matches([&](unsigned k){return (x[k]&y[k])*2;})) return "2*("+expr('&')+")";
        }
        return {};
    }
    Name render(unsigned live) const {
        if (!boolean_ops || !arithmetic || count<3 || inputs<2 || count<=unsigned(std::popcount(live))+1)
            return {};
        Name lhs,rhs;
        for (;live;live&=live-1) {
            const auto id=unsigned(std::countr_zero(live));
            const auto value=simple(current[id].values);
            if (value.empty()) return {};
            if (!lhs.empty()) {lhs+=',';rhs+=',';}
            lhs+=reg(id);
            rhs+=value;
        }
        return lhs.find(',')!=Name::npos ? "("+lhs+")=("+rhs+");" : lhs+"="+rhs+";";
    }
};

// Only discard a temporary when the next non-faulting register
// instruction fully replaces it before observing any physical bit.
unsigned needed(const Image &image,const FunctionCode &code,U32 pc,const Linear &formula) {
    auto live=formula.assigned;
    const auto it=code.ops.find(pc);
    if (it==code.ops.end()) return live;
    const auto &op=it->second;
    if (!plain(op) || op.ins.operand_count_visible!=2 || op.ins.mnemonic!=ZYDIS_MNEMONIC_MOV ||
        op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        (op.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER && op.ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return live;
    const auto id=gpr_number(op.ops[0].reg.value);
    if (id<0 || id>=16 || unsigned(id)==formula.last) return live;
    const auto inst=micro_op(image,code,pc,op);
    if (inst && !inst.gpr(id).read && inst.gpr(id).replaced==UINT64_MAX) live&=~(1u<<id);
    return live;
}
}

// A verified pure leaf already has a scalar return contract. Use that
// contract to project the result alone, retaining the existing PC map.
void linear_result(const Image &image,const FunctionCode &code,U32 entry,unsigned width,std::string &value) {
    if (image.is_macho() || image.legacy_text || image.project || code.automatic_types || code.ops.size()<4 ||
        code.ops.size()>LinearLimits::operations+1 || code.cfg_eh || code.apx || code.overlap ||
        !code.partial.empty() || code.resume_rva || code.ops.rbegin()->second.ins.mnemonic!=ZYDIS_MNEMONIC_RET) return;
    Linear f;
    auto pc=entry;
    for (const auto &[ip,op]:code.ops) {
        if (ip!=pc) return;
        if (ip==code.ops.rbegin()->first) break;
        if (!f.append(image,code,ip,op)) return;
        pc+=op.ins.length;
    }
    if (!(f.assigned&1) || !f.boolean_ops || !f.arithmetic || f.inputs<2 || (width && width!=f.bits)) return;
    f.abi=&abi_at(image,entry);
    for (unsigned j=0;j<f.inputs;++j) if (f.abi->ordinal(f.ids[j])<0) return;
    auto text=f.simple(f.current[0].values);
    if (text.empty()) return;
    text="u"+std::to_string(f.bits)+"("+text+")";
    if (text.size()<value.size()) value=std::move(text);
}

void linear_expressions(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (code.cfg_eh || code.apx || code.resume_rva || body.split_entry || !code.local_dispatch_closed()) return;
    const auto &rows=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    AbiBudget budget{LinearLimits::work};
    std::vector<BodyRow> out;
    for (std::size_t i=0;i<rows.size();++i) {
        const auto &head=rows[i];
        Name best;
        std::size_t end=i;
        unsigned ops=0;
        if (eligible(head) && budget.remaining) {
            Linear formula;
            auto it=code.ops.find(head.rva);
            auto pc=head.rva;
            for (auto j=i;j<rows.size() && formula.count<LinearLimits::operations;++j) {
                const auto &row=rows[j];
                if (row.rva!=pc || row.indented!=head.indented || !eligible(row) ||
                    (row.count>1 && row.kind!=Kind::Expression && row.kind!=Kind::Update)) break;
                const FunctionOp *last=nullptr;
                for (unsigned k=0;k<row.count;++k,++it) {
                    if (it==code.ops.end() || it->first!=pc || !budget.spend() ||
                        !formula.append(image,code,pc,it->second)) {last=nullptr;break;}
                    last=&it->second;
                    pc+=last->ins.length;
                }
                if (!last) break;
                if (j==i || (last->live_flags_after&formula.flags) || !formula.boolean_ops || !formula.arithmetic)
                    continue;
                auto text=formula.render(needed(image,code,pc,formula));
                if (text.empty()) continue;
                end=j;
                ops=formula.count;
                best=std::move(text);
            }
        }
        if (end!=i) {
            if (out.empty()) {
                out.reserve(rows.size());
                out.insert(out.end(),rows.begin(),rows.begin()+i);
            }
            auto &folded=out.emplace_back(head);
            folded.kind=Kind::Expression;
            folded.count=static_cast<std::uint8_t>(ops);
            folded.compact_count=1;
            folded.text=std::move(best);
            i=end;
        } else if (!out.empty()) out.push_back(head);
    }
    if (!out.empty()) body.ordered_rows=std::move(out);
}
} // namespace dfa::native::ir
