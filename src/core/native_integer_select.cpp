#include "native_integer_select.hpp"
#include "native_use.hpp"
#include <algorithm>
#include <array>
#include <numeric>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using Operand=ZydisDecodedOperand;
using U=std::uint64_t;
constexpr auto prefixes=ZYDIS_ATTRIB_HAS_LOCK | ZYDIS_ATTRIB_HAS_BND | ZYDIS_ATTRIB_HAS_NOTRACK |
                        ZYDIS_ATTRIB_HAS_SEGMENT | ZYDIS_ATTRIB_HAS_REP | ZYDIS_ATTRIB_HAS_REPE |
                        ZYDIS_ATTRIB_HAS_REPNE;

bool gpr(const Operand &a) {
    return a.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(a.reg.value)>=0 &&
           enclosing64(a.reg.value)!=ZYDIS_REGISTER_RSP;
}
bool imm(const Operand &a) { return a.type==ZYDIS_OPERAND_TYPE_IMMEDIATE; }
U mask(unsigned bits) { return ~U{}>>(64-bits); }
std::string reg(const Operand &a) { return ZydisRegisterGetString(a.reg.value); }
std::string integer(U v) { return v<1000 ? std::to_string(v) : "0x"+hex_rva(v); }
std::string literal(U v,unsigned bits) {
    if (v==mask(bits)) return "-1";
    return v<=255 ? std::to_string(v) : "0x"+hex_rva(v);
}

struct Line {
    std::string text;
    unsigned count;
    bool keep_copy=false;
};
struct Capture {
    BodyRow saved,branch;
    unsigned distance;
};

// A conditional write has two values at each step. Keep those values at
// the width actually written, including x86-64's zero extension on a
// dword write. A narrower write that would leave old high bits is not a
// replacement unless the subregister matches exactly.
struct Results {
    const Operand *output;
    std::array<U,2> values;

    bool update(const FunctionOp &op) {
        if (op.live_flags_after || !op.ins.operand_count_visible || !gpr(op.ops[0])) return false;
        const auto &a=op.ops[0];
        if (a.reg.value!=output->reg.value && !(a.size>=32 && output->size>=32 &&
            enclosing64(a.reg.value)==enclosing64(output->reg.value))) return false;
        const auto m=op.ins.mnemonic;
        const bool unary=m==ZYDIS_MNEMONIC_NOT || m==ZYDIS_MNEMONIC_NEG ||
                         m==ZYDIS_MNEMONIC_INC || m==ZYDIS_MNEMONIC_DEC;
        if (!unary && (op.ins.operand_count_visible!=2 || !imm(op.ops[1]))) return false;
        const auto b=unary ? 0 : op.ops[1].imm.value.u;
        for (auto &v:values) {
            switch (m) {
            case ZYDIS_MNEMONIC_NOT: v=~v; break;
            case ZYDIS_MNEMONIC_NEG: v=0-v; break;
            case ZYDIS_MNEMONIC_INC: ++v; break;
            case ZYDIS_MNEMONIC_DEC: --v; break;
            case ZYDIS_MNEMONIC_AND: v&=b; break;
            case ZYDIS_MNEMONIC_OR:  v|=b; break;
            case ZYDIS_MNEMONIC_XOR: v^=b; break;
            case ZYDIS_MNEMONIC_ADD: v+=b; break;
            case ZYDIS_MNEMONIC_SUB: v-=b; break;
            default: return false;
            }
            v&=mask(a.size);
        }
        output=&a;
        return true;
    }
};

bool plain(const FunctionOp &x) {
    return !x.names && !x.non_branch_entry && !x.folded && !x.no_return && !x.remote_label &&
           x.ins.encoding==ZYDIS_INSTRUCTION_ENCODING_LEGACY && !(x.ins.attributes&prefixes);
}
}

std::optional<std::string> register_condition(const FunctionOp &cmp,ZydisMnemonic branch,bool inverse) {
    const auto &a=cmp.ops[0],&b=cmp.ops[1];
    if ((cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
        cmp.ins.operand_count_visible!=2 || cmp.object_inputs[0] || cmp.object_inputs[1] ||
        !gpr(a) || (!imm(b) && !gpr(b)) || branch==ZYDIS_MNEMONIC_INVALID ||
        !comparison_supported(cmp,branch)) return {};
    const auto value=imm(b) ? std::optional<U>{b.imm.value.u&mask(a.size)} : std::nullopt;
    auto left=reg(a),right=value ? integer(*value) : reg(b);
    if (branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ) {
        const bool zero=(branch==ZYDIS_MNEMONIC_JZ)!=inverse;
        if (cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST && left!=right) {
            auto bits=left+" & "+right;
            return zero ? "!("+bits+")" : bits;
        }
        if (cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST || value==0) return zero ? "!"+left : left;
    }
    return comparison_condition(cmp.ins.mnemonic,branch,a.size,std::move(left),std::move(right),value,inverse);
}

// An earlier destination cannot feed an address or source evaluated
// later in a group. A load must remain an eager, ordered read.
std::string scalar_source(const FunctionOp &x,const Operand &v,unsigned written,bool implied) {
    const auto independent=[&](ZydisRegister r) {
        const auto id=gpr_number(r);
        return id>=0 && !(written&(1u<<id));
    };
    if (gpr(v) && independent(v.reg.value)) return reg(v);
    if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_MEM ||
        x.fixed_index || x.ins.address_width!=64 || !independent(v.mem.base) ||
        (v.mem.segment!=ZYDIS_REGISTER_DS && v.mem.segment!=ZYDIS_REGISTER_SS)) return {};
    auto address=std::string("[")+ZydisRegisterGetString(v.mem.base);
    if (v.mem.index!=ZYDIS_REGISTER_NONE) {
        if (!independent(v.mem.index)) return {};
        address+="+";
        address+=ZydisRegisterGetString(v.mem.index);
        if (v.mem.scale>1) address+="*"+std::to_string(v.mem.scale);
    }
    const auto d=v.mem.disp.value;
    if (d) address+=(d<0 ? "-" : "+")+integer(d<0 ? 0-static_cast<U>(d) : static_cast<U>(d));
    return (implied ? "" : "mem"+std::to_string(v.size))+address+"]";
}

namespace {
struct Rows {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::span<const std::size_t> ids;
    std::size_t first,size;

    const BodyRow &row(unsigned n) const { return body.compact_at(ids.empty() ? first+n : ids[first+n]); }
    std::optional<BodyRow> branch(unsigned distance,const BodyRow *previous,bool &single_loop) const {
        if (first+distance>=size) return {};
        const auto &test=row(distance);
        if (!test.conditional()) return {};
        const bool gate=test.region==RegionForm::If || test.region==RegionForm::Taken ||
            (test.region==RegionForm::None && test.op->guard && !test.op->inline_guard);
        if (gate && !test.has_action() && first+distance+2<size) {
            const auto &arm=row(distance+1),&end=row(distance+2);
            if (arm.indented==test.indented+1 && end.kind==Kind::Text && end.text=="}" &&
                end.indented==test.indented) {
                // Leave a single call or assembly action attached to its
                // guard. Its kind identifies a focused site or supplies
                // the inline-assembly marker in the surrounding scope.
                if (arm.projected_calls || arm.kind==Kind::CallSetup || arm.kind==Kind::ForwardCall ||
                    arm.kind==Kind::Assembly || arm.kind==Kind::ShortAssembly ||
                    (arm.op && arm.op->ins.meta.category==ZYDIS_CATEGORY_CALL)) return {};
            }
        }
        // A scan may consist solely of the load, pointer step and
        // back edge. Consume its own opening row only when the back
        // edge has exactly this destination and no other user.
        const auto &head=row(0);
        single_loop=distance==2 && previous && previous->kind==Kind::Text && previous->text=="do {" &&
            !previous->op && !previous->projected_calls && !previous->saved_input &&
            previous->rva==head.rva && previous->indented==test.indented &&
            !head.compact_label && head.op->incoming==1 && test.op->destination==head.op &&
            test.op->direct==head.rva && !test.has_action() && !test.op->inline_guard &&
            (test.region==RegionForm::Latch || (test.region==RegionForm::None && test.op->loop_latch));
        return compact_flag_branch(image,code,body,head,test,distance==2 ? &row(1) : nullptr,single_loop);
    }
    // Never cross a visible label or another entry. The layout may have
    // rotated the loop or grouped rows: also check the physical addresses.
    const FunctionOp *get(unsigned n) const {
        if (first+n>=size) return nullptr;
        const auto &r=row(n);
        if (!r.op || (r.kind!=Kind::Assembly && r.kind!=Kind::Statement && r.kind!=Kind::ShortAssembly) ||
            r.count!=1 || r.compact_count!=1 || r.saved_input || r.preview_input || r.late_preview ||
            r.compact_exit() || r.projected_calls || r.region!=RegionForm::None ||
            r.indented!=row(0).indented || code.transfers.contains(r.rva)) return nullptr;
        const auto &x=*r.op;
        if (!plain(x)) return nullptr;
        if (n && (r.compact_label || x.incoming || x.loop_head ||
                  r.rva!=row(n-1).rva+row(n-1).op->ins.length)) return nullptr;
        return &x;
    }

    // A loop can acquire its latch only during graph layout. Capture
    // the decision at the original comparison if the scheduled moves
    // below it replace its inputs or would reorder memory accesses.
    std::optional<Capture> capture() const {
        const auto *cmp=get(0);
        if (!cmp || cmp->ins.operand_count_visible!=2 || first+2>=size ||
            (cmp->ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp->ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
            (cmp->incoming && !row(0).compact_label) ||
            cmp->object_inputs[0] || cmp->object_inputs[1]) return {};
        for (unsigned i=1;i<=5 && first+i<size;++i) {
            const auto &next=row(i);
            if (!next.conditional()) {
                const auto *op=get(i);
                if (!op || next.kind!=Kind::Statement || op->ins.operand_count_visible!=2) return {};
                const auto m=op->ins.mnemonic;
                if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSX &&
                    m!=ZYDIS_MNEMONIC_MOVSXD && m!=ZYDIS_MNEMONIC_LEA) return {};
                continue;
            }
            if (i<2 || (next.region!=RegionForm::Latch && next.region!=RegionForm::LatchUnless) ||
                next.kind!=Kind::Condition || next.count!=1 || next.compact_count!=1 || next.has_action() ||
                next.compact_label || next.saved_input || next.preview_input || next.late_preview ||
                next.projected_calls || next.rva!=row(i-1).rva+row(i-1).op->ins.length ||
                next.indented+1!=row(0).indented || code.transfers.contains(next.rva)) return {};
            const auto &jump=*next.op;
            const auto j=jump.ins.mnemonic;
            if (!plain(jump) || jump.incoming || jump.loop_head || jump.loop_latch || jump.inline_guard ||
                jump.live_flags_after || !jump.direct || !jump.destination || jump.exit_import ||
                jump.comparisons || jump.compare_back || jump.tests_result || jump.pair!=FunctionOp::Single ||
                (j!=ZYDIS_MNEMONIC_JZ && j!=ZYDIS_MNEMONIC_JNZ)) return {};
            if (code.automatic_types && code.automatic_types->description().find("cond")!=std::string_view::npos)
                return {};
            auto branch=next;
            branch.kind=Kind::FlagCondition;
            branch.text.clear();
            // Use the original comparison renderer, including its access
            // width and storage spelling. A single-row FlagCondition uses
            // the nonzero predicate, inverted by the layout when needed.
            branch.count=static_cast<std::uint8_t>(i+1);
            auto expr=branch_expression(image,code,branch,j==ZYDIS_MNEMONIC_JNZ,nullptr);
            if (expr.empty()) return {};
            branch.count=1;
            const auto &head=row(0);
            const auto prefix=head.compact_label ? "L"+hex_rva(head.rva)+": " : std::string{};
            return Capture{{.rva=head.rva,.kind=Kind::Text,.indented=head.indented,.op=nullptr,
                            .text=prefix+"cond="+expr},std::move(branch),i};
        }
        return {};
    }

    // CMOV reads memory on both outcomes and even a false dword
    // selection clears its high half. Keep the operation explicit, with
    // one predicate for adjacent moves of exactly the same polarity.
    std::optional<Line> choices(const FunctionOp &cmp) const {
        const auto *op=get(1);
        if (!op || op->ins.meta.category!=ZYDIS_CATEGORY_CMOV) return {};
        const auto m=op->ins.mnemonic;
        const auto branch=branch_for_select(m);
        const auto cond=register_condition(cmp,branch);
        if (!cond) return {};
        // Explicit signedness costs a cast on each register compared.
        // Keep short runs where those casts outweigh the shared test.
        const auto casts=branch==ZYDIS_MNEMONIC_JZ || branch==ZYDIS_MNEMONIC_JNZ ? 0u :
                         cmp.ins.mnemonic==ZYDIS_MNEMONIC_CMP && gpr(cmp.ops[1]) ? 2u : 1u;
        unsigned written=0;
        auto text="cmov("+*cond+") ";
        for (unsigned n=1;n<=6;++n) {
            if (n>1) op=get(n);
            if (!op || op->ins.mnemonic!=m || op->ins.operand_count_visible!=2 ||
                op->object_inputs[0] || op->object_inputs[1]) return {};
            const auto &dst=op->ops[0],&src=op->ops[1];
            if (!gpr(dst) || dst.size!=src.size) return {};
            const auto bit=1u<<gpr_number(dst.reg.value);
            if (written&bit) return {};
            const auto value=scalar_source(*op,src,written,true);
            if (value.empty()) return {};
            written|=bit;
            if (n>1) text+=",";
            text+=reg(dst)+"="+value;
            if (!op->live_flags_after) {
                if (n<=casts || (n==1 && gpr(src))) return {};
                return Line{std::move(text),n+1};
            }
        }
        return {};
    }

    // NEG sets SF from the truncated result. For INT_MIN the result
    // remains negative and both candidates have the same bit pattern.
    // Express the mathematical magnitude in the unsigned result width.
    std::optional<Line> magnitude(const FunctionOp &copy) const {
        if (copy.ins.operand_count_visible!=2 || !gpr(copy.ops[0]) || !gpr(copy.ops[1])) return {};
        const auto &tmp=copy.ops[0],&src=copy.ops[1];
        if (tmp.size<32 || tmp.size!=src.size || tmp.reg.value==src.reg.value) return {};
        const auto *neg=get(1);
        if (!neg || neg->ins.mnemonic!=ZYDIS_MNEMONIC_NEG || !gpr(neg->ops[0]) ||
            neg->ops[0].reg.value!=tmp.reg.value) return {};
        const auto *choose=get(2);
        if (!choose || choose->ins.meta.category!=ZYDIS_CATEGORY_CMOV || choose->live_flags_after ||
            !gpr(choose->ops[0]) || !gpr(choose->ops[1])) return {};
        const auto &out=choose->ops[0],&in=choose->ops[1];
        if (choose->ins.mnemonic==ZYDIS_MNEMONIC_CMOVS) {
            if (out.reg.value!=tmp.reg.value || in.reg.value!=src.reg.value) return {};
        } else if (choose->ins.mnemonic==ZYDIS_MNEMONIC_CMOVNS) {
            if (out.reg.value!=src.reg.value || in.reg.value!=tmp.reg.value ||
                !dead_from(image,code,row(2).rva+choose->ins.length,enclosing64(tmp.reg.value))) return {};
        } else return {};
        const auto width=std::to_string(tmp.size);
        // A direct call can project its result onto the first MOV. Keep
        // that boundary for the later call pass and evaluate the suffix
        // on the copy, so a one-row site query still names its receiver.
        bool keep=false;
        if (enclosing64(src.reg.value)==ZYDIS_REGISTER_RAX) {
            const auto it=code.ops.find(row(0).rva);
            if (it!=code.ops.begin() && it!=code.ops.end()) {
                const auto &[ip,prior]=*std::prev(it);
                keep=prior.ins.meta.category==ZYDIS_CATEGORY_CALL && ip+prior.ins.length==it->first;
            }
        }
        return Line{reg(out)+"=u"+width+"(abs(i"+width+"("+reg(keep ? tmp : src)+")))",3,keep};
    }

    std::optional<std::string> carry(const FunctionOp &op,bool inverse) const {
        const auto &a=op.ops[0];
        if (op.object_inputs[0] || op.object_inputs[1]) return {};
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_NEG) {
            if (!gpr(a)) return {};
            return inverse ? "!"+reg(a) : reg(a)+" != 0";
        }
        const auto &b=op.ops[1];
        const auto rhs=imm(b) ? std::optional<U>{b.imm.value.u&mask(a.size)} : std::nullopt;
        // A comparison may load from the old destination itself. Keep
        // that read once, before the write. The unsigned comparison
        // supplies the load width except in a Boolean test.
        if (!gpr(a) && rhs==0) return {};
        const auto left=scalar_source(op,a,0,rhs!=1);
        if (left.empty()) return {};
        if (rhs==1) return inverse ? left+" != 0" : "!"+left;
        const auto right=rhs ? integer(*rhs) : scalar_source(op,b,0,true);
        if (right.empty()) return {};
        return comparison_condition(ZYDIS_MNEMONIC_CMP,ZYDIS_MNEMONIC_JB,a.size,left,right,rhs,inverse);
    }

    // Consume all instructions in a pre-grouped update, or none. A row
    // can contain an AND and ADD before the display layout sees it.
    unsigned extend(Results &pair,unsigned n,std::uint32_t pc) const {
        for (;n<6 && first+n<size;++n) {
            const auto &r=row(n);
            if (r.rva!=pc || !r.op || r.compact_label || r.indented!=row(0).indented ||
                r.region!=RegionForm::None || r.saved_input || r.preview_input || r.late_preview ||
                r.compact_count!=1 || r.compact_exit() || r.projected_calls ||
                !((r.kind==Kind::Update && (r.count==2 || r.count==3)) ||
                  ((r.kind==Kind::Statement || r.kind==Kind::Assembly) && r.count==1))) break;
            auto trial=pair;
            for (unsigned j=0;j<r.count;++j) {
                const auto it=code.ops.find(pc);
                if (it==code.ops.end() || code.transfers.contains(pc)) return n;
                const auto &op=it->second;
                if (!plain(op) || op.incoming || op.loop_head || (j+1==r.count && r.op!=&op) ||
                    !trial.update(op)) return n;
                pc+=op.ins.length;
            }
            pair=trial;
        }
        return n;
    }

    std::optional<Line> borrow(const FunctionOp &op) const {
        const FunctionOp *initial=nullptr;
        unsigned pos=1;
        const auto *next=get(1);
        if (next && next->ins.mnemonic==ZYDIS_MNEMONIC_MOV && next->ins.operand_count_visible==2 &&
            gpr(next->ops[0]) && (gpr(next->ops[1]) || imm(next->ops[1])) && !next->object_inputs[1]) {
            initial=next;
            next=get(++pos);
        }
        if (!next || (next->ins.mnemonic!=ZYDIS_MNEMONIC_SBB && next->ins.mnemonic!=ZYDIS_MNEMONIC_ADC) ||
            next->ins.operand_count_visible!=2 || !gpr(next->ops[0]) || next->live_flags_after) return {};
        const auto &dst=next->ops[0],&src=next->ops[1];
        if (initial && (initial->ops[0].reg.value!=dst.reg.value || initial->object_inputs[0])) return {};
        const bool sub=next->ins.mnemonic==ZYDIS_MNEMONIC_SBB;
        if (imm(src)) {
            if (op.ins.mnemonic!=ZYDIS_MNEMONIC_CMP) return {};
            const auto value=src.imm.value.u&mask(dst.size);
            if (value && value!=mask(dst.size)) return {};
            const auto cond=carry(op,value!=0);
            if (!cond) return {};
            const bool lower=sub!=(value!=0);
            auto lhs=reg(dst);
            if (initial) {
                const auto &input=initial->ops[1];
                const auto from=imm(input) ? literal(input.imm.value.u&mask(dst.size),dst.size) : reg(input);
                lhs+="=";
                if (from!="0") lhs+=from+(lower ? "-" : "+");
                else if (lower) lhs+="-";
            } else lhs+=lower ? "-=" : "+=";
            return Line{lhs+"("+*cond+")",pos+1};
        }
        if (!sub || !gpr(src) || dst.reg.value!=src.reg.value) return {};
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_NEG) {
            if (!gpr(op.ops[0])) return {};
            // A byte/word result may not replace the full input of NEG.
            const auto input=enclosing64(op.ops[0].reg.value);
            const bool replaced=input==enclosing64(dst.reg.value) &&
                                (dst.size>=32 || dst.reg.value==op.ops[0].reg.value);
            if (!replaced && !dead_from(image,code,row(pos).rva+next->ins.length,input)) return {};
        }
        // SBB x,x is -CF at the encoded width.
        Results pair{&dst,{0,mask(dst.size)}};
        const auto n=extend(pair,pos+1,row(pos).rva+next->ins.length);
        const auto &[result,value]=pair;
        const bool invert=!value[1] && value[0];
        const auto cond=carry(op,invert);
        if (!cond || value[0]==value[1]) return {};
        const auto yes=value[!invert],no=value[invert];
        const auto lhs=reg(*result)+"=";
        if (!no && (yes==mask(result->size) || yes==1))
            return Line{lhs+(yes==1 ? "(" : "-(")+*cond+")",n};
        return Line{lhs+"("+*cond+" ? "+literal(yes,result->size)+" : "+literal(no,result->size)+")",n};
    }
    std::optional<Line> simplify() const {
        const auto *op=get(0);
        if (!op) return {};
        if (op->ins.mnemonic==ZYDIS_MNEMONIC_MOV) return magnitude(*op);
        if (op->ins.mnemonic==ZYDIS_MNEMONIC_NEG || op->ins.mnemonic==ZYDIS_MNEMONIC_CMP) {
            if (auto line=borrow(*op)) return line;
        }
        if (op->ins.mnemonic==ZYDIS_MNEMONIC_TEST || op->ins.mnemonic==ZYDIS_MNEMONIC_CMP) return choices(*op);
        return {};
    }
};
}

void compact_integer_selects(const Image &image,const FunctionCode &code,FunctionBody &body) {
    if (image.project || code.fragment || code.overlap || code.windowed || !code.partial.empty() ||
        !code.operand_names.empty() || (!body.inline_assembly && !body.has_short_assembly)) return;
    auto &ids=body.compact_rows;
    const auto size=ids.empty() ? body.rows.size() : ids.size();
    const auto initial=body.alternatives.size();
    std::size_t kept=0;
    const auto ensure_index=[&]() {
        if (!ids.empty()) return;
        ids.resize(size);
        std::iota(ids.begin(),ids.end(),std::size_t{});
    };
    const auto append=[&](BodyRow row) {
        ensure_index();
        ids[kept++]=body.rows.size()+body.alternatives.size();
        body.alternatives.push_back(std::move(row));
    };
    for (std::size_t i=0;i<size;++i) {
        const auto id=ids.empty() ? i : ids[i];
        const auto &first=body.compact_at(id);
        const auto m=first.op ? first.op->ins.mnemonic : ZYDIS_MNEMONIC_INVALID;
        const bool compare=m==ZYDIS_MNEMONIC_CMP || m==ZYDIS_MNEMONIC_TEST;
        if (first.op && (first.kind==Kind::Assembly || first.kind==Kind::ShortAssembly) && i+1<size) {
            const auto distance=compare ? 2u : 1u;
            const auto *prior=kept ? &body.compact_at(ids.empty() ? kept-1 : ids[kept-1]) : nullptr;
            bool single_loop=false;
            if (auto row=Rows{image,code,body,ids,i,size}.branch(distance,prior,single_loop)) {
                if (single_loop) --kept;
                if (body.track_sources)
                    for (unsigned n=0;n<=distance;++n) body.include_source(*row,ids.empty() ? i+n : ids[i+n]);
                append(std::move(*row));
                i+=distance;
                continue;
            }
            if (compare) {
                if (auto pair=Rows{image,code,body,ids,i,size}.capture()) {
                    body.include_source(pair->saved,id);
                    append(std::move(pair->saved));
                    for (unsigned n=1;n<pair->distance;++n) ids[kept++]=ids[i+n];
                    append(std::move(pair->branch));
                    i+=pair->distance;
                    continue;
                }
            }
        }
        if (body.inline_assembly && (compare || m==ZYDIS_MNEMONIC_NEG || m==ZYDIS_MNEMONIC_MOV)) {
            if (auto line=Rows{image,code,body,ids,i,size}.simplify()) {
                ensure_index();
                if (line->keep_copy) ids[kept++]=id;
                const auto &anchor=line->keep_copy ? body.compact_at(ids[i+1]) : first;
                if (anchor.compact_label) line->text.insert(0,"L"+hex_rva(anchor.rva)+": ");
                BodyRow merged{.rva=anchor.rva,.kind=Kind::Text,.indented=anchor.indented,
                               .op=nullptr,.text=std::move(line->text)};
                if (body.track_sources)
                    for (unsigned n=line->keep_copy;n<line->count;++n) body.include_source(merged,ids[i+n]);
                append(std::move(merged));
                i+=line->count-1;
                continue;
            }
        }
        if (!ids.empty()) ids[kept]=id;
        ++kept;
    }
    if (initial==body.alternatives.size()) return;
    ids.resize(kept);
    const auto raw=[](const BodyRow &r){return r.kind==Kind::Assembly || r.short_assembly();};
    body.compact_assembly=std::any_of(ids.begin(),ids.end(),[&](auto id) {
        const auto &row=body.compact_at(id);
        return raw(row) || (row.has_action() && raw(body.compact_at(row.inline_action-1)));
    });
}
}
