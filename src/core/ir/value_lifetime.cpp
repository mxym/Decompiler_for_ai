#include "value_access.hpp"
#include "value_runs.hpp"
#include "../native_known_query.hpp"
#include "../display/native_display.hpp"
#include "../native_conditions.hpp"
#include "../native_register_ssa.hpp"
#include <bit>
#include <set>

namespace dfa::native::ir {
namespace {
using Kind=BodyRowKind;
using Mnemonic=ZydisMnemonic;

bool integer_row(const BodyRow &row) {
    // text is a mutable rendering cache. A compact view may already
    // have populated it before the ordered plan is requested.
    return plain_assignment(row) && (row.kind==Kind::Statement || row.kind==Kind::Assembly ||
           row.kind==Kind::ShortAssembly) && !row.op->fixed_index;
}

const char *binary(Mnemonic m) {
    switch (m) {
    case ZYDIS_MNEMONIC_ADD: return "+";
    case ZYDIS_MNEMONIC_SUB: return "-";
    case ZYDIS_MNEMONIC_AND: return "&";
    case ZYDIS_MNEMONIC_OR: return "|";
    case ZYDIS_MNEMONIC_XOR: return "^";
    case ZYDIS_MNEMONIC_IMUL: return "*";
    case ZYDIS_MNEMONIC_SHL: return "<<";
    case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR:return ">>";
    default: return nullptr;
    }
}
struct Definition {
    unsigned reg, bits, inputs;
    std::string value;
    bool zero=false,load=false,narrowed=false;
    ZydisRegister factor=ZYDIS_REGISTER_NONE;
    unsigned scale=0;

    std::string dword() const {return narrowed ? value : "u32("+value+")";}
};
struct Lifetime : ScalarProjection {
    StatementText render;
    Lifetime(const Image &im,const FunctionCode &fn,const FunctionCFG &graph,FunctionBody &plan,StatementText text)
        : ScalarProjection(im,fn,graph,plan,integer_row),render(text) {}

    // Preserve any data preview attached to the physical statement.
    bool decorated(Index p) const {
        const auto ip=cfg.instructions[p].ip;
        return !display::operand_preview(image,ip,code.ops.at(ip)).empty();
    }

    std::optional<Definition> candidate(Index p) const {
        const auto &row=input[visible[p]];
        const auto &op=*row.op;
        if (op.ins.operand_count_visible!=2 || !word(op.ops[0]) || !plain(op.ins)) return {};
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto m=op.ins.mnemonic;
        const bool copy=m==ZYDIS_MNEMONIC_MOV || m==ZYDIS_MNEMONIC_MOVZX ||
                        m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD;
        if (!copy && m!=ZYDIS_MNEMONIC_LEA && !binary(m)) return {};
        const auto reg=static_cast<unsigned>(gpr_number(dst.reg.value));
        const auto ir=decode(p);
        if (!ir || ir.gpr(reg).replaced!=UINT64_MAX || ir.flags().read ||
            visible_flags(op,ir) || decorated(p)) return {};
        if (ir.gpr(reg).zero==UINT64_MAX && (m==ZYDIS_MNEMONIC_XOR || m==ZYDIS_MNEMONIC_SUB))
            return Definition{reg,dst.size,0,"0",true};
        const bool load=copy && src.type==ZYDIS_OPERAND_TYPE_MEMORY && src.mem.type==ZYDIS_MEMOP_TYPE_MEM;
        if (!load && !transparent(cfg.instructions[p],ir)) return {};
        const auto name=std::string(ZydisRegisterGetString(dst.reg.value));
        const auto target=name+"=";
        Definition result{reg,dst.size,ir.gprs().read,name,false,load};
        if (binary(m)) {
            auto text=consume(result,p,ir);
            if (!text.starts_with(target) || !text.ends_with(';')) return {};
            result.value=text.substr(target.size(),text.size()-target.size()-1);
            return result;
        }
        if (m==ZYDIS_MNEMONIC_LEA) {
            if (src.type!=ZYDIS_OPERAND_TYPE_MEMORY || src.mem.type!=ZYDIS_MEMOP_TYPE_AGEN ||
                src.mem.base==ZYDIS_REGISTER_RIP ||
                (src.mem.base==ZYDIS_REGISTER_NONE && src.mem.index==ZYDIS_REGISTER_NONE)) return {};
        } else if (!load && src.type!=ZYDIS_OPERAND_TYPE_REGISTER && src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)
            return {};
        const auto text=render(image,row.rva,op,true,false,true);
        if (!text.starts_with(target) || text.size()<=target.size() || text.find_first_of(";\n")!=text.npos)
            return {};
        result.value=text.substr(target.size());
        // LEA uses 64-bit effective addresses even with a 32-bit result.
        if (m==ZYDIS_MNEMONIC_LEA && dst.size==32) {
            result.value=result.dword();
            result.narrowed=true;
        }
        // A single full-width index can be used without a second
        // evaluation of a subexpression. Any displacement, memory read
        // or dword truncation keeps the original expression instead.
        if (m==ZYDIS_MNEMONIC_LEA && dst.size==64 && !src.mem.disp.value) {
            const auto base=src.mem.base,index=src.mem.index;
            if (base==index || base==ZYDIS_REGISTER_NONE || index==ZYDIS_REGISTER_NONE) {
                result.factor=base==ZYDIS_REGISTER_NONE ? index : base;
                result.scale=unsigned(base!=ZYDIS_REGISTER_NONE)+(index!=ZYDIS_REGISTER_NONE ? src.mem.scale : 0u);
            }
        }
        if (load && m==ZYDIS_MNEMONIC_MOV && result.value.starts_with('['))
            result.value="mem"+std::to_string(dst.size)+result.value;
        return result;
    }

    bool unique(Index definition,Index use,unsigned reg) {
        const BraunSSA ssa(cfg,entry,use,work,image,{SSARegister::Bank::Gpr,reg,UINT64_MAX},{},&code);
        if (ssa.bounded() || !ssa.size()) return false;
        const auto defs=ssa.sources();
        return !defs.unresolved && !defs.from_entry && defs.writers.size()==1 && defs.writers.front()==definition;
    }

    // Rebuild an effective address from its typed operands. A load in
    // the incoming value can occur only once and only unconditionally.
    std::string address(const Definition &d,const ZydisDecodedOperand &v) const {
        if (v.type!=ZYDIS_OPERAND_TYPE_MEMORY || v.mem.type!=ZYDIS_MEMOP_TYPE_AGEN) return {};
        // Combine coefficients only if the other component is the
        // exact SSA input. If the definition overwrote that very GPR,
        // both operands of the later LEA refer to the new value.
        if (d.scale && gpr_number(d.factor)!=int(d.reg) && v.mem.scale &&
            ((v.mem.base==d.factor && gpr_number(v.mem.index)==int(d.reg)) ||
             (v.mem.index==d.factor && gpr_number(v.mem.base)==int(d.reg)))) {
            const auto multiple=v.mem.base==d.factor ? 1+d.scale*v.mem.scale : d.scale+v.mem.scale;
            auto text=std::string(ZydisRegisterGetString(d.factor))+"*"+std::to_string(multiple);
            if (v.mem.disp.value) text+=display::hex_offset(v.mem.disp.value);
            return text;
        }
        std::string out;
        unsigned occurrences=0;
        const auto term=[&](ZydisRegister r,unsigned scale) {
            if (r==ZYDIS_REGISTER_NONE) return true;
            const auto id=gpr_number(r);
            if (id<0 || id>=16 || !scale) return false;
            if (!out.empty()) out+="+";
            if (static_cast<unsigned>(id)==d.reg) {
                ++occurrences;
                if (d.bits==32) out+="u64("+d.dword()+")";
                else out+="("+d.value+")";
            } else out+=ZydisRegisterGetString(r);
            if (scale>1) out+="*"+std::to_string(scale);
            return true;
        };
        if (v.mem.base==v.mem.index && v.mem.base!=ZYDIS_REGISTER_NONE) {
            // Use the input once even when it supplies both components
            // of the address. Address arithmetic wraps modulo 2^64.
            if (!v.mem.scale || !term(v.mem.base,v.mem.scale+1u)) return {};
        } else if (!term(v.mem.base,1) || !term(v.mem.index,v.mem.scale)) return {};
        if (occurrences!=1) return {};
        if (v.mem.disp.value) out+=display::hex_offset(v.mem.disp.value);
        return out;
    }

    std::string low_byte(const Definition &d,const FunctionOp &op,const MicroOp &ir) const {
        if (!d.zero || op.ins.operand_count_visible!=1 || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            op.ops[0].size!=8 || ir.gpr(d.reg).replaced!=0xff) return {};
        const auto cc=xref::conditions::flag_code(op.ins.mnemonic);
        if (cc==xref::conditions::invalid_cc) return {};
        const auto r=ZydisRegisterEncode(ZYDIS_REGCLASS_GPR32,static_cast<ZyanU8>(d.reg));
        return std::string(ZydisRegisterGetString(r))+"=u8("+xref::conditions::forms[cc].compact+");";
    }

    // A destructive use must actually define the entire observable GPR.
    // A register CMOV is different: the old value supplies its false arm.
    std::string consume(const Definition &d,Index p,const MicroOp &ir) const {
        const auto &op=code.ops.at(cfg.instructions[p].ip);
        const auto &ins=op.ins;
        if (ins.meta.category==ZYDIS_CATEGORY_SETCC) return low_byte(d,op,ir);
        if (!ins.operand_count_visible || !word(op.ops[0]) ||
            gpr_number(op.ops[0].reg.value)!=int(d.reg) || decorated(p)) return {};
        const auto dst=std::string(ZydisRegisterGetString(op.ops[0].reg.value));
        const auto bits=op.ops[0].size;
        const auto m=ins.mnemonic;
        auto lhs=d.value;
        if (bits!=d.bits) lhs=bits==64 ? "u64("+d.dword()+")" : d.dword();
        if (ins.meta.category==ZYDIS_CATEGORY_CMOV) {
            const auto cc=xref::conditions::flag_code(m);
            if (cc==xref::conditions::invalid_cc || ins.operand_count_visible!=2 ||
                !word(op.ops[1]) || op.ops[1].reg.value==op.ops[0].reg.value) return {};
            return dst+"=("+xref::conditions::forms[cc].compact+" ? "+
                ZydisRegisterGetString(op.ops[1].reg.value)+" : "+lhs+");";
        }
        if (ir.flags().read || ir.gpr(d.reg).replaced!=UINT64_MAX) return {};
        if (m==ZYDIS_MNEMONIC_MOV && ins.operand_count_visible==2 && bits==32 && d.bits==64 &&
            word(op.ops[1]) && op.ops[0].reg.value==op.ops[1].reg.value)
            return std::string(ZydisRegisterGetString(enclosing64(op.ops[0].reg.value)))+"="+lhs+";";
        if (m==ZYDIS_MNEMONIC_LEA && ins.operand_count_visible==2) {
            const auto value=address(d,op.ops[1]);
            if (value.empty()) return {};
            return dst+"="+(bits==32 ? "u32("+value+")" : value)+";";
        }
        if (m==ZYDIS_MNEMONIC_MOVSXD || m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVZX) {
            const auto &v=op.ops[1];
            if (ins.operand_count_visible!=2 || v.type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                gpr_number(v.reg.value)!=int(d.reg) || v.size>=bits ||
                ir.gpr(d.reg).read!=((UINT64_C(1)<<v.size)-1)) return {};
            return dst+"="+(m==ZYDIS_MNEMONIC_MOVZX?"u":"i")+std::to_string(v.size)+"("+d.value+");";
        }
        const bool flags=visible_flags(op,ir);
        const auto intrinsic=[&](std::string args) {
            const bool sized=m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB;
            return dst+(flags?",flags=":"=")+ZydisMnemonicGetString(m)+
                   (sized ? std::to_string(bits) : std::string{})+"("+args+");";
        };
        const bool complex=lhs.find_first_of("+-*&|^<>")!=lhs.npos;
        const auto expr=complex ? "("+lhs+")" : lhs;
        if (ins.operand_count_visible==1) {
            switch (m) {
            case ZYDIS_MNEMONIC_NEG:return flags?intrinsic(lhs):dst+"=-"+expr+";";
            case ZYDIS_MNEMONIC_NOT:return dst+"=~"+expr+";";
            case ZYDIS_MNEMONIC_BSWAP:return intrinsic(lhs);
            case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
                return flags?intrinsic(lhs):dst+"="+expr+(m==ZYDIS_MNEMONIC_INC?"+1;":"-1;");
            default:return {};
            }
        }
        const auto sign=binary(m);
        const bool triple=m==ZYDIS_MNEMONIC_IMUL && ins.operand_count_visible==3;
        if (!sign || (triple ? !word(op.ops[1]) || op.ops[1].reg.value!=op.ops[0].reg.value :
                                ins.operand_count_visible!=2)) return {};
        if (m==ZYDIS_MNEMONIC_ADD && word(op.ops[1]) && op.ops[1].reg.value==op.ops[0].reg.value) {
            if (flags) return {};
            return dst+"="+expr+"*2;";
        }
        const auto &v=op.ops[triple ? 2 : 1];
        const bool shift=m==ZYDIS_MNEMONIC_SHL || m==ZYDIS_MNEMONIC_SHR || m==ZYDIS_MNEMONIC_SAR;
        std::string rhs;
        if (v.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !v.imm.is_relative) {
            if (shift && (v.imm.value.u>=bits || !v.imm.value.u)) return {};
            rhs=display::immediate(op,v);
        } else if (word(v) && v.size==bits && v.reg.value!=op.ops[0].reg.value && !shift)
            rhs=ZydisRegisterGetString(v.reg.value);
        else return {};
        if (flags) return intrinsic(lhs+","+rhs);
        if (rhs.starts_with('-')) rhs="("+rhs+")";
        if (shift) lhs=(m==ZYDIS_MNEMONIC_SAR?"i":"u")+std::to_string(bits)+"("+lhs+")";
        else lhs=expr;
        return dst+"="+lhs+sign+rhs+";";
    }

    // Keep faulting loads and incoming labels at their original PC.
    // Only move total arithmetic back to the seed, in the same block and
    // across independent instructions with compatible flags. No access
    // is cloned, skipped by a predicate or moved across a trap.
    void anchored(Index p,const Definition &d) {
        const auto limit=cfg.blocks[cfg.owner[p]].last;
        unsigned changed=0,read_flags=0,written_flags=0;
        for (auto q=p+1;q<=limit && q-p<=CopyBudget::path_steps && work;++q) {
            --work;
            const auto ir=decode(q);
            if (!transparent(cfg.instructions[q],ir) || cfg.instructions[q].flow!=Flow::Next ||
                (visible[q]!=missing && locked[visible[q]])) return;
            const auto acc=ir.gpr(d.reg);
            if (acc.read || acc.written) {
                if (!acc.read || !acc.written || !editable(q) || !may_erase(visible[q]) ||
                    ir.ins->meta.category==ZYDIS_CATEGORY_CMOV || (changed&ir.gprs().read) ||
                    (read_flags&ir.flags().written) ||
                    ((written_flags&ir.flags().written) && visible_flags(*input[visible[q]].op,ir))) return;
                auto text=consume(d,q,ir);
                if (!text.empty()) absorb(visible[q],visible[p],std::move(text));
                return;
            }
            if (ir.gpr(4).written) return;
            read_flags|=ir.flags().read;
            written_flags|=ir.flags().written;
            changed|=ir.gprs().written;
        }
    }

    // The value is consumed as a non-destructive operand. A later partial
    // write, exceptional observation or second use on *any* path keeps
    // the physical copy. The result register of the consumer remains.
    std::string read_once(const Definition &d,Index q,const MicroOp &ir) {
        if (ir.ins->operand_count_visible!=2 || ir.flags().read || decorated(q)) return {};
        const auto &op=code.ops.at(cfg.instructions[q].ip);
        const auto &dst=op.ops[0],&src=op.ops[1];
        const auto m=op.ins.mnemonic;
        if (!word(dst) || gpr_number(dst.reg.value)==int(d.reg) ||
            ir.gpr(gpr_number(dst.reg.value)).replaced!=UINT64_MAX) return {};
        const auto name=std::string(ZydisRegisterGetString(dst.reg.value));
        if (m==ZYDIS_MNEMONIC_LEA) {
            const auto value=address(d,src);
            if (value.empty() || !killed_after(q,d.reg)) return {};
            return name+"="+(dst.size==32 ? "u32("+value+")" : value)+";";
        }
        if (!word(src) || dst.size!=src.size || gpr_number(src.reg.value)!=int(d.reg)) return {};
        auto rhs=d.value;
        if (dst.size!=d.bits) rhs=dst.size==64 ? "u64("+d.dword()+")" : d.dword();
        std::string text;
        if (m==ZYDIS_MNEMONIC_MOV) {
            if (name==rhs) return {};
            text=name+"="+rhs+";";
        } else if (const auto sign=binary(m)) {
            if (visible_flags(op,ir)) {
                const bool sized=m!=ZYDIS_MNEMONIC_ADD && m!=ZYDIS_MNEMONIC_SUB;
                text=name+",flags="+ZydisMnemonicGetString(m)+(sized ? std::to_string(dst.size) : "")+
                     "("+name+","+rhs+");";
            } else {
                const bool simple=rhs.find_first_of("+-*&|^<>")==std::string::npos;
                text=name+sign+"="+(simple ? rhs : "("+rhs+")")+";";
            }
        } else return {};
        // Keep the same post-use kill horizon as the local substitution.
        return killed_after(q,d.reg) ? text : std::string{};
    }

    Index reaching(Index q,unsigned reg) {
        auto left=std::min(work,CopyBudget::path_steps);
        if (!left) return missing;
        const auto initial=left;
        const BraunSSA ssa(cfg,entry,q,left,image,{SSARegister::Bank::Gpr,reg,UINT64_MAX},{},&code);
        work-=initial-left;
        if (ssa.bounded() || !ssa.size()) return missing;
        const auto defs=ssa.sources();
        if (defs.unresolved || defs.from_entry || defs.writers.size()!=1) return missing;
        const auto p=defs.writers.front();
        return p!=q && editable(p) && may_erase(visible[p]) ? p : missing;
    }

    bool reaches_only(Index p,Index q,unsigned reg,unsigned inputs) {
        return after(p,[&](Index next) {
            if (next==q) return Result::Done;
            const auto ir=decode(next);
            if (next==p || !transparent(cfg.instructions[next],ir) ||
                (visible[next]!=missing && locked[visible[next]]) ||
                ir.gpr(reg).read || ir.gpr(reg).written || (ir.gprs().written&inputs)) return Result::Reject;
            return Result::Continue;
        });
    }

    bool killed_after(Index q,unsigned reg) {
        unsigned remaining=replacement_window;
        auto killed=[&](Index n) {
            const auto step=decode(n);
            if (!transparent(cfg.instructions[n],step)) return Result::Reject;
            const auto a=step.gpr(reg);
            if (a.read) return Result::Reject;
            if (a.written) return a.replaced==UINT64_MAX ? Result::Done : Result::Reject;
            return Result::Continue;
        };
        return walk(q,remaining,killed);
    }

    // The full row keeps its original predicate/flags and the scheduler
    // still owns branch polarity. A comparison does not kill the GPR:
    // demand a full overwrite on every subsequent path. A register CMOV
    // instead consumes the reaching definition as its default value.
    void predicates() {
        for (Index i=0;i<input.size() && work;++i) {
            const auto &row=input[i];
            const bool select=row.kind==Kind::Select && row.count==1;
            const bool flags=row.kind==Kind::FlagCondition && row.keep_effect && row.count==2;
            const bool branch=row.kind==Kind::Condition && row.op && row.op->comparisons==1 &&
                row.op->pair==FunctionOp::Single;
            if (!(select || flags || branch) || !row.op || (!select && row.op->compare_back) || row.op->inline_guard ||
                row.op->names || row.has_action() || row.compact_exit() || row.source_rows ||
                row.preview_input || row.saved_input || row.late_preview || row.projected_calls ||
                body.ordered_inputs.contains(row.rva)) continue;
            const auto anchor=cfg.index_at(row.rva);
            const auto back=row.op->compare_back;
            if (anchor==missing || anchor<back) continue;
            // Delayed CMOV rows are anchored at the use. Its original
            // comparison and intervening flag transfers have already
            // been verified by the function planner.
            const auto pc=anchor-back;
            const auto use=back ? anchor : anchor+1;
            if (use>=visible.size() || cfg.owner[pc]!=cfg.owner[use]) continue;
            const auto q=select ? use : pc;
            const auto addr=cfg.instructions[pc].ip;
            const auto &cmp=code.ops.at(addr);
            if (&code.ops.at(cfg.instructions[use].ip)!=row.op || !plain(cmp.ins) ||
                !plain(row.op->ins) || !transparent(cfg.instructions[pc],decode(pc)) ||
                (cmp.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
                cmp.ins.operand_count_visible!=2 || cmp.names || cmp.fixed_index ||
                !display::operand_preview(image,addr,cmp).empty() ||
                code.intersects_dispatch(addr,std::uint64_t(cfg.instructions[use].ip)+row.op->ins.length))
                continue;
            const auto &lhs=select ? row.op->ops[0] : cmp.ops[0];
            const auto &rhs=select ? row.op->ops[1] : cmp.ops[1];
            if (!word(lhs) || (!word(rhs) && rhs.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) continue;
            if (select && (row.op->ins.meta.category!=ZYDIS_CATEGORY_CMOV ||
                row.op->ins.operand_count_visible!=2 || !word(rhs) || lhs.reg.value==rhs.reg.value)) continue;
            const auto reg=static_cast<unsigned>(gpr_number(lhs.reg.value));
            const auto p=reaching(q,reg);
            if (p==missing) continue;
            auto d=candidate(p);
            if (!d || d->load || d->reg!=reg || (!select && d->bits!=lhs.size) ||
                !reaches_only(p,q,reg,d->inputs) || (!select && !killed_after(q,reg))) continue;
            // A destructive update can itself have a reaching producer.
            // Both intervals are checked, including the first producer's
            // independent inputs after the update.
            Index prior=missing;
            if (d->inputs&(1u<<reg)) {
                const auto from=reaching(p,reg);
                if (from!=missing) {
                    auto initial=candidate(from);
                    if (initial && !initial->load && initial->reg==reg &&
                        reaches_only(from,p,reg,initial->inputs) &&
                        reaches_only(p,q,reg,initial->inputs)) {
                        const auto text=consume(*initial,p,decode(p));
                        const auto name=std::string(ZydisRegisterGetString(lhs.reg.value))+"=";
                        if (text.starts_with(name) && text.ends_with(';')) {
                            d->value=text.substr(name.size(),text.size()-name.size()-1);
                            prior=from;
                        }
                    }
                }
            }
            // Preserve truncation before a comparison, even if the old
            // register width is not explicit in the printed predicate.
            // A dword MOV clears the high half even when CMOVQ takes
            // its false edge. Keep the inner truncation before widening.
            const auto arm=d->bits<lhs.size ? d->dword() : d->value;
            auto term="u"+std::to_string(lhs.size)+"("+arm+")";
            if (flags) {
                const bool test=cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST;
                const bool self=word(rhs) && lhs.reg.value==rhs.reg.value;
                if (self && !test) continue;
                if (!self) term+=","+(word(rhs) ? std::string(ZydisRegisterGetString(rhs.reg.value)) :
                    display::immediate(cmp,rhs));
                term=(test ? "flags=test(" : "flags=cmp(")+term+")";
            }
            body.ordered_operands.emplace(row.rva,FunctionBody::OrderedOperand{lhs.reg.value,std::move(term)});
            absorb(visible[p],i);
            if (prior!=missing) absorb(visible[prior],i);
        }
    }

    // Rebuild the already grouped sequence at its own location. The
    // incoming value can supply the destination or an address component
    // which is overwritten on all paths after this use.
    std::string update_expression(Index q,unsigned count,Definition d) {
        std::string expr;
        for (auto n=q;n<q+count;++n) {
            expr.clear();
            if (!work) break;
            --work;
            const auto &inst=cfg.instructions[n];
            const auto &op=code.ops.at(inst.ip);
            auto ir=decode(n);
            if (cfg.owner[n]!=cfg.owner[q] || code.transfers.contains(inst.ip) ||
                !transparent(inst,ir) || !ir.gpr(d.reg).read || op.guard || op.inline_guard || op.names ||
                op.fixed_index || op.object_inputs[0] || op.object_inputs[1] ||
                code.intersects_dispatch(inst.ip,std::uint64_t(inst.ip)+inst.length)) break;
            if (!op.ins.operand_count_visible || !word(op.ops[0]) || visible_flags(op,ir)) break;
            const auto reg=static_cast<unsigned>(gpr_number(op.ops[0].reg.value));
            const auto m=op.ins.mnemonic;
            std::string next;
            if (d.reg!=reg) {
                if (n!=q || (m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOV)) break;
                next=read_once(d,n,ir);
            } else {
                if (!binary(m) && m!=ZYDIS_MNEMONIC_LEA) break;
                next=consume(d,n,ir);
            }
            const auto name=std::string(ZydisRegisterGetString(op.ops[0].reg.value))+"=";
            if (!next.starts_with(name) || !next.ends_with(';')) break;
            d.value=next.substr(name.size(),next.size()-name.size()-1);
            d.reg=reg;
            d.zero=false;
            d.scale=0;
            d.bits=op.ops[0].size;
            d.narrowed=m==ZYDIS_MNEMONIC_LEA && d.bits==32;
            expr=std::move(next);
        }
        return expr;
    }

    void updates() {
        for (Index i=0;i<input.size() && work;++i) {
            const auto &row=input[i];
            if (row.kind!=Kind::Update || !row.op || !row.count || row.compact_exit() ||
                row.source_rows || row.saved_input || row.preview_input || row.late_preview ||
                row.projected_calls || row.region!=RegionForm::None || body.ordered_inputs.contains(row.rva))
                continue;
            const auto q=cfg.index_at(row.rva);
            if (q==missing || q+row.count>visible.size()) continue;
            const auto &start=code.ops.at(row.rva);
            const auto m=start.ins.mnemonic;
            if (!word(start.ops[0]) || !(binary(m) || m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_MOV)) continue;
            const auto ir=decode(q);
            if (!total_integer(ir)) continue;
            auto sources=ir.gprs().read & ~(1u<<4);
            if (binary(m)) sources&=1u<<gpr_number(start.ops[0].reg.value);
            while (sources && work) {
                const unsigned reg=std::countr_zero(sources);
                sources&=sources-1;
                const auto p=reaching(q,reg);
                if (p==missing) continue;
                auto d=candidate(p);
                if (!d || d->load || d->reg!=reg || !reaches_only(p,q,reg,d->inputs)) continue;
                auto expr=update_expression(q,row.count,std::move(*d));
                if (!expr.empty()) absorb(visible[p],i,std::move(expr));
                if (locked[i]) break;
            }
        }
    }

    void eliminate() {
        for (Index p=0;p<visible.size() && work;++p) {
            if (!editable(p)) continue;
            const auto seed=candidate(p);
            if (!seed) continue;
            const auto &d=*seed;
            if (d.load || !may_erase(visible[p])) {anchored(p,d); continue;}
            std::map<Index,std::string> uses;
            bool stable=true;
            if (!after(p,[&](Index q) {
                // A committed projection may cross this live range.
                // Check the original reads and writes of every step;
                // editable() still forbids sharing an actual endpoint.
                if (q==p) return Result::Reject;
                const auto op=decode(q);
                if (!transparent(cfg.instructions[q],op)) return Result::Reject;
                const auto access=op.gpr(d.reg);
                if (!access.read && !access.written) {
                    if (d.inputs&op.gprs().written) stable=false;
                    return Result::Continue;
                }
                if (!editable(q)) return Result::Reject;
                if (!access.read && access.replaced==UINT64_MAX) {
                    uses.try_emplace(q);
                    return Result::Done;
                }
                auto changed=access.written ? consume(d,q,op) : read_once(d,q,op);
                if (changed.empty()) return Result::Reject;
                uses.emplace(q,std::move(changed));
                return Result::Done;
            }) || uses.empty()) continue;
            // A join might also admit a foreign definition, including
            // through a landing pad or a loop. Prove each edited use, even
            // when only a single successor was visited in the forward walk.
            if (!std::ranges::all_of(uses,[&](const auto &pair) {
                    return (stable || pair.second.empty()) && work && unique(p,pair.first,d.reg);
                })) continue;
            for (auto &[q,text]:uses) absorb(visible[p],visible[q],std::move(text));
        }
    }
};
}

// The branch row is the proof witness. Delaying this reduction until
// after scheduling preserves the CFG action even when a redundant write
// is the only statement in one arm. The other arm stays in its region.
void guarded_values(const Image &image,const FunctionCode &code,FunctionBody &body,std::vector<bool> &removed) {
    if (body.split_entry || !code.local_branches_known() || !code.local_dispatch_closed() ||
        !code.partial.empty() || !code.jumps.empty()) return;
    auto &rows=body.ordered_rows;
    unsigned work=RunBudget::guarded_steps;
    for (std::size_t j=0;j+2<rows.size() && work;++j) {
        auto &gate=rows[j];
        if (removed[j] || gate.kind!=Kind::Condition || !gate.op || gate.has_action() ||
            gate.compact_exit() || gate.op->inline_guard || gate.op->pair!=FunctionOp::Single ||
            gate.projected_calls || gate.op->loop_latch) continue;
        const auto direction=gate.region==RegionForm::None && gate.op->guard ? RegionForm::If : gate.region;
        if (direction!=RegionForm::If && direction!=RegionForm::Taken) continue;
        // One replacement per guard. Search only its straight-line
        // arm and charge visits, including failed or overlapping ones.
        for (auto i=j+1;i+1<rows.size() && work && rows[i].indented==gate.indented+1;++i) {
            --work;
            const auto &row=rows[i];
            if (removed[i] || !integer_row(row) ||
                row.op->incoming || row.op->guard_end || row.op->loop_head || row.ordered_label || row.compact_label ||
                code.transfers.contains(row.rva) || body.ordered_inputs.contains(row.rva)) continue;
            const auto &op=*row.op;
            if (op.ins.operand_count_visible!=2 || !plain(op.ins) || !word(op.ops[0]) ||
                code.intersects_dispatch(row.rva,std::uint64_t(row.rva)+op.ins.length)) continue;
            const auto &dst=op.ops[0],&rhs=op.ops[1];
            const auto m=op.ins.mnemonic;
            std::uint64_t value=0;
            if (m==ZYDIS_MNEMONIC_MOV && rhs.type==ZYDIS_OPERAND_TYPE_IMMEDIATE && !rhs.imm.is_relative)
                value=rhs.imm.value.u&fixed_width::low(dst.size);
            else if ((m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SUB) ||
                     !word(rhs) || dst.reg.value!=rhs.reg.value) continue;
            const auto &cfg=function_cfg(image,code);
            const auto p=cfg.index_at(row.rva);
            if (!cfg.partition_valid || p==FunctionCFG::absent || &code.ops.at(row.rva)!=row.op) continue;
            const auto block=cfg.owner[p],initial=cfg.instructions.front().ip;
            const auto incoming=cfg.predecessors(block);
            if (incoming.size()!=1 || cfg.external(block) || cfg.call_entry(block,initial) ||
                cfg.instructions[cfg.blocks[block].first].ip==initial) continue;
            const auto &pred=cfg.blocks[incoming.front()];
            const auto branch=cfg.instructions[pred.last].ip;
            if (!pred.split() || pred.taken==pred.fall || cfg.instructions[pred.last].flow!=Flow::Conditional ||
                &code.ops.at(branch)!=gate.op || (direction==RegionForm::If ? pred.fall : pred.taken)!=block) continue;
            // The listing may move unrelated statements. Validate the
            // physical prefix as well as the edge at the new use.
            const auto first=cfg.blocks[block].first;
            if (p-first>work) break;
            work-=p-first;
            bool safe=true;
            for (auto q=first;q<p && safe;++q) {
                const auto pc=cfg.instructions[q].ip;
                const auto ir=micro_op(image,code,pc,code.ops.at(pc));
                safe=total_integer(ir) && !ir.gpr(gpr_number(dst.reg.value)).written;
            }
            if (!safe) continue;
            const auto cur=micro_op(image,code,row.rva,op);
            if (!cur || cur.flags().read || visible_flags(op,cur) ||
                cur.gpr(gpr_number(dst.reg.value)).replaced!=UINT64_MAX ||
                !display::operand_preview(image,row.rva,op).empty()) continue;

            // Demand all physical bits, including the implicit high clear
            // on a dword write. Follow the actual flag producer via the
            // shared integer query; a matching source register is not enough.
            auto left=std::min(work,CopyBudget::path_steps);
            const auto before=left;
            const auto proof=known_register(image,code,row.rva,dst.reg.value,IntegerScope::Index,left);
            work-=before-left;
            if (proof.bounded || proof.witnesses.last!=branch || !proof.value.full() ||
                proof.value.is_bottom() || proof.value.value!=value) continue;

            const auto &next=rows[i+1];
            if (removed[i+1]) continue;
            if (i==j+1 && next.indented<=gate.indented) {
                if (next.indented!=gate.indented || next.kind!=Kind::Text || next.text!="} else {" ||
                    next.source_rows || next.projected_calls || next.ordered_label || i+2>=rows.size() ||
                    rows[i+2].indented!=row.indented || removed[i+2]) continue;
                gate.structure(direction==RegionForm::If ? RegionForm::Taken : RegionForm::If);
                gate.text.clear();
                removed[i+1]=true;
            }
            body.ordered_inputs[gate.rva].push_back(row.rva);
            removed[i]=true;
            break;
        }
    }
}

void eliminate_values(const Image &im,const FunctionCode &code,FunctionBody &body,StatementText render) {
    // The caller already excluded incomplete dispatch, secondary slices,
    // projects and unsupported modes. Exception entries remain explicit
    // predecessors for the reaching-definition checks.
    if (body.split_entry || !code.partial.empty() || code.ops.size()<2) return;
    const auto &cfg=function_cfg(im,code);
    if (cfg.instructions.empty() || !cfg.partition_valid) return;
    Lifetime pass(im,code,cfg,body,render);
    pass.predicates();
    pass.updates();
    pass.eliminate();
    pass.reuse();
    pass.finish();
}
} // namespace dfa::native::ir
