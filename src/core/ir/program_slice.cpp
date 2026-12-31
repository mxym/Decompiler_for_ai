#include "program_slice.hpp"
#include "../cfg/transfer_coverage.hpp"
#include "../native_abi.hpp"
#include "../native_abi_summary.hpp"
#include "../native_dominance.hpp"
#include "../native_exception.hpp"
#include "../native_function.hpp"
#include "../native_local.hpp"
#include "../native_memory_ssa.hpp"
#include "../native_project.hpp"
#include <bit>
#include <set>

namespace dfa::native::ir {
namespace {
using U32=std::uint32_t;
using Bits=std::uint64_t;
using Step=BraunSSA::Step;
constexpr auto missing=FunctionCFG::absent;
struct Variable {
    enum Kind { Register, Flags, Stack } kind;
    unsigned id;
    Bits bits;
    std::int64_t offset=0;
    auto operator<=>(const Variable &) const=default;
    SSARegister reg() const {
        return {kind==Flags ? SSARegister::Bank::Flag : SSARegister::Bank::Gpr,id,bits};
    }
    MemoryUse slot() const {return {offset,unsigned(bits)};}
};

Bits low_bits(unsigned bits) {return bits>=64 ? ~Bits{} : (Bits{1}<<bits)-1;}
std::optional<Variable> physical(std::string_view name) {
    if (const auto read=stack_operand(name);read && read->offset)
        return Variable{Variable::Stack,unsigned(gpr_number(read->base)),read->bits,*read->offset};
    for (unsigned k=ZYDIS_REGISTER_AL;k<=ZYDIS_REGISTER_R15;++k) {
        const auto r=static_cast<ZydisRegister>(k);
        const auto id=gpr_number(r);
        if (id<0 || name!=ZydisRegisterGetString(r)) continue;
        const auto bits=ZydisRegisterGetWidth(ZYDIS_MACHINE_MODE_LONG_64,r);
        return Variable{Variable::Register,unsigned(id),
            low_bits(bits)<<((r>=ZYDIS_REGISTER_AH && r<=ZYDIS_REGISTER_BH) ? 8 : 0)};
    }
    return {};
}
std::string at(U32 rva) {return "+0x"+hex_rva(rva);}
bool memory(const ZydisDecodedOperand &a) {
    return a.type==ZYDIS_OPERAND_TYPE_MEMORY && a.mem.type!=ZYDIS_MEMOP_TYPE_AGEN;
}
bool simple_slot(const ZydisDecodedOperand &a,const MicroOp &op) {
    return frame_slot(a,op.ins->address_width) && a.size && !(a.size&7) &&
           !(op.ins->attributes&(ZYDIS_ATTRIB_HAS_REP|ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE));
}
struct Demand {
    unsigned pos;
    Variable var;
    bool forward;
    auto operator<=>(const Demand &) const=default;
};
struct Guard {unsigned branch,via;};
struct Node {
    enum Mark { Seed=1,Data=2,Control=4,Boundary=8,Input=16,Use=32 };
    unsigned marks=0;
    bool inputs=false,propagated=false,controlled=false;
};
// A short ID embeds both the branch address and the arm, so skip/limit
// can never separate a row from the evidence needed to interpret it.
std::string expression(const Image &image,U32 pc,const MicroOp &op) {
    if (!op || op.ins->encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || op.ins->address_width!=64 ||
        op.ins->operand_count_visible!=2 || op.operands.size()<2 || micro::opaque(*op.ins) ||
        (op.ins->attributes&(ZYDIS_ATTRIB_HAS_LOCK|ZYDIS_ATTRIB_HAS_SEGMENT|ZYDIS_ATTRIB_HAS_REP|
                            ZYDIS_ATTRIB_HAS_REPE|ZYDIS_ATTRIB_HAS_REPNE|ZYDIS_ATTRIB_HAS_BND))) return {};
    switch (op.ins->mnemonic) {
    case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_LEA: case ZYDIS_MNEMONIC_CMP:
    case ZYDIS_MNEMONIC_TEST: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
    case ZYDIS_MNEMONIC_MOVZX: break;
    default: return {};
    }
    for (const auto &v:op.operands.first(2)) {
        if (v.type==ZYDIS_OPERAND_TYPE_REGISTER && (gpr_number(v.reg.value)<0 ||
            gpr_number(v.reg.value)>=16)) return {};
        if (v.type==ZYDIS_OPERAND_TYPE_MEMORY && op.ins->mnemonic!=ZYDIS_MNEMONIC_LEA &&
            op.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    }
    FunctionOp stmt{};
    stmt.ins=*op.ins;
    std::copy_n(op.operands.begin(),2,stmt.ops);
    return slice_assignment(image,pc,stmt);
}
struct Slice {
    const Image &image;
    const FunctionCFG &cfg;
    U32 root;
    const AbiDescriptor &abi;
    NativeAnswer &answer;
    std::vector<Node> nodes;
    std::vector<std::vector<Guard>> guards;
    std::vector<std::vector<unsigned>> controlled;
    std::vector<bool> visited;
    std::vector<Demand> work;
    std::set<Demand> seen;
    std::vector<unsigned> pending;
    std::set<std::string> gaps;
    AbiBudget budget{SliceLimits::work};
    std::string assumption,brief;
    std::set<unsigned> entry_regs;
    bool entry_flags=false,entry_stack=false;

    Slice(const Image &im,const FunctionCFG &graph,U32 entry,NativeAnswer &out)
        : image(im),cfg(graph),root(entry),abi(abi_at(im,entry)),answer(out),
          nodes(cfg.instructions.size()),guards(cfg.blocks.size()),controlled(cfg.blocks.size()),visited(cfg.blocks.size()) {}
    U32 ip(unsigned i) const {return cfg.instructions[i].ip;}
    MicroOp read(unsigned i) const {return cfg.micro_ir().read(image,ip(i),cfg.instructions[i].length);}
    bool call(unsigned i) const {return cfg.instructions[i].flow==Flow::Call;}
    void gap(std::string why) {gaps.insert(std::move(why));}
    void mark(unsigned i,unsigned flags) {
        if (!nodes[i].marks) pending.push_back(i);
        nodes[i].marks|=flags;
    }
    void boundary(unsigned i,const char *why) {
        mark(i,Node::Boundary);
        gap(why);
    }
    void add(unsigned i,Variable v,bool forward=false) {
        if (!v.bits || i==missing || !budget.spend()) return;
        if (work.size()>=SliceLimits::facts) {gap("slice fact limit");return;}
        if (seen.insert({i,v,forward}).second) work.push_back({i,v,forward});
    }

    // Postdominators suppress a condition at its join. A missing successor
    // is an exit, never evidence that the other branch must execute.
    void controls() {
        CFGOrder out,in;
        const auto exit=unsigned(cfg.blocks.size());
        const auto built=out.link(exit+1,2*exit,[&](unsigned b,auto &edges) {
            if (b==exit) return true;
            const auto &block=cfg.blocks[b];
            const auto first=edges.size();
            cfg.successors(b,[&](unsigned n){edges.push_back(n);});
            if (block.exit==FunctionCFG::Exit::Unresolved) gap("unresolved transfer");
            if (edges.size()==first || (cfg.instructions[block.last].flow==Flow::Conditional && !block.split()) ||
                block.exit==FunctionCFG::Exit::Unresolved) edges.push_back(exit);
            return budget.spend(unsigned(edges.size()-first));
        });
        if (!built || !out.transpose(in)) {gap("control graph incomplete");return;}
        Dominators post(exit,in.offsets,in.edges,[&](unsigned b,auto visit) {
            for (auto n:out.successors(b)) visit(n);
        });
        unsigned count=0;
        for (unsigned b=0;b<exit;++b) {
            if (!post.reachable(b)) {gap("control with no known exit");continue;}
            const auto successors=out.successors(b);
            if (successors.size()<2) continue;
            for (auto via:successors) {
                if (!post.reachable(via)) {gap("nonreturning control arm");continue;}
                for (auto n=via;n!=exit && n!=post.immediate(b);n=post.immediate(n)) {
                    if (++count>SliceLimits::guards || !budget.spend()) {gap("control dependence limit");return;}
                    guards[n].push_back({b,via});
                    controlled[b].push_back(n);
                }
            }
        }
    }

    // Each backward stack request is in a single unchanged frame epoch.
    MemoryDef definition(unsigned i,const Variable &v) {
        const auto op=read(i);
        if (!op || micro::opaque(*op.ins) || call(i) || op.gpr(v.id).written) {
            boundary(i,"stack base, opaque instruction or call boundary");
            return MemoryDef::barrier();
        }
        if (!op.memory().writes) return {};
        MemoryDef def;
        for (const auto &a:op.operands) {
            if (!memory(a) || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (def.bytes || !simple_slot(a,op) || gpr_number(a.mem.base)!=int(v.id) ||
                (a.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) {
                boundary(i,"possible stack alias");
                return MemoryDef::barrier();
            }
            def={a.mem.disp.value,a.size/8};
        }
        if (!def.bytes || def.alias(v.slot())==AliasClass::PartialAlias) {
            boundary(i,"partial or unknown stack write");
            return MemoryDef::barrier();
        }
        return def;
    }

    void inputs(unsigned i) {
        if (nodes[i].inputs) return;
        nodes[i].inputs=true;
        const auto op=read(i);
        if (!op || micro::opaque(*op.ins)) {boundary(i,"opaque input");return;}
        const auto flags=op.flags();
        if (flags.read) add(i,{Variable::Flags,0,flags.read});
        unsigned reads=op.gprs().read;
        // A call seed supplies candidate argument positions separately.
        if (call(i)) reads&=~(1u<<4);
        for (;reads;reads&=reads-1) {
            const auto id=unsigned(std::countr_zero(reads));
            add(i,{Variable::Register,id,op.gpr(id).read});
        }
        for (const auto &a:op.operands) {
            if (!(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
            if (memory(a)) {
                if (simple_slot(a,op))
                    add(i,{Variable::Stack,unsigned(gpr_number(a.mem.base)),a.size,a.mem.disp.value});
                else boundary(i,"external memory input");
            }
            if (a.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(a.reg.value)<0 &&
                enclosing64(a.reg.value)!=ZYDIS_REGISTER_RFLAGS && enclosing64(a.reg.value)!=ZYDIS_REGISTER_RIP)
                boundary(i,"non-GPR input");
        }
    }
    void backward(unsigned i,const Variable &v) {
        BraunSSA::Sources sources;
        if (v.kind==Variable::Stack) {
            MemorySSA memory_ssa(cfg,root,i,budget.remaining,v.slot(),[&](unsigned p){return definition(p,v);});
            sources=memory_ssa.sources();
        } else {
            BraunSSA regs(cfg,root,i,budget.remaining,image,v.reg(),[&](unsigned p,const MicroOp &) {
                boundary(p,"opaque or call clobber");
                return Step::Barrier;
            });
            sources=regs.sources();
        }
        if (sources.unresolved) gap("unknown reaching definition");
        if (sources.from_entry) {
            mark(cfg.index_at(root),Node::Input);
            if (v.kind==Variable::Register) entry_regs.insert(v.id);
            else if (v.kind==Variable::Flags) entry_flags=true;
            else entry_stack=true;
        }
        for (auto writer:sources.writers) {
            mark(writer,Node::Data);
            if (v.kind!=Variable::Stack) {
                const auto op=read(writer);
                if (!op) {boundary(writer,"unavailable definition");continue;}
                const auto acc=v.reg().access(op);
                if (v.kind==Variable::Flags && (op.flags().undefined&v.bits)) boundary(writer,"undefined flag");
                auto retained=v;
                retained.bits&=~acc.replaced;
                add(writer,retained);
                if (!(acc.written&~acc.zero)) continue;
            }
            inputs(writer);
        }
    }

    void next(unsigned i,const Variable &v) {
        if (!v.bits) return;
        const auto b=cfg.owner[i];
        if (i!=cfg.blocks[b].last) add(i+1,v,true);
        else cfg.successors(b,[&](unsigned n){add(cfg.blocks[n].first,v,true);});
    }
    // A guard can additionally affect constants and zeroed high bits
    // even if an ordinary data use of this instruction was seen first.
    // Each instruction can be visited at most once per kind.
    void outputs(unsigned i,const MicroOp &op,bool conditional) {
        if (!conditional && nodes[i].propagated) return;
        nodes[i].propagated=true;
        if (!op || micro::opaque(*op.ins) || call(i)) {boundary(i,"opaque or call output");return;}
        for (auto bits=op.gprs().written;bits;bits&=bits-1) {
            const auto id=unsigned(std::countr_zero(bits));
            const auto acc=op.gpr(id);
            next(i,{Variable::Register,id,conditional ? acc.written : acc.written&~acc.zero});
        }
        const auto f=op.flags();
        const auto affected=f.written&~(f.undefined|(conditional ? 0u : f.zero|f.one));
        if (affected) next(i,{Variable::Flags,0,affected});
        // Flag bank id 1 carries undefined bits until a read or kill.
        // Unused undefined flags (e.g. AF after TEST) add no gap.
        if (f.undefined) next(i,{Variable::Flags,1,f.undefined});
        if (op.vectors().written) boundary(i,"non-GPR output");
        for (const auto &a:op.operands) {
            if (!memory(a) || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_WRITE)) continue;
            if (simple_slot(a,op) && !op.gpr(unsigned(gpr_number(a.mem.base))).written)
                next(i,{Variable::Stack,unsigned(gpr_number(a.mem.base)),a.size,a.mem.disp.value});
            else boundary(i,"external or moving-frame output");
        }
        const auto b=cfg.owner[i];
        if (i!=cfg.blocks[b].last || controlled[b].empty()) return;
        mark(i,Node::Control);
        for (auto child:controlled[b]) {
            for (unsigned p=cfg.blocks[child].first;p<=cfg.blocks[child].last;++p) {
                if (!budget.spend()) return;
                if (cfg.instructions[p].flow==Flow::Jump) continue;
                if (!nodes[p].controlled) {
                    nodes[p].controlled=true;
                    mark(p,Node::Use);
                    dependent.push_back(p);
                }
            }
        }
    }
    std::vector<unsigned> dependent;
    void forward(unsigned i,Variable v) {
        const auto op=read(i);
        const bool undefined=v.kind==Variable::Flags && v.id==1;
        if (!op || micro::opaque(*op.ins) || call(i)) {
            if (!undefined) boundary(i,"opaque or call boundary");
            return;
        }
        if (op.ins->mnemonic==ZYDIS_MNEMONIC_RET) {
            if (v.kind==Variable::Register && v.id==0) {
                mark(i,Node::Use);
                result_return.insert(i);
            }
            return;
        }
        bool use=false;
        if (v.kind==Variable::Stack) {
            for (const auto &a:op.operands) {
                if (!memory(a) || !(a.actions&ZYDIS_OPERAND_ACTION_MASK_READ)) continue;
                if (!simple_slot(a,op) || gpr_number(a.mem.base)!=int(v.id))
                    boundary(i,"possible stack read alias");
                else if (MemoryDef{a.mem.disp.value,a.size/8}.alias(v.slot())!=AliasClass::NoAlias)
                    use=true;
            }
            if (definition(i,v).alias(v.slot())!=AliasClass::NoAlias) v.bits=0;
        } else {
            const auto acc=v.reg().access(op);
            use=acc.read!=0;
            v.bits&=~acc.replaced;
        }
        if (use && undefined) boundary(i,"undefined flag");
        if (use) {mark(i,Node::Use);outputs(i,op,false);}
        next(i,v);
    }
    std::set<unsigned> result_return;

    bool seed(unsigned i,std::string_view name,bool ahead) {
        const auto entry=cfg.index_at(root);
        if (name=="call" && call(i)) {
            mark(i,Node::Seed);
            if (ahead) {
                if (cfg.instructions[i].no_return) return false;
                assumption="assumes call returns in RAX";
                brief="?call->rax";
                next(i,{Variable::Register,0,~Bits{}});
            } else {
                assumption="possible ABI GPR inputs";
                brief="?ABI:gpr";
                for (auto id:abi.gprs) add(i,{Variable::Register,id,~Bits{}});
                gap("call argument use, stack and vector inputs unverified");
                inputs(i);
            }
            return true;
        }
        if (name=="ret" || name=="return") {
            assumption="possible RAX result";
            brief="?ret=rax";
            bool found=false;
            for (unsigned p=0;p<cfg.instructions.size();++p) {
                if (i!=entry && p!=i) continue;
                const auto op=read(p);
                if (!op || op.ins->mnemonic!=ZYDIS_MNEMONIC_RET) continue;
                mark(p,Node::Seed);
                add(p,{Variable::Register,0,~Bits{}},ahead);
                found=true;
            }
            if (ahead) gap("caller outside function");
            return found;
        }
        if (name.starts_with("arg") || name.starts_with("var:")) {
            auto project=(!image.project && name.starts_with("var:")) ? Project::automatic(image,root) : nullptr;
            const auto *decl=project ? project.get() : image.project.get();
            if (decl && name.starts_with("var:") && name.size()>4) {
                const auto &locals=decl->local_variables();
                std::optional<Variable> local;
                const auto pc=ip(i);
                for (const auto &v:locals.registers) {
                    if (v.name!=name.substr(4) || v.begin>pc || v.end<=pc) continue;
                    if (local || std::uint64_t(pc)+cfg.instructions[i].length>v.end) return false;
                    local=physical(v.reg);
                    if (!local || std::ranges::any_of(locals.registers,[&](const auto &other) {
                        return &other!=&v && other.reg==v.reg && other.begin<=pc && pc<other.end;
                    })) return false;
                    assumption="debug "+v.name+" in "+std::string(v.reg);
                }
                if (local) {
                    mark(i,Node::Seed);
                    add(i,*local,ahead);
                    return true;
                }
            }
            if (i!=entry) return false;
            for (unsigned j=0;j<abi.gprs.size();++j) {
                const auto p=decl ? decl->parameter(root,j) : Project::Parameter{};
                const bool named=name.starts_with("var:") && !p.name.empty() && p.name==name.substr(4);
                if (name!="arg"+std::to_string(j+1) && !named) continue;
                if (named && (!p.bits || p.bits>64 || !decl->floating_parameter(root,j,p.bits).empty())) return false;
                assumption=(named ? "assumes declared " : "assumes integer ")+std::string(name)+
                    " in "+ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+abi.gprs[j]));
                if (!named) brief="?int "+std::string(name)+"="+
                    ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+abi.gprs[j]));
                mark(i,Node::Seed);
                add(i,{Variable::Register,abi.gprs[j],named ? low_bits(p.bits) : ~Bits{}},ahead);
                return true;
            }
            return false;
        }
        if (const auto v=physical(name)) {
            mark(i,Node::Seed);
            add(i,*v,ahead);
            return true;
        }
        return false;
    }

    void solve() {
        std::size_t cursor=0,uses=0,marks=0;
        while (budget.remaining && (cursor<work.size() || uses<dependent.size() || marks<pending.size())) {
            if (marks<pending.size()) {
                const auto b=cfg.owner[pending[marks++]];
                if (visited[b]) continue;
                visited[b]=true;
                for (const auto &g:guards[b]) {
                    if (!budget.spend()) return;
                    const auto p=cfg.blocks[g.branch].last;
                    mark(p,Node::Control);
                    inputs(p);
                }
            } else if (uses<dependent.size()) {
                const auto p=dependent[uses++];
                outputs(p,read(p),true);
            } else {
                const auto demand=work[cursor++];
                if (demand.forward) forward(demand.pos,demand.var);
                else backward(demand.pos,demand.var);
            }
        }
    }
    void render(const NativeRequest &request) {
        if (!budget.remaining) gap("slice work limit");
        for (auto i:pending)
            if (guards[cfg.owner[i]].size()>SliceLimits::guards_per_row) gap("guard display limit");
        const bool compact=request.mode==NativeMode::Explain;
        unsigned count=0;
        for (unsigned i=0;i<nodes.size();++i) {
            const auto flags=nodes[i].marks;
            if (!flags || count++<request.skip) continue;
            if (answer.lines.size()>=request.limit) {answer.limited=true;break;}
            std::string line;
            if (flags&Node::Seed) line+="seed ";
            if (flags&Node::Input) {
                line+="entry input";
                for (auto id:entry_regs)
                    if (id<16) line+=" "+std::string(ZydisRegisterGetString(static_cast<ZydisRegister>(ZYDIS_REGISTER_RAX+id)));
                if (entry_flags) line+=" flags";
                if (entry_stack) line+=" stack";
                line+=" ";
            }
            if (flags&Node::Data) line+="def ";
            if (flags&Node::Control) line+="guard ";
            if (flags&Node::Boundary) line+="boundary ";
            if (flags&Node::Use) line+="use ";
            if (flags==Node::Input) line.pop_back();
            else {
                char buf[256]{};
                const auto op=read(i);
                const auto expr=compact ? expression(image,ip(i),op) : std::string{};
                if (!expr.empty()) line+=expr;
                else if (op && ZYAN_SUCCESS(ZydisFormatterFormatInstruction(&intel_decoder().formatter,
                    op.ins,op.operands.data(),op.ins->operand_count_visible,buf,sizeof(buf),
                    image.pe.image_base+ip(i),nullptr))) line+=buf;
                else {line+="?";gap("instruction unavailable");}
            }
            unsigned last=missing,shown=0;
            for (const auto &g:guards[cfg.owner[i]]) {
                if (shown++>=SliceLimits::guards_per_row) {line+=" [more guards unresolved]";break;}
                const auto &block=cfg.blocks[g.branch];
                if (last==g.branch) {line.pop_back();line+=compact ? "|" : " or ";}
                else if (compact) line+=" [@"+hex_rva(ip(block.last))+":";
                else line+=" [via "+at(ip(block.last))+" ";
                if (block.taken==g.via) line+=compact ? "T" : "taken";
                else if (block.fall==g.via) line+=compact ? "F" : "fall";
                else line+=at(ip(cfg.blocks[g.via].first));
                last=g.branch;
                line+="]";
            }
            if (!assumption.empty()) line+=" ["+(compact && !brief.empty() ? brief : assumption)+"]";
            if (result_return.contains(i) && !assumption.starts_with("possible RAX")) line+=compact ? " [?ret=rax]" : " [possible RAX result]";
            answer.lines.push_back({ip(i),std::move(line)});
            if (request.source_map) {
                answer.lines.back().has_sources=true;
                answer.sources.push_back({{ip(i)},{1}});
            }
        }
        for (const auto &why:gaps) answer.scope+="; partial: "+why;
    }
};
}

NativeAnswer program_slice(const Image &image,FlowSession &flow,const NativeRequest &request,ExceptionCache &exceptions) {
    NativeAnswer answer;
    const auto text=request.location.substr(sizeof("slice:")-1);
    const bool ahead=text.starts_with("forward:");
    const auto comma=text.rfind(',');
    if ((!ahead && !text.starts_with("back:")) || comma==text.npos || comma<=text.find(':')+1 ||
        !request.from.empty() || request.function_batch) {
        answer.error="expected slice:back:ADDR,VALUE or slice:forward:ADDR,VALUE without --from";
        return answer;
    }
    const auto start=text.find(':')+1;
    const auto address=image.resolve(text.substr(start,comma-start));
    if (!address || image.at(*address,true).empty()) {answer.error="expected executable slice address";return answer;}
    const auto home=image.function_home(*address);
    const auto range=home ? FlowRange{home->first,home->second} : FlowRange{*address,{}};
    const auto &code=flow.catalog_listing(range);
    answer.scope=ahead ? "forward slice" : "backward slice";
    answer.scope+="; ordinary paths; input before instruction; owner "+at(range.start);
    if (code.ops.size()>SliceLimits::instructions) {
        answer.scope+="; partial: slice instruction limit";
        return answer;
    }
    std::shared_ptr<const CFGExceptionEdges> eh;
    if (const auto runtime=image.runtime_piece(range.start);runtime && exception_key(image,*runtime)) {
        eh=exceptions.get(*runtime,true).graph_edges();
        answer.scope+="; partial: exception transfers outside normal slice";
    }
    const FunctionCFG cfg(code,eh,range);
    const auto pos=cfg.index_at(*address);
    if (pos==missing || cfg.index_at(range.start)==missing) {
        answer.error="slice address must be a decoded instruction boundary";
        return answer;
    }
    Slice slice(image,cfg,range.start,answer);
    if (!home) slice.gap("function bounds unverified");
    if (!code.partial.empty()) slice.gap(code.partial);
    if (code.overlapping || code.resume || code.switch_limited || cfg.has_extra_entry(range.start))
        slice.gap("multiple entries or incomplete control flow");
    std::string returns;
    append_return_gap(returns,image,code.ops);
    if (!returns.empty()) slice.gap(returns.substr(2));
    slice.controls();
    if (!slice.seed(pos,text.substr(comma+1),ahead)) {
        answer.error="invalid slice seed: GPR, mem32[rsp+32], entry argN or var:NAME, call at CALL, return at entry or RET";
        return answer;
    }
    slice.solve();
    slice.render(request);
    qualify_stack_dispatch(answer,code.switches);
    return answer;
}
} // namespace dfa::native::ir
