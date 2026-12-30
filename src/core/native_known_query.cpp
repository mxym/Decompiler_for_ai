#include "native_function.hpp"
#include "native_known_query.hpp"
#include "native_known_write.hpp"
#include "native_register_ssa.hpp"
#include <list>
#include <unordered_map>

namespace dfa::native {
using U64=std::uint64_t;
using U32=std::uint32_t;

// The owner is a frozen FunctionCFG. Entries retain only numeric facts
// and the work used by a complete query, never pointers to FunctionOps,
// SSA nodes or a caller's remaining budget.
struct KnownCache {
    struct Entry {
        U64 key;
        unsigned cost;
        IntegerProof result;
    };
    std::list<Entry> recent;
    std::unordered_map<U64,std::list<Entry>::iterator> index;
    std::size_t storage_bytes() const {
        return sizeof(*this)+index.bucket_count()*sizeof(void *)+
               recent.size()*(sizeof(Entry)+sizeof(decltype(index)::value_type)+6*sizeof(void *));
    }
    std::optional<IntegerProof> lookup(U64 key,unsigned &work) {
        const auto it=index.find(key);
        if (it==index.end()) return {};
        const auto entry=it->second;
        recent.splice(recent.begin(),recent,entry);
        if (entry->cost>work) {
            work=0;
            return IntegerProof{.bounded=true};
        }
        work-=entry->cost;
        return entry->result;
    }
    void remember(U64 key,unsigned cost,const IntegerProof &result) {
        if (result.bounded) return;
        recent.push_front({key,cost,result});
        index.emplace(key,recent.begin());
        while (recent.size()>128) {
            index.erase(recent.back().key);
            recent.pop_back();
        }
    }
};

KnownCache &FunctionCFG::known_cache() const {
    if (!numeric) numeric=std::make_shared<KnownCache>();
    return *numeric;
}
std::size_t FunctionCFG::known_bytes() const {
    return numeric ? numeric->storage_bytes()+2*sizeof(void *) : 0;
}

unsigned integer_work(const FunctionCFG &cfg,IntegerScope scope) {
    if (scope==IntegerScope::Local) return 512;
    const auto cost=4*cfg.instructions.size()+4*cfg.parents.size()+128;
    return static_cast<unsigned>(std::clamp<std::size_t>(cost,512,65536));
}

namespace {
using V=fixed_width::KnownFacts;
using Bound=fixed_width::Bound;
using Reg=ZydisRegister;
using Step=BraunSSA::Step;
using fixed_width::byte_shift;
constexpr unsigned none=FunctionCFG::absent;

// Each register read expands into the requested SSA slice only. Other
// registers are requested at the actual writer, never at the later use.
// Operands point into the same graph so a loop-carried definition can
// depend on itself through a sequence of copies and arithmetic writes.
// The same facts are requested during rendering and on a frozen
// listing. Keep the proof boundary in the source view. A synthetic
// rendering edge must never supply a missing incoming instruction.
struct Program {
    const Image &image;
    const FunctionCFG &cfg;
    U32 entry;
    const FunctionCode *code=nullptr;
    const FlowListing *listing=nullptr;
    const IntegerInputs *actual=nullptr;

    const FunctionOp &at(unsigned pos) const {
        return code->ops.find(cfg.instructions[pos].ip)->second;
    }
    MicroOp decode(unsigned pos) const {
        const auto &op=cfg.instructions[pos];
        if (code) return micro_op(image,*code,op.ip,at(pos));
        return cfg.micro_ir().read(image,op.ip,op.length);
    }
    bool alternate(unsigned pos) const {
        const auto b=cfg.owner[pos];
        if (cfg.blocks[b].first==pos && (cfg.external(b) || cfg.call_entry(b,entry))) return true;
        if (!code) return false;
        const auto &op=at(pos);
        return op.non_branch_entry || op.remote_label || op.indirect_entry;
    }
    unsigned incoming(unsigned pos) const {
        if (code) return at(pos).incoming;
        if (!listing) return unsigned(!cfg.predecessors(cfg.owner[pos]).empty());
        const auto ip=cfg.instructions[pos].ip;
        const auto it=std::ranges::lower_bound(listing->labels,ip);
        if (it==listing->labels.end() || *it!=ip) return 0;
        const auto ordinal=std::size_t(it-listing->labels.begin());
        return ordinal<listing->incoming.size() ? listing->incoming[ordinal] : 1u;
    }
    bool named(unsigned pos) const { return code && at(pos).names; }
    bool target(unsigned pos,unsigned block) const {
        if (code) return at(pos).destination==&at(cfg.blocks[block].first);
        return cfg.instructions[pos].target==cfg.instructions[cfg.blocks[block].first].ip;
    }

    // Track a single mandatory guard chain ending at a branch. Only
    // whole incoming edges from earlier blocks can extend a chain.
    // Unsupported instructions sever the older facts, leaving the
    // suffix valid with entirely unconstrained inputs.
    PathDecision path(unsigned branch,unsigned &work,unsigned &fuel,bool prefix=false) const {
        if (branch>=cfg.instructions.size() || named(branch) || !fuel || !work) return {};
        const auto jump=decode(branch);
        if (!jump) return {};
        struct Part { unsigned first,end; bool taken; };
        std::vector<Part> pieces;
        auto b=cfg.owner[branch];
        unsigned end=branch;
        bool taken=false;
        for (;;) {
            const auto &block=cfg.blocks[b];
            const auto length=std::min(end-block.first,fuel);
            if (length>work) {work=0;return {};}
            if (length) pieces.push_back({end-length,end,taken});
            fuel-=length;
            work-=length;
            if (!fuel || !work || length!=end-block.first || alternate(block.first) ||
                cfg.instructions[block.first].ip==entry) break;
            const auto parents=cfg.predecessors(b);
            if (parents.size()!=1) break;
            const auto &prev=cfg.blocks[parents.front()];
            const auto &tail=cfg.instructions[prev.last];
            if (prev.last>=block.first || prev.taken==prev.fall ||
                (prev.taken!=b && prev.fall!=b) || tail.flow!=Flow::Conditional ||
                tail.target==UINT32_MAX || tail.target==tail.ip+tail.length) break;
            taken=prev.taken==b;
            if (prefix && (taken || prev.taken==none || !target(prev.last,prev.taken))) return {};
            if (taken && !target(prev.last,b)) break;
            if (!taken && (incoming(block.first) || tail.ip+tail.length!=cfg.instructions[block.first].ip)) break;
            b=parents.front();
            end=prev.last+1;
        }
        if (prefix && (pieces.empty() || pieces.back().first || incoming(0) || alternate(0) ||
                       incoming(branch) || alternate(branch))) return {};
        fixed_width::EdgeConstraints facts;
        PathDecision out;
        for (auto it=pieces.rbegin();it!=pieces.rend();++it) {
            for (auto pos=it->first;pos<it->end;++pos) {
                const auto op=decode(pos);
                if (!op || named(pos) || !facts.step(*op.ins,op.operands.data(),it->taken && pos+1==it->end)) {
                    if (prefix) return {};
                    facts=fixed_width::EdgeConstraints{};
                    out={};
                    continue;
                }
                if (cfg.instructions[pos].flow!=Flow::Conditional) continue;
                out.last=cfg.instructions[pos].ip;
                out.last_taken=it->taken;
                if (!out.count++) { out.first=out.last; out.first_taken=it->taken; }
            }
        }
        out.direction=facts.forced(*jump.ins);
        return out;
    }
};

struct IntegerQuery : Program {
    IntegerScope scope;
    unsigned &work;
    const IntegerPreservation *preserves=nullptr;
    IndexWindow *window=nullptr;
    unsigned guards=2048;
    bool bounded=false,unchanged_entry=false;
    bool intervals=actual && std::ranges::any_of(actual->loads,[](const auto &n){return n.value!=n.last;});
    ProofRange witnesses;
    struct Node {
        enum Kind { Read,Unknown,Merge,Write,Guard,Actual } kind;
        unsigned position,reg;
        unsigned input=none,user=none;
        unsigned slot=0;
        unsigned changes=0;
        bool queued=true;
    };
    struct Link {
        unsigned source,target,role,next_input,next_user;
    };
    struct Write {
        MicroOp op;
        MicroAccess access;
        unsigned position;
        bool address;
    };
    struct Guard {
        unsigned cc,width,shift,other_shift=0;
        U64 rhs=0;
        bool test=false;
        unsigned bias=0;
    };
    std::vector<Node> nodes;
    std::vector<Link> links;
    std::vector<Write> writes;
    std::vector<Guard> bounds;
    std::unordered_map<U64,unsigned> reads;
    // A grouped caller projection shares the physical definition and
    // the guarded incoming edges, even when the uses have different IPs.
    std::optional<std::unordered_map<U64,unsigned>> equations;

    bool spend() {
        if (!work) { bounded=true; return false; }
        --work;
        return true;
    }
    bool probe() {
        if (!guards || !spend()) return false;
        --guards;
        return true;
    }
    unsigned add(Node::Kind kind,unsigned pos=0,unsigned reg=0) {
        const auto id=static_cast<unsigned>(nodes.size());
        nodes.push_back({kind,pos,reg});
        return id;
    }
    void link(unsigned target,unsigned source,unsigned role=0) {
        const auto id=static_cast<unsigned>(links.size());
        links.push_back({source,target,role,nodes[target].input,nodes[source].user});
        nodes[target].input=nodes[source].user=id;
    }
    unsigned read(unsigned pos,unsigned reg) {
        if (reg>=16 || reg==4) return 0;
        const auto key=U64(pos)*16+reg;
        auto [it,fresh]=reads.try_emplace(key,0);
        if (fresh) it->second=add(Node::Read,pos,reg);
        return it->second;
    }
    std::optional<bool> forced(unsigned branch) {
        if (window || scope!=IntegerScope::Index || !guards) return {};
        const auto result=path(branch,work,guards);
        if (!work) bounded=true;
        if (result.direction) witnesses.include(cfg.instructions[branch].ip);
        return result.direction;
    }
    bool dead_fall(unsigned parent) {
        if (scope!=IntegerScope::Index || !guards) return false;
        const auto &block=cfg.blocks[parent];
        if (incoming(block.first) || alternate(block.first)) return false;
        const auto preds=cfg.predecessors(parent);
        if (preds.size()!=1) return false;
        const auto &from=cfg.blocks[preds.front()];
        return from.fall==parent && from.taken!=parent && cfg.instructions[from.last].flow==Flow::Conditional &&
               forced(from.last)==true;
    }
    struct Writer {
        unsigned position=none;
        MicroOp op;
    };
    // Search only the straight-line prefix. An intervening write to the
    // value being constrained invalidates the captured comparison, even
    // if it leaves the predicate byte and the flags untouched.
    Writer local_writer(unsigned before,unsigned reg,SSARegister wanted) {
        const auto first=cfg.blocks[cfg.owner[before]].first;
        for (auto pos=before;pos>first;) {
            if (!probe()) return {};
            auto item=decode(--pos);
            if (!item) return {};
            const auto &ins=*item.ins;
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
                fixed_width::literal_barrier(ins,image.pe.subsystem) || item.gpr(reg).written) return {};
            if (wanted.access(item).written) return {pos,std::move(item)};
        }
        return {};
    }
    Writer condition(unsigned pos,unsigned reg,const MicroOp &op) {
        const auto flags=op.flags().read;
        return flags ? local_writer(pos,reg,{SSARegister::Bank::Flag,0,flags}) : Writer{};
    }
    static Step transfer_edge(const auto &item,const ZydisDecodedInstruction &ins) {
        if (item.target==UINT32_MAX || ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return Step::Barrier;
        if (item.flow==Flow::Conditional &&
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return Step::Barrier;
        return Step::Pass;
    }
    // A comparison on a source lane also constrains its surviving
    // copy. Both must have stayed unchanged back to one physical MOV.
    // In particular, a byte guard cannot validate the upper word.
    bool compared_copy(unsigned at,unsigned reg,Reg operand,unsigned width) {
        if (!width || fixed_width::byte_shift(operand)) return false;
        const auto original=gpr_number(operand);
        if (original<0 || original==4) return false;
        const auto offered=std::min(work/8,guards);
        if (!offered) return false;
        unsigned left=offered;
        const BraunSSA ssa(cfg,entry,at,left,[&](unsigned i) {
            const auto op=decode(i);
            if (!op) return Step::Barrier;
            const auto &item=cfg.instructions[i];
            if (item.flow==Flow::Jump || item.flow==Flow::Conditional) return transfer_edge(item,*op.ins);
            if (fixed_width::literal_barrier(*op.ins,image.pe.subsystem) ||
                op.gpr(original).written) return Step::Barrier;
            return op.gpr(reg).written ? Step::Write : Step::Pass;
        });
        work-=offered-left;
        if (ssa.bounded() || !ssa.size() || ssa[ssa.root()].kind!=BraunSSA::Kind::Write || !probe()) return false;
        const auto writer=ssa[ssa.root()].position;
        const auto op=decode(writer);
        if (!op || op.ins->operand_count_visible!=2 ||
            (op.ins->mnemonic!=ZYDIS_MNEMONIC_MOV && op.ins->mnemonic!=ZYDIS_MNEMONIC_MOVZX) ||
            op.gpr(reg).replaced!=UINT64_MAX || op.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            gpr_number(op.operands[0].reg.value)!=int(reg)) return false;
        const auto &src=op.operands[1];
        if (src.type!=ZYDIS_OPERAND_TYPE_REGISTER || src.size<width ||
            gpr_number(src.reg.value)!=original || fixed_width::byte_shift(src.reg.value)) return false;
        witnesses.include(cfg.instructions[writer].ip);
        return true;
    }
    const IntegerInputs::Load *load(unsigned pos) const {
        if (!actual || actual->loads.empty()) return nullptr;
        const auto it=std::ranges::lower_bound(actual->loads,pos,{},&IntegerInputs::Load::position);
        return it!=actual->loads.end() && it->position==pos ? &*it : nullptr;
    }
    unsigned compare(const Writer &source,unsigned pos,unsigned reg,unsigned input,unsigned cc) {
        const auto &[at_cmp,cmp]=source;
        if (!cmp || cmp.ins->operand_count_visible!=2 || cc<2 || cc==10 || cc==11 ||
            (cmp.ins->mnemonic!=ZYDIS_MNEMONIC_CMP && cmp.ins->mnemonic!=ZYDIS_MNEMONIC_TEST)) return input;
        const bool test=cmp.ins->mnemonic==ZYDIS_MNEMONIC_TEST;
        if (test) {
            if (cc==2) return none;
            if (cc==3) return input;
            if (cc==6 || cc==7) cc-=2;
            if (cc==12 || cc==13) cc-=4;
        } else if (cc==8 || cc==9) return input;
        const auto matches=[&](const auto &arg) {
            return arg.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(arg.reg.value)==int(reg);
        };
        unsigned bias=0;
        bool reversed=!matches(cmp.operands[0]);
        if (reversed && !matches(cmp.operands[1])) {
            if (!(cmp.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE ||
                  (test && cmp.operands[1].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   cmp.operands[0].type==ZYDIS_OPERAND_TYPE_REGISTER &&
                   cmp.operands[0].reg.value==cmp.operands[1].reg.value))) return input;
            const auto &arg=cmp.operands[0];
            if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER) return input;
            if (!intervals || !compared_copy(at_cmp,reg,arg.reg.value,arg.size)) {
                // On the unsigned low arm, (x - first) <= span also
                // constrains a copy kept since before the subtraction.
                if (!window || test || (arg.size!=32 && arg.size!=64))
                    return input;
                const auto index=gpr_number(arg.reg.value);
                if (index<0 || index==4) return input;
                const auto tmp=local_writer(at_cmp,reg,{SSARegister::Bank::Gpr,unsigned(index),UINT64_MAX});
                if (!tmp.op || tmp.op.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || tmp.op.ins->address_width!=64 ||
                    tmp.op.ins->operand_count_visible!=2 || tmp.op.operands[0].reg.value!=arg.reg.value ||
                    !image.loader_unchanged(cfg.instructions[tmp.position].ip,tmp.op.ins->length) ||
                    !image.loader_unchanged(cfg.instructions[at_cmp].ip,cmp.ins->length)) return input;
                const auto &mem=tmp.op.operands[1].mem;
                if (mem.index!=ZYDIS_REGISTER_NONE || mem.disp.value>=0 || mem.disp.value<INT32_MIN) return input;
                bias=unsigned(-mem.disp.value);
                const auto high=fixed_width::low(arg.size),limit=cmp.operands[1].imm.value.u&high;
                const bool valid=(cc==2 || cc==6) && (cc!=2 || limit) && limit<=high-bias;
                if (gpr_number(mem.base)!=int(reg) &&
                    !compared_copy(tmp.position,reg,mem.base,arg.size)) return input;
                if (!valid) {
                    // A signed delta includes negative offsets. A
                    // wrapped end is not a single local window either.
                    *window={0,UINT64_MAX};
                    return input;
                }
                window->first=std::min<U64>(window->first,bias);
                window->last=std::max(window->last,bias+limit-unsigned(cc==2));
                witnesses.include(cfg.instructions[tmp.position].ip);
            }
            reversed=false;
        }
        if (reversed && !test) {
            if (cc>=12) cc^=3;
            else if (cc!=4 && cc!=5) cc^=5;
        }
        const auto &arg=cmp.operands[reversed],&other=cmp.operands[!reversed];
        const unsigned width=arg.size;
        if (width!=8 && width!=16 && width!=32 && width!=64) return input;
        const auto mask=fixed_width::low(width);
        Guard guard{cc,width,byte_shift(arg.reg.value)};
        guard.test=test;
        auto right=none;
        guard.bias=bias;
        if (other.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) guard.rhs=(other.imm.value.u&mask)+bias;
        else if (other.type==ZYDIS_OPERAND_TYPE_MEMORY && other.size==32 && width==32) {
            const auto *value=load(at_cmp);
            if (!value || value->last!=value->value) return input;
            guard.rhs=value->value;
        } else if (other.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (other.reg.value==arg.reg.value) {
                if (!test) return Bound(cc,width,0,0,nullptr).apply(V::exact(0)).is_bottom() ? none : input;
                guard.rhs=mask;
            } else {
                guard.other_shift=byte_shift(other.reg.value);
                right=read(at_cmp,gpr_number(other.reg.value));
            }
        } else return input;
        const auto id=add(Node::Guard,static_cast<unsigned>(bounds.size()));
        witnesses.include(cfg.instructions[at_cmp].ip);
        witnesses.include(cfg.instructions[pos].ip);
        bounds.push_back(guard);
        link(id,input);
        if (right!=none) link(id,right,1);
        return id;
    }
    // The control-flow CSR deduplicates parallel endpoints. If a Jcc has
    // the same destination on both arms, neither guard holds there.
    unsigned guarded(unsigned parent,unsigned dest,unsigned reg,unsigned input) {
        const auto &edge=cfg.blocks[parent];
        const auto pos=edge.last;
        if (edge.taken==edge.fall) return input;
        if (cfg.instructions[pos].flow!=Flow::Conditional)
            return edge.fall==dest && dead_fall(parent) ? none : input;
        const auto op=decode(pos);
        if (!op) return 0;
        const auto &ins=*op.ins;
        if (cfg.instructions[pos].target==UINT32_MAX || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return 0;
        const bool taken=edge.taken==dest;
        if (const auto fixed=forced(pos);fixed && *fixed!=taken) return none;
        unsigned cc=(ins.opcode&15)^!taken;
        if (cc<2 || cc==10 || cc==11) return input;
        const auto source=condition(pos,reg,op);
        if (!source.op) return input;
        const auto &writer=*source.op.ins;
        // OR==0 proves both input bytes zero. AND!=0 proves both
        // nonzero. Only the last exact SETcc for that byte can supply
        // the corresponding condition. A later flag writer before the
        // logic operation is harmless once SETcc has captured its bit.
        const bool clear=writer.mnemonic==ZYDIS_MNEMONIC_OR && cc==4;
        const bool set=writer.mnemonic==ZYDIS_MNEMONIC_AND && cc==5;
        if (!(clear || set)) return compare(source,pos,reg,input,cc);
        if (writer.operand_count_visible!=2) return input;
        Reg prior=ZYDIS_REGISTER_NONE;
        for (const auto &arg:source.op.operands.first(2)) {
            if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.size!=8 || arg.reg.value==prior) continue;
            const auto index=gpr_number(arg.reg.value);
            if (index<0) continue;
            prior=arg.reg.value;
            const auto byte=local_writer(source.position,reg,{SSARegister::Bank::Gpr,unsigned(index),
                                                             UINT64_C(255)<<byte_shift(prior)});
            if (!byte.op || byte.op.ins->meta.category!=ZYDIS_CATEGORY_SETCC ||
                byte.op.ins->opcode_map!=ZYDIS_OPCODE_MAP_0F || byte.op.ins->operand_count_visible!=1 ||
                byte.op.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                byte.op.operands[0].reg.value!=prior) continue;
            const auto captured=condition(byte.position,reg,byte.op);
            input=compare(captured,pos,reg,input,unsigned(byte.op.ins->opcode&15)^unsigned(clear));
            if (input==none) break;
        }
        return input;
    }
    static V constrain(Guard g,const V &v) {
        if (g.test && (g.cc==8 || g.cc==9)) {
            g.rhs&=U64{1}<<(g.width-1);
            g.cc=g.cc==8 ? 5 : 4;
        }
        if (g.test && g.cc>=14) {
            if (g.rhs!=fixed_width::low(g.width)) return v;
            g.test=false;
            g.rhs=0;
        }
        auto bound=Bound(g.cc,g.width,g.shift,g.rhs,nullptr,g.test);
        if (g.bias) bound.natural.first=g.bias;
        return v.refine(bound);
    }
    // A call target, an exceptional entry or an unverified indirect
    // predecessor cannot inherit an ordinary register value. A direct
    // predecessor must also have been linked to this exact instruction.
    bool complete(unsigned block) const {
        const auto first=cfg.blocks[block].first;
        if (scope==IntegerScope::Local || alternate(first)) return false;
        const bool counted=code || (listing && !listing->incoming.empty());
        auto expected=counted ? incoming(first) : 0u;
        for (const auto pred:cfg.predecessors(block)) {
            const auto &b=cfg.blocks[pred];
            if (b.taken==block) {
                if (!target(b.last,block)) return false;
                if (counted) {
                    if (!expected) return false;
                    --expected;
                }
            } else if (b.fall!=block) return false;
        }
        return !expected;
    }

    V transfer(const Write &def,const auto &source,unsigned &slot) const {
        std::optional<U64> number;
        if (const auto *it=load(def.position)) {
            if (it->value==it->last) number=it->value;
            else if (!def.access.operand && def.op.ins->mnemonic==ZYDIS_MNEMONIC_MOVZX &&
                     def.op.ins->operand_count_visible==2 && def.op.operands[0].size>=32 &&
                     def.op.operands[1].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                     def.op.operands[1].size && def.op.operands[1].size<32 &&
                     it->last<=fixed_width::low(def.op.operands[1].size))
                return fixed_width::Facts{}.range(it->value,it->last);
        }
        const auto memory=[&](const auto &,unsigned){return number;};
        return fixed_width::written_gpr(def.op,def.access,source,memory,scope==IntegerScope::Index,
                                        scope!=IntegerScope::Local,def.address ? &slot : nullptr);
    }
    void expand(unsigned id) {
        const auto use=nodes[id].position,reg=nodes[id].reg;
        const auto block=cfg.owner[use];
        auto writer=static_cast<unsigned>(writes.size());
        bool address=scope!=IntegerScope::Index;
        const auto inspect=[&](unsigned pos) {
            const auto &item=cfg.instructions[pos];
            if (cfg.owner[pos]!=block || pos>=use) {
                if (scope==IntegerScope::Local) return Step::Barrier;
                address=false;
            }
            auto instruction=decode(pos);
            if (!instruction) return Step::Barrier;
            const auto &ins=*instruction.ins;
            if (item.flow==Flow::Jump || item.flow==Flow::Conditional) return transfer_edge(item,ins);
            if (item.flow==Flow::Call && preserves && (*preserves)(pos,reg,ins)) return Step::Pass;
            if (fixed_width::literal_barrier(ins,image.pe.subsystem)) return Step::Barrier;
            const auto access=instruction.gpr(reg);
            if (address && (named(pos) || !visible_data(ins) || (instruction.gprs().written&(1u<<4))))
                address=false;
            if (!access.written) return Step::Pass;
            witnesses.include(item.ip);
            writes.push_back({std::move(instruction),access,pos,address});
            return Step::Write;
        };
        const BraunSSA ssa(cfg,entry,use,work,inspect);
        if (ssa.bounded()) { bounded=true; return; }
        const auto first=ssa.requested();
        if (id==1 && ssa.root()==BraunSSA::entry && cfg.blocks[block].first==0 &&
            !incoming(0) && !alternate(0)) unchanged_entry=true;
        // Keep the raw operands of each phi. Even if all refer to the
        // same register definition their individual bounds can differ.
        const auto seed=actual && (actual->known&(1u<<reg)) ?
            add(Node::Actual,0,reg) : 0u;
        const auto base=static_cast<unsigned>(nodes.size());
        const auto mapped=[&](unsigned arg) {
            if (arg==BraunSSA::entry) return seed;
            return arg<first ? 0u : arg==first ? id : base+(arg-first-1);
        };
        for (auto i=first+1;i<ssa.size();++i) add(Node::Unknown);
        for (auto i=first;i<ssa.size();++i) {
            const auto n=mapped(i);
            const auto &node=ssa[i];
            if (equations && !window && (node.kind==BraunSSA::Kind::Write || node.kind==BraunSSA::Kind::Phi)) {
                const bool write=node.kind==BraunSSA::Kind::Write;
                const auto key=(U64(write ? node.position : node.block)*16+reg)*2+write;
                const auto [it,fresh]=equations->try_emplace(key,n);
                if (!fresh) {
                    if (write) ++writer;
                    nodes[n].kind=Node::Merge;
                    link(n,it->second);
                    continue;
                }
            }
            if (node.kind==BraunSSA::Kind::Write) {
                const auto &def=writes[writer];
                nodes[n].kind=Node::Write;
                nodes[n].position=writer++;
                nodes[n].reg=reg;
                // Discover dependencies using unconstrained source
                // values. No provisional value is published as a fact.
                unsigned ignored=0;
                transfer(def,[&](Reg r,unsigned * =nullptr) {
                    const auto source=gpr_number(r);
                    link(n,read(def.position,source),source);
                    return V::top();
                },ignored);
            } else if (node.kind==BraunSSA::Kind::Phi && complete(node.block)) {
                nodes[n].kind=Node::Merge;
                for (auto [pred,arg]:ssa.inputs(i)) {
                    auto in=mapped(arg);
                    if (pred!=none) in=guarded(pred,node.block,reg,in);
                    if (in!=none) link(n,in);
                }
            } else nodes[n].kind=Node::Unknown;
        }
    }

    V evaluate(const Node &node,const std::vector<V> &values,unsigned &slot) {
        if (node.kind==Node::Unknown) return V::top();
        if (node.kind==Node::Actual) return V::exact(actual->values[node.reg]);
        if (node.kind==Node::Merge) {
            V result=V::bottom();
            for (auto i=node.input;i!=none;i=links[i].next_input) {
                if (!spend()) return V::top();
                result=result.join(values[links[i].source]);
            }
            return result;
        }
        for (auto i=node.input;i!=none;i=links[i].next_input)
            if (values[links[i].source].is_bottom()) return V::bottom();
        const auto get=[&](unsigned role) {
            for (auto i=node.input;i!=none;i=links[i].next_input)
                if (links[i].role==role) return links[i].source;
            return none;
        };
        if (node.kind==Node::Guard) {
            auto g=bounds[node.position];
            const auto &input=values[get(0)];
            if (const auto other=get(1);other!=none) {
                const auto rhs=values[other].slice(g.width,g.other_shift);
                if (!rhs.full()) return input;
                g.rhs=rhs.value;
            }
            return constrain(g,input);
        }
        return transfer(writes[node.position],[&](Reg r,unsigned *offset=nullptr) {
            const auto id=get(gpr_number(r));
            if (id==none) return V::top();
            if (offset) *offset=nodes[id].slot;
            return values[id];
        },slot);
    }

    IntegerProof solve(unsigned pos,unsigned reg,std::span<IntegerDemand> demands={},
                       std::span<IndexWindow> windows={}) {
        if (actual && demands.size()>1) equations.emplace();
        add(Node::Unknown);
        const auto root=read(pos,reg);
        for (unsigned i=0;i<demands.size();++i) {
            const auto id=read(demands[i].position,demands[i].reg);
            if (!windows.empty() && id!=i+1) return {.bounded=true};
        }
        // Keep each requested use separate. Only the subexpressions
        // share definitions, never the guards on the final edges.
        for (unsigned i=1;i<nodes.size() && !bounded;++i) if (nodes[i].kind==Node::Read) {
            window=i<=windows.size() ? &windows[i-1] : nullptr;
            expand(i);
        }
        if (bounded) return {.bounded=true};

        // Widen inductive joins to a supplied count or its last valid
        // index before falling back to Top. These are over-approximations,
        // never imposed limits: a later iteration may cross either one.
        std::vector<U64> thresholds;
        if (actual && cfg.may_repeat) {
            const auto threshold=[&](U64 value) {
                if (value) thresholds.push_back(value-1);
                thresholds.push_back(value);
            };
            for (auto known=actual->known;known;known&=known-1)
                threshold(actual->values[std::countr_zero(known)]);
            for (const auto &load:actual->loads) {
                threshold(load.value);
                if (load.value!=load.last) threshold(load.last);
            }
            // An immediate latch is another widening point. It does
            // not clamp the next update if the stride skips the bound.
            for (const auto &g:bounds) if (!g.test && !g.shift && g.width>=32 && g.rhs &&
                                          (g.cc==4 || g.cc==5)) threshold(g.rhs);
            std::ranges::sort(thresholds);
        }
        // Sparse propagation. A read is revisited only when one of its
        // inputs changes. An unfinished worklist never returns a
        // provisional constant.
        std::vector<V> values(nodes.size(),V::bottom());
        values[0]=V::top();
        std::vector<unsigned> queue;
        queue.reserve(nodes.size());
        for (unsigned i=1;i<nodes.size();++i) queue.push_back(i);
        while (!queue.empty()) {
            if (!spend()) return {.bounded=true};
            const auto id=queue.back();
            queue.pop_back();
            auto &node=nodes[id];
            node.queued=false;
            unsigned slot=0;
            auto next=evaluate(node,values,slot);
            if (bounded) return {.bounded=true};
            auto &prior=values[id];
            if (next==prior && node.slot==slot) continue;
            next=prior.join(next);
            if (next==prior && node.slot==slot) continue;
            if (++node.changes>16) {
                slot=0;
                // Widening an actual-call counter may forget its
                // magnitude, but the low bits shared by all inputs
                // still constrain the next iteration. They can only
                // disappear as more paths join.
                const auto widen=[&](U64 last=UINT64_MAX) {
                    const auto shift=actual ? next.stride_shift() : 0u;
                    const auto mask=shift ? fixed_width::low(shift) : U64{0};
                    return V(fixed_width::Facts::bits(mask,next.value).range(0,last));
                };
                if (thresholds.empty()) next=widen();
                else if (node.kind==Node::Merge && next.hi>prior.hi) {
                    const auto limit=std::ranges::lower_bound(thresholds,next.hi);
                    next=widen(limit==thresholds.end() ? UINT64_MAX : *limit);
                }
            }
            prior=std::move(next);
            node.slot=slot;
            for (auto i=node.user;i!=none;i=links[i].next_user) {
                const auto target=links[i].target;
                if (nodes[target].queued) continue;
                nodes[target].queued=true;
                queue.push_back(target);
            }
        }
        if (!windows.empty() && std::ranges::any_of(values,[](const V &v){return v.is_bottom();}))
            return {.bounded=true};
        for (auto &d:demands) d.value=values[reads.at(U64(d.position)*16+d.reg)];
        return {values[root],nodes[root].slot,unchanged_entry,false,witnesses};
    }
};
} // namespace

bool entered_registers(const Image &image,const FunctionCFG &cfg,std::span<IntegerDemand> demands,
                       const IntegerInputs &actual,unsigned &remaining,const IntegerPreservation &preserves,
                       std::span<IndexWindow> windows) {
    if (demands.empty() || !remaining || (!windows.empty() && windows.size()!=demands.size())) return false;
    std::ranges::fill(windows,IndexWindow{});
    for (const auto &d:demands)
        if (d.position>=cfg.instructions.size() || d.reg>=16 || d.reg==4) return false;
    const Program program{image,cfg,cfg.instructions.front().ip,nullptr,nullptr,&actual};
    IntegerQuery query{program,IntegerScope::Index,remaining,preserves ? &preserves : nullptr};
    return !query.solve(demands.front().position,demands.front().reg,demands,windows).bounded;
}

IntegerProof entered_register(const Image &image,const FunctionCFG &cfg,unsigned position,
                              unsigned reg,const IntegerInputs &actual,unsigned &remaining) {
    if (position>=cfg.instructions.size() || reg>=16 || reg==4 || !remaining) return {.bounded=true};
    const Program program{image,cfg,cfg.instructions.front().ip,nullptr,nullptr,&actual};
    IntegerQuery query{program,IntegerScope::Index,remaining};
    return query.solve(position,reg);
}

std::optional<std::int64_t> integer_stride(const ZydisDecodedInstruction &ins,const ZydisDecodedOperand *ops) {
    if (!ins.operand_count_visible) return {};
    const auto &dst=ops[0];
    if (dst.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(dst.reg.value)<0 ||
        (dst.size!=32 && dst.size!=64) || !(dst.actions&ZYDIS_OPERAND_ACTION_WRITE) ||
        (dst.actions&ZYDIS_OPERAND_ACTION_CONDWRITE)) return {};
    const auto m=ins.mnemonic;
    if (m==ZYDIS_MNEMONIC_INC) return 1;
    if (m==ZYDIS_MNEMONIC_DEC) return -1;
    if (ins.operand_count_visible!=2) return {};
    const auto &src=ops[1];
    if (m==ZYDIS_MNEMONIC_LEA && ins.address_width>=dst.size && src.type==ZYDIS_OPERAND_TYPE_MEMORY &&
        enclosing64(src.mem.base)==enclosing64(dst.reg.value) &&
        src.mem.index==ZYDIS_REGISTER_NONE) return src.mem.disp.value;
    if (src.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
    const auto delta=std::int64_t(std::int32_t(src.imm.value.u));
    if (m==ZYDIS_MNEMONIC_ADD) return delta;
    if (m==ZYDIS_MNEMONIC_SUB) return -delta;
    return {};
}

std::optional<WalkExtent> entered_walk(const Image &image,const FunctionCFG &cfg,
    unsigned position,unsigned reg,unsigned base,const IntegerInputs &actual,unsigned &remaining) {
    if (!remaining || !cfg.may_repeat || position>=cfg.instructions.size() || reg>=16 ||
        reg==4 || reg==base || (base!=none && base>=16)) return {};
    const Program program{image,cfg,cfg.instructions.front().ip,nullptr,nullptr,&actual};
    const auto read=[&](unsigned i) {
        if (!remaining) return MicroOp{};
        --remaining;
        return program.decode(i);
    };
    const auto body=cfg.owner[position];
    const auto &b=cfg.blocks[body];
    const BraunSSA sources(cfg,program.entry,position,remaining,[&](unsigned i) {
        const auto op=program.decode(i);
        if (!op || cfg.instructions[i].flow==Flow::Call || micro::opaque(*op.ins)) return Step::Barrier;
        return op.gpr(reg).written ? Step::Write : Step::Pass;
    });
    const auto defs=sources.sources();
    if (defs.unresolved || defs.from_entry || defs.writers.size()!=2) return {};
    auto init=defs.writers[0],step=defs.writers[1];
    if (cfg.owner[init]==body) std::swap(init,step);
    if (cfg.owner[init]==body || cfg.owner[step]!=body || step<=position) return {};
    const auto seed=read(init),advance=read(step);
    if (!seed || !advance || seed.gpr(reg).replaced!=UINT64_MAX ||
        advance.gpr(reg).replaced!=UINT64_MAX || !advance.ins->operand_count_visible ||
        advance.operands[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
        gpr_number(advance.operands[0].reg.value)!=int(reg)) return {};
    const auto width=advance.operands[0].size;
    if (base==none) {
        if (direct_gpr_literal(*seed.ins,seed.operands.data())!=0) return {};
    } else if (width!=64 || seed.ins->mnemonic!=ZYDIS_MNEMONIC_MOV ||
               seed.ins->operand_count_visible!=2 || seed.operands[0].size!=64 ||
               seed.operands[1].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
               gpr_number(seed.operands[1].reg.value)!=int(base)) return {};
    const auto stride=U64(integer_stride(*advance.ins,advance.operands.data()).value_or(0));
    if (!std::has_single_bit(stride) || stride>INT32_MAX) return {};

    // Every re-entry after the update must take the continuing arm.
    // For a pre-test this also holds for the first access. For a
    // post-test the first access is checked separately below.
    auto guard=body;
    auto test=b.last>b.first ? read(b.last-1) : MicroOp{};
    if (!b.split() || !test || test.ins->mnemonic!=ZYDIS_MNEMONIC_CMP) {
        const auto preds=cfg.predecessors(body);
        if (preds.size()!=1 || preds[0]==body) return {};
        guard=preds.front();
        const auto &g=cfg.blocks[guard];
        if (!g.split() || g.last==g.first) return {};
        test=read(g.last-1);
    }
    const auto &g=cfg.blocks[guard];
    const auto jump=read(g.last);
    if (!jump || !test || !g.split() || g.taken==g.fall ||
        test.ins->mnemonic!=ZYDIS_MNEMONIC_CMP || test.ins->operand_count_visible!=2 ||
        (guard==body && step>=g.last-1)) return {};
    const auto &first=test.operands[0],&second=test.operands[1];
    const bool swapped=first.type!=ZYDIS_OPERAND_TYPE_REGISTER || gpr_number(first.reg.value)!=int(reg);
    const auto &arg=swapped ? second : first,&limit=swapped ? first : second;
    if (arg.type!=ZYDIS_OPERAND_TYPE_REGISTER || arg.size!=width ||
        gpr_number(arg.reg.value)!=int(reg)) return {};
    const auto m=jump.ins->mnemonic;
    const bool neq=m==ZYDIS_MNEMONIC_JZ || m==ZYDIS_MNEMONIC_JNZ;
    if (!neq && (swapped ? m!=ZYDIS_MNEMONIC_JNBE : m!=ZYDIS_MNEMONIC_JB)) return {};
    const auto next=m==ZYDIS_MNEMONIC_JZ ? g.fall : g.taken;
    const bool varying=limit.type==ZYDIS_OPERAND_TYPE_REGISTER;
    if ((varying || guard!=body) && next!=body) return {};
    bool valid=true;
    if (!sources.project(1,remaining,[&](unsigned pred,unsigned to,unsigned states) {
            if (pred==guard) return (states&4u) | (to==next ? 2u : 4u);
            if (varying && !(pred==body && to==guard)) return states|4u;
            return states;
        },[&](const auto &writer,unsigned states) {
            if (writer.position==step && states!=2) valid=false;
        }) || !valid) return {};
    const auto right=varying ? unsigned(gpr_number(limit.reg.value)) : none;
    if (varying && (right>=16 || right==4 || right==reg || right==base)) return {};
    const auto stable=[&](const auto &block) {
        for (auto i=block.first;i<block.last;++i) if (i!=step) {
            const auto op=read(i);
            if (!op || micro::opaque(*op.ins) || cfg.instructions[i].flow==Flow::Call ||
                op.gpr(reg).written || (varying && op.gpr(right).written)) return false;
        }
        return true;
    };
    if (!stable(b) || (guard!=body && !stable(g))) return {};

    V bound;
    if (!varying) {
        if (base!=none || limit.type!=ZYDIS_OPERAND_TYPE_IMMEDIATE) return {};
        bound=V::exact(limit.imm.value.u&fixed_width::low(width));
    } else if (base==none) {
        const auto v=entered_register(image,cfg,g.last-1,right,actual,remaining);
        if (v.bounded) return {};
        bound=v.value.slice(width);
    } else {
        const BraunSSA end(cfg,program.entry,g.last-1,remaining,image,
                           {SSARegister::Bank::Gpr,right,UINT64_MAX});
        if (end.bounded() || !end.size() || end[end.root()].kind!=BraunSSA::Kind::Write) return {};
        const auto pos=end[end.root()].position;
        const auto address=read(pos);
        if (!address || address.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || address.ins->address_width!=64 ||
            address.ins->operand_count_visible!=2 || address.operands[0].size!=64 ||
            address.operands[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
        const auto &mem=address.operands[1].mem;
        if (gpr_number(mem.base)!=int(base) || !mem.scale || mem.disp.value) return {};
        const auto idx=entered_register(image,cfg,pos,gpr_number(mem.index),actual,remaining);
        if (idx.bounded || idx.value.is_bottom() || idx.value.hi>UINT32_MAX) return {};
        bound=V::arithmetic(ZYDIS_MNEMONIC_IMUL,64,idx.value,V::exact(mem.scale));
    }
    if (bound.is_bottom() || !bound.hi || bound.hi>UINT32_MAX-stride) return {};
    if (neq && ((guard==body && !bound.lo) || ((~bound.known|bound.value)&(stride-1)))) return {};
    return WalkExtent{unsigned((bound.hi-1)&~(stride-1)),step};
}

std::optional<GuardedAddress> entered_address(const Image &image,const FunctionCFG &cfg,
    unsigned position,unsigned reg,const IntegerInputs &actual,unsigned &remaining) {
    if (!remaining || position>=cfg.instructions.size() || reg>=16 || reg==4) return {};
    const Program program{image,cfg,cfg.instructions.front().ip,nullptr,nullptr,&actual};
    const auto definition=[&](unsigned before,unsigned id,unsigned stop=none) {
        const BraunSSA ssa(cfg,program.entry,before,remaining,[&](unsigned i) {
            if (i==stop) return Step::Write;
            const auto op=program.decode(i);
            if (!op || cfg.instructions[i].flow==Flow::Call || micro::opaque(*op.ins)) return Step::Barrier;
            return op.gpr(id).written ? Step::Write : Step::Pass;
        });
        if (ssa.bounded() || !ssa.size()) return none;
        const auto &root=ssa[ssa.root()];
        return root.kind==BraunSSA::Kind::Write ? root.position : none;
    };
    const auto at=definition(position,reg);
    if (at==none || cfg.owner[at]==cfg.owner[position] || !remaining) return {};
    --remaining;
    const auto lea=program.decode(at);
    if (!lea || lea.ins->mnemonic!=ZYDIS_MNEMONIC_LEA || lea.ins->address_width!=64 ||
        lea.ins->operand_count_visible!=2 || lea.operands[0].size!=64 ||
        lea.operands[1].type!=ZYDIS_OPERAND_TYPE_MEMORY) return {};
    const auto &mem=lea.operands[1].mem;
    const auto base=unsigned(gpr_number(mem.base)),index=unsigned(gpr_number(mem.index));
    if (base>=16 || base==reg || index>=16 || index==4 || !mem.scale ||
        definition(position,base,at)!=at) return {};

    // The block entry observes the guard before updates to the loop
    // counter in the block itself. Follow a materialized sign/zero
    // extension only if its source survives from the copy to that edge.
    const auto edge=cfg.blocks[cfg.owner[position]].first;
    auto source=index;
    unsigned width=64;
    bool sign=false;
    if (reg==index || definition(edge,index,at)!=at) {
        const auto from=definition(at,index);
        if (from==none || !remaining) return {};
        --remaining;
        const auto copy=program.decode(from);
        if (!copy || copy.ins->operand_count_visible!=2 || copy.operands[0].size<32 ||
            copy.operands[1].type!=ZYDIS_OPERAND_TYPE_REGISTER) return {};
        const auto m=copy.ins->mnemonic;
        sign=m==ZYDIS_MNEMONIC_MOVSXD;
        if (!sign && m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_MOVZX) return {};
        const auto &src=copy.operands[1];
        width=src.size;
        source=unsigned(gpr_number(src.reg.value));
        if (source>=16 || source==4 || source==index || source==reg || byte_shift(src.reg.value) ||
            (sign && (width!=32 || copy.operands[0].size!=64)) ||
            definition(at,source,from)!=from || definition(edge,source,at)!=at) return {};
    }
    const auto proof=entered_register(image,cfg,edge,source,actual,remaining);
    const auto v=proof.value.extend(width,sign);
    if (proof.bounded || v.empty() || v.hi>UINT32_MAX) return {};
    return GuardedAddress{base,mem.disp.value+std::int64_t(v.lo)*mem.scale,
        mem.disp.value+std::int64_t(v.hi)*mem.scale,v.stride_shift()+std::countr_zero(unsigned(mem.scale))};
}

static IntegerProof evaluate_register(Program program,U32 ip,Reg reg,IntegerScope scope,unsigned &remaining) {
    const auto id=gpr_number(reg);
    if (id<0 || id==4) return {};
    const auto &cfg=program.cfg;
    const auto pos=cfg.index_at(ip);
    if (pos==none) return {};
    auto run=[&]() {
        IntegerQuery query{program,scope,remaining};
        return query.solve(pos,id);
    };
    if (pos>=1u<<24) return run();
    const auto key=(U64(program.entry)<<32)|(U64(pos)<<8)|(program.listing ? 128u : 0u)|(unsigned(scope)<<4)|id;
    auto &cache=cfg.known_cache();
    if (const auto old=cache.lookup(key,remaining)) return *old;
    const auto before=remaining;
    const auto result=run();
    cache.remember(key,before-remaining,result);
    return result;
}

IntegerProof known_register(const Image &image,const FunctionCode &code,U32 ip,
                            Reg reg,IntegerScope scope,unsigned &remaining) {
    if (code.ops.empty()) return {};
    return evaluate_register({image,function_cfg(image,code),code.ops.begin()->first,&code},
                             ip,reg,scope,remaining);
}

IntegerProof known_register(const Image &image,const FlowListing &code,const FunctionCFG &cfg,
                            U32 entry,U32 ip,Reg reg,unsigned &remaining) {
    return evaluate_register({image,cfg,entry,nullptr,&code},ip,reg,IntegerScope::Index,remaining);
}

std::optional<bool> known_prefix(const Image &image,const FunctionCode &code,U32 ip) {
    if (code.fragment || code.windowed || code.overlap || code.resume_rva || !code.partial.empty() ||
        code.apx || !code.switches.empty() || !code.jumps.empty() || code.ops.empty()) return {};
    const auto &cfg=function_cfg(image,code);
    const auto branch=cfg.index_at(ip);
    if (branch==none) return {};
    unsigned work=branch,guards=branch;
    return Program{image,cfg,code.ops.begin()->first,&code}.path(branch,work,guards,true).direction;
}

PathDecision known_path(const Image &image,const FlowListing &code,const FunctionCFG &cfg,
                        U32 entry,unsigned branch,unsigned &remaining) {
    unsigned guards=2048;
    return Program{image,cfg,entry,nullptr,&code}.path(branch,remaining,guards);
}
} // namespace dfa::native
