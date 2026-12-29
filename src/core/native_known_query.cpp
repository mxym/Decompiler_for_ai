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
struct IntegerQuery {
    const Image &image;
    const FunctionCode &code;
    const FunctionCFG &cfg;
    IntegerScope scope;
    unsigned &work;
    unsigned guards=2048;
    bool bounded=false,unchanged_entry=false;
    struct Node {
        enum Kind { Read,Unknown,Merge,Write,Guard } kind;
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
    };
    std::vector<Node> nodes;
    std::vector<Link> links;
    std::vector<Write> writes;
    std::vector<Guard> bounds;
    std::unordered_map<U64,unsigned> reads;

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
    const FunctionOp &at(unsigned pos) const {
        return code.ops.find(cfg.instructions[pos].ip)->second;
    }
    bool alternate(unsigned pos) const {
        const auto &op=at(pos);
        return op.non_branch_entry || op.remote_label || op.indirect_entry ||
            (cfg.blocks[cfg.owner[pos]].first==pos && cfg.external(cfg.owner[pos]));
    }
    // Replay a single verified contiguous prefix to exclude an infeasible
    // arm even when the operand tested there is dead by the time of use.
    std::optional<bool> forced(unsigned branch) {
        if (scope!=IntegerScope::Index || !guards || at(branch).names) return {};
        auto first=branch;
        while (first && !at(first).incoming && !alternate(first)) {
            if (!probe()) return {};
            const auto &ins=cfg.instructions[first-1];
            const auto &op=at(first-1);
            if (ins.ip+ins.length!=cfg.instructions[first].ip || op.names || op.no_return) break;
            if (ins.flow==Flow::Conditional) {
                if (!op.direct || *op.direct==ins.ip+ins.length || !op.destination) break;
            } else if (fixed_width::literal_barrier(op.ins,image.pe.subsystem)) break;
            --first;
        }
        fixed_width::EdgeConstraints path;
        for (;first<branch;++first) {
            if (!probe()) return {};
            const auto &op=at(first);
            if (!path.step(op.ins,op.ops)) return {};
        }
        return path.forced(at(branch).ins);
    }
    bool dead_fall(unsigned parent) {
        if (scope!=IntegerScope::Index || !guards) return false;
        const auto &block=cfg.blocks[parent];
        if (at(block.first).incoming || alternate(block.first)) return false;
        const auto preds=cfg.predecessors(parent);
        if (preds.size()!=1) return false;
        const auto &from=cfg.blocks[preds.front()];
        return from.fall==parent && from.taken!=parent && cfg.instructions[from.last].flow==Flow::Conditional &&
               forced(from.last)==true;
    }
    unsigned comparison(unsigned branch,unsigned reg) {
        const auto &jump=at(branch).ins;
        if (!jump.cpu_flags || !jump.cpu_flags->tested) return none;
        const auto first=cfg.blocks[cfg.owner[branch]].first;
        for (auto pos=branch;pos>first;) {
            if (!probe()) return none;
            --pos;
            const auto &op=at(pos);
            const auto &ins=op.ins;
            if (ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY || (ins.attributes&ZYDIS_ATTRIB_HAS_LOCK) ||
                fixed_width::literal_barrier(ins,image.pe.subsystem)) return none;
            if (ins.operand_count_visible==2 &&
                (ins.mnemonic==ZYDIS_MNEMONIC_CMP || ins.mnemonic==ZYDIS_MNEMONIC_TEST)) return pos;
            const auto item=micro_op(image,code,cfg.instructions[pos].ip,op);
            if (!item || (item.flags().written&jump.cpu_flags->tested) || item.gpr(reg).written) return none;
        }
        return none;
    }

    // The control-flow CSR deduplicates parallel endpoints. If a Jcc has
    // the same destination on both arms, neither guard holds there.
    unsigned guarded(unsigned parent,unsigned dest,unsigned reg,unsigned input) {
        const auto &edge=cfg.blocks[parent];
        const auto pos=edge.last;
        if (edge.taken==edge.fall) return input;
        if (cfg.instructions[pos].flow!=Flow::Conditional)
            return edge.fall==dest && dead_fall(parent) ? none : input;
        const auto &op=at(pos);
        const auto &ins=op.ins;
        if (!op.direct || ins.encoding!=ZYDIS_INSTRUCTION_ENCODING_LEGACY ||
            !((ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (ins.opcode&0xf0)==0x70) ||
              (ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (ins.opcode&0xf0)==0x80))) return 0;
        const bool taken=edge.taken==dest;
        if (const auto fixed=forced(pos);fixed && *fixed!=taken) return none;
        unsigned cc=(ins.opcode&15)^!taken;
        if (cc<2 || cc==10 || cc==11) return input;
        const auto at_cmp=comparison(pos,reg);
        if (at_cmp==none) return input;
        const auto &cmp=at(at_cmp);
        const bool test=cmp.ins.mnemonic==ZYDIS_MNEMONIC_TEST;
        if (test) {
            if (cc==2) return none;
            if (cc==3) return input;
            if (cc==6 || cc==7) cc-=2;
            if (cc==12 || cc==13) cc-=4;
        } else if (cc==8 || cc==9) return input;
        const auto matches=[&](const auto &arg) {
            return arg.type==ZYDIS_OPERAND_TYPE_REGISTER && gpr_number(arg.reg.value)==int(reg);
        };
        const bool reversed=!matches(cmp.ops[0]);
        if (reversed && !matches(cmp.ops[1])) return input;
        if (reversed && !test) {
            if (cc>=12) cc^=3;
            else if (cc!=4 && cc!=5) cc^=5;
        }
        const auto &arg=cmp.ops[reversed],&other=cmp.ops[!reversed];
        const unsigned width=arg.size;
        if (width!=8 && width!=16 && width!=32 && width!=64) return input;
        const auto mask=fixed_width::low(width);
        Guard guard{cc,width,byte_shift(arg.reg.value)};
        guard.test=test;
        auto right=none;
        if (other.type==ZYDIS_OPERAND_TYPE_IMMEDIATE) guard.rhs=other.imm.value.u&mask;
        else if (other.type==ZYDIS_OPERAND_TYPE_REGISTER) {
            if (other.reg.value==arg.reg.value) {
                if (!test) return Bound(cc,width,0,0,nullptr).apply(V::exact(0)).is_bottom() ? none : input;
                guard.rhs=mask;
            } else {
                guard.other_shift=byte_shift(other.reg.value);
                right=read(at_cmp,gpr_number(other.reg.value));
            }
        } else return input;
        const auto id=add(Node::Guard,static_cast<unsigned>(bounds.size()));
        bounds.push_back(guard);
        link(id,input);
        if (right!=none) link(id,right,1);
        return id;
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
        return v.refine(Bound(g.cc,g.width,g.shift,g.rhs,nullptr,g.test));
    }
    // A call target, an exceptional entry or an unverified indirect
    // predecessor cannot inherit an ordinary register value. A direct
    // predecessor must also have been linked to this exact instruction.
    bool complete(unsigned block) const {
        const auto first=cfg.blocks[block].first;
        if (scope==IntegerScope::Local || alternate(first)) return false;
        const auto &start=at(first);
        auto incoming=start.incoming;
        for (const auto pred:cfg.predecessors(block)) {
            const auto &b=cfg.blocks[pred];
            if (b.taken==block) {
                if (!incoming || at(b.last).destination!=&start) return false;
                --incoming;
            } else if (b.fall!=block) return false;
        }
        return !incoming;
    }

    V transfer(const Write &def,const auto &source,unsigned &slot) const {
        const auto memory=[](const auto &,unsigned) -> std::optional<U64> { return {}; };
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
            const auto &op=at(pos);
            if (item.flow==Flow::Jump || item.flow==Flow::Conditional) {
                if (!op.direct || op.ins.meta.branch_type==ZYDIS_BRANCH_TYPE_FAR) return Step::Barrier;
                if (item.flow==Flow::Conditional &&
                    !((op.ins.opcode_map==ZYDIS_OPCODE_MAP_DEFAULT && (op.ins.opcode&0xf0)==0x70) ||
                      (op.ins.opcode_map==ZYDIS_OPCODE_MAP_0F && (op.ins.opcode&0xf0)==0x80))) return Step::Barrier;
                return Step::Pass;
            }
            if (fixed_width::literal_barrier(op.ins,image.pe.subsystem)) return Step::Barrier;
            auto instruction=micro_op(image,code,item.ip,op);
            if (!instruction) return Step::Barrier;
            const auto access=instruction.gpr(reg);
            if (address && (op.names || !visible_data(op.ins) || (instruction.gprs().written&(1u<<4))))
                address=false;
            if (!access.written) return Step::Pass;
            writes.push_back({std::move(instruction),access,pos,address});
            return Step::Write;
        };
        const BraunSSA ssa(cfg,cfg.instructions.front().ip,use,work,inspect);
        if (ssa.bounded()) { bounded=true; return; }
        const auto first=ssa.requested();
        if (id==1 && ssa.root()==BraunSSA::entry && cfg.blocks[block].first==0 &&
            !at(0).incoming && !alternate(0)) unchanged_entry=true;
        // Keep the raw operands of each phi. Even if all refer to the
        // same register definition their individual bounds can differ.
        const auto base=static_cast<unsigned>(nodes.size());
        const auto mapped=[&](unsigned arg) {
            return arg<first ? 0u : arg==first ? id : base+(arg-first-1);
        };
        for (auto i=first+1;i<ssa.size();++i) add(Node::Unknown);
        for (auto i=first;i<ssa.size();++i) {
            const auto n=mapped(i);
            const auto &node=ssa[i];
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

    IntegerProof solve(unsigned pos,unsigned reg) {
        add(Node::Unknown);
        const auto root=read(pos,reg);
        for (unsigned i=1;i<nodes.size() && !bounded;++i)
            if (nodes[i].kind==Node::Read) expand(i);
        if (bounded) return {.bounded=true};

        // Sparse propagation. A read is revisited only when one of its
        // inputs changes. A growing loop widens to Top. An unfinished
        // worklist never returns a provisional constant.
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
            if (++node.changes>16) { next=V::top(); slot=0; }
            prior=std::move(next);
            node.slot=slot;
            for (auto i=node.user;i!=none;i=links[i].next_user) {
                const auto target=links[i].target;
                if (nodes[target].queued) continue;
                nodes[target].queued=true;
                queue.push_back(target);
            }
        }
        return {values[root],nodes[root].slot,unchanged_entry};
    }
};
} // namespace

IntegerProof known_register(const Image &image,const FunctionCode &code,U32 ip,
                            Reg reg,IntegerScope scope,unsigned &remaining) {
    const auto id=gpr_number(reg);
    if (id<0 || id==4) return {};
    const auto &cfg=function_cfg(image,code);
    const auto pos=cfg.index_at(ip);
    if (pos==none) return {};
    const auto key=(U64(pos)<<8)|(unsigned(scope)<<4)|id;
    auto &cache=cfg.known_cache();
    if (const auto old=cache.lookup(key,remaining)) return *old;
    const auto before=remaining;
    IntegerQuery query{image,code,cfg,scope,remaining};
    const auto result=query.solve(pos,id);
    cache.remember(key,before-remaining,result);
    return result;
}
} // namespace dfa::native
