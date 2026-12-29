#include "native_register_ssa.hpp"
#include "native_components.hpp"
#include "native_function.hpp"
#include <unordered_map>

namespace dfa::native {

MicroAccess SSARegister::access(const MicroOp &op) const {
    MicroAccess a;
    switch (bank) {
    case Bank::Gpr: a=op.gpr(id); break;
    case Bank::LowVector: a=op.low_vector(id); break;
    case Bank::Flag: {
        const auto f=op.flags();
        a={f.read,f.written,f.replaced,f.zero,UINT32_MAX,true};
        break;
    }
    }
    a.read&=bits;
    a.written&=bits;
    a.replaced&=bits;
    a.zero&=bits;
    return a;
}

BraunSSA::BraunSSA(const FunctionCFG &cfg,std::uint32_t start,unsigned before,unsigned &work,
                   const Image &image,SSARegister reg,const Special &special,const FunctionCode *code)
    : BraunSSA(cfg,start,before,work,[&](unsigned i) {
        const auto &item=cfg.instructions[i];
        MicroOp op;
        if (code) {
            const auto it=code->ops.find(item.ip);
            if (it==code->ops.end()) return Step::Barrier;
            op=micro_op(image,*code,item.ip,it->second);
        } else op=cfg.micro_ir().read(image,item.ip,item.length);
        if (!op || item.flow==Flow::Call || (reg.bank==SSARegister::Bank::Gpr && reg.id>=16))
            return special ? special(i,op) : Step::Barrier;
        if (micro::opaque(*op.ins)) return Step::Barrier;
        return reg.access(op).written ? Step::Write : Step::Pass;
    }) {}

static unsigned input_block(const FunctionCFG &cfg,unsigned before,BraunSSA::Point point) {
    if (before>=cfg.owner.size()) return FunctionCFG::absent;
    if (point==BraunSSA::Point::Before) return cfg.owner[before];
    if (!before) return FunctionCFG::absent;
    const auto &prev=cfg.instructions[before-1];
    if (prev.stops() || std::uint64_t(prev.ip)+prev.length!=cfg.instructions[before].ip)
        return FunctionCFG::absent;
    return cfg.owner[before-1];
}

BraunSSA::BraunSSA(const FunctionCFG &cfg,std::uint32_t start,unsigned before,unsigned &work,
                   const Transfer &transfer,Point point)
    : BraunSSA(View{
        input_block(cfg,before,point),before,cfg.block_at(start),
        [&](unsigned block){ const auto &b=cfg.blocks[block]; return std::pair{b.first,b.last+1}; },
        [&](unsigned block){ return cfg.predecessors(block); },
        [&](unsigned block){ return cfg.external(block) || cfg.call_entry(block,start); }
    },work,transfer) {}

BraunSSA::BraunSSA(const View &view,unsigned &work,const Transfer &transfer) {
    if (view.block==FunctionCFG::absent) return;
    const auto initial=view.initial;
    values.push_back({});
    values.push_back({Kind::Entry,initial,FunctionCFG::absent,0,0,entry});
    // The use sees only its own prefix. A back edge may separately
    // request the full exit of the same block, including later writes.
    values.push_back({Kind::Phi,view.block,view.before});
    std::unordered_map<unsigned,Id> exits;
    auto read_exit=[&](unsigned block) {
        const auto [it,fresh]=exits.try_emplace(block,static_cast<Id>(values.size()));
        if (fresh) values.push_back({Kind::Phi,block,view.bounds(block).second});
        return it->second;
    };
    // Register the incomplete phi before reading any operand. The
    // vector is also the work queue, so recursion depth is independent
    // of the number of blocks and the number of back edges.
    for (Id id=2;id<values.size();++id) {
        const auto block=values[id].block;
        const auto first=view.bounds(block).first;
        auto pos=values[id].position;
        Step step=Step::Pass;
        while (pos>first) {
            if (!work) { exhausted=true; step=Step::Barrier; break; }
            --work;
            step=transfer(--pos);
            if (step!=Step::Pass) break;
        }
        if (step==Step::Write) {
            values[id]={Kind::Write,block,pos,0,0,id};
            continue;
        }
        if (step==Step::Barrier) {
            values[id].kind=Kind::Unknown;
            continue;
        }
        const auto preds=view.predecessors(block);
        const auto begin=static_cast<unsigned>(args.size());
        if (block==initial) args.push_back({FunctionCFG::absent,entry});
        if ((preds.empty() && block!=initial) || (view.external && view.external(block)))
            args.push_back({FunctionCFG::absent,unknown});
        for (auto pred:preds) {
            if (!work) {
                exhausted=true;
                args.push_back({pred,unknown});
                break;
            }
            --work;
            args.push_back({pred,read_exit(pred)});
        }
        values[id]={Kind::Phi,block,first,begin,static_cast<unsigned>(args.size())-begin,id};
    }
    seal();
}

void BraunSSA::seal() {
    // A component with one external value is a trivial phi, even on
    // irreducible back edges. A pure cycle has no independent source.
    if (values[2].kind!=Kind::Phi) return;
    std::vector<ComponentMark> marks(values.size());
    const auto edge=[&](Id id,std::size_t &i,Id &child) {
        const auto in=inputs(id);
        while (i<in.size()) {
            child=in[i++].value;
            if (values[child].kind==Kind::Phi) return NextEdge::Visit;
        }
        return NextEdge::Done;
    };
    const auto fold=[&](std::span<const Id> members,unsigned component) {
        auto same=FunctionCFG::absent;
        for (auto phi:members) for (auto arg:inputs(phi)) {
            if (marks[arg.value].low==component) continue;
            const auto value=canonical(arg.value);
            if (same==FunctionCFG::absent) same=value;
            else if (same!=value) return true;
        }
        if (same==FunctionCFG::absent) same=unknown;
        for (auto id:members) values[id].representative=same;
        return true;
    };
    visit_components(Id{2},[&](Id id)->ComponentMark & {return marks[id];},edge,fold);
}

// Project the possible alternatives at the use onto the defining
// instructions. Keep raw phi arcs here: two inputs with the same value
// can have different edge predicates. The extra bit represents a visit
// with no possible assignment, so evidence remains available on a
// contradicted arm without contributing to the proof.
bool BraunSSA::project(std::uint32_t states,unsigned &work,const Filter &edge,const Reach &emit) const {
    if (values.empty()) return false;
    if (values[requested()].kind!=Kind::Phi) {
        emit(values[requested()],states);
        return !bounded();
    }
    constexpr auto seen=UINT64_C(1)<<32;
    std::vector<std::uint64_t> incoming(size());
    std::vector<Id> queue{requested()};
    incoming[requested()]=seen|states;
    bool complete=!bounded();
    for (std::size_t k=0;k<queue.size();++k) {
        const auto id=queue[k];
        const auto &value=values[id];
        if (value.kind!=Kind::Phi) continue;
        for (const auto &input:inputs(id)) {
            if (!work) {complete=false;break;}
            --work;
            auto possible=static_cast<std::uint32_t>(incoming[id]);
            if (input.predecessor!=FunctionCFG::absent)
                possible=edge(input.predecessor,value.block,possible);
            auto &current=incoming[input.value];
            const auto extra=(seen|possible)&~current;
            if (!extra) continue;
            current|=extra;
            if (values[input.value].kind==Kind::Phi) queue.push_back(input.value);
        }
        if (!work && !complete) break;
    }
    bool source=false;
    for (Id id=0;id<size();++id) {
        const auto &node=values[id];
        if (node.kind==Kind::Phi || (!incoming[id] && (complete || node.kind!=Kind::Write))) continue;
        emit(node,static_cast<std::uint32_t>(incoming[id]));
        source=true;
    }
    if (!source) emit(values[unknown],states);
    return complete;
}

BraunSSA::Sources BraunSSA::sources() const {
    Sources result;
    if (values.empty()) { result.unresolved=true; return result; }
    std::vector<bool> seen(values.size());
    std::vector<Id> pending{root()};
    while (!pending.empty()) {
        const auto id=pending.back();
        pending.pop_back();
        if (seen[id]) continue;
        seen[id]=true;
        const auto &v=values[id];
        switch (v.kind) {
        case Kind::Unknown: result.unresolved=true; break;
        case Kind::Entry: result.from_entry=true; break;
        case Kind::Write: result.writers.push_back(v.position); break;
        case Kind::Phi:
            for (auto [block,value]:inputs(id)) pending.push_back(canonical(value));
            break;
        }
    }
    std::ranges::sort(result.writers);
    return result;
}
} // namespace dfa::native
