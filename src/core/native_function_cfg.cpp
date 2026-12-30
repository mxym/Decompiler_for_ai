#include "native_function_cfg.hpp"
#include "native_function.hpp"
#include "native_micro_ir.hpp"
#include <type_traits>

namespace dfa::native {
using U32=std::uint32_t;

namespace {
// Each count is stored at its destination, followed by a zero sentinel.
// Fill in reverse transfer order. End cursors become the start offsets,
// without a cursor copy or any change in the original predecessor order.
auto predecessor_slots(std::vector<unsigned> &counts,std::vector<unsigned> &parents) {
    for (std::size_t i=1;i<counts.size();++i) counts[i]+=counts[i-1];
    parents.resize(counts.back());
    return [&](unsigned from,unsigned to){parents[--counts[to]]=from;};
}

// Instruction windows need physical incoming counts. The block graph
// also distinguishes proven selections from possible indirect edges.
template<class Source,class Transfer,class Close>
void cfg_dispatches(const CFGIncoming::Tables &tables,const CFGIncoming::Targets &jumps,
                    bool include_tables,bool aliases,Source source,Transfer transfer,Close close) {
    for (const auto &[ip,targets]:jumps) {
        const auto from=source(ip);
        if (from) for (auto dest:targets) transfer(*from,dest,1u,false);
    }
    if (!include_tables) return;
    for (const auto &[ip,table]:tables) {
        const auto from=source(ip);
        if (!from) continue;
        const auto proven=!table.possible() && !table.roots_only;
        bool complete=table.closed_cases();
        std::size_t slots=0;
        table.each_transfer([&](auto dest,unsigned count) {
            if (!transfer(*from,dest,count,proven) || !count) complete=false;
            slots+=count;
        });
        if (aliases) for (auto dest:table.other_local) transfer(*from,dest,0u,false);
        if (complete && (!table.case_order || slots==table.targets.size())) close(*from);
    }
}

template<class Call,class Branch>
void cfg_direct(std::span<const FlowInstruction> ops,Call call,Branch branch) {
    for (const auto &op:ops) {
        if (op.target==UINT32_MAX) continue;
        if (op.flow==Flow::Call) call(op);
        else if (op.flow==Flow::Jump || op.flow==Flow::Conditional) branch(op);
    }
}
}

void CFGIncoming::collect(const Tables &tables,const Targets &jumps,bool include_tables) {
    cfg_dispatches(tables,jumps,include_tables,false,[](U32 ip){return std::optional{ip};},
        [&](U32 from,U32 to,U32 n,bool){edges.push_back({to,from,n});return true;},[](U32){});
    std::ranges::sort(edges,{},[](const auto &e){return std::pair{e.to,e.from};});
    std::size_t n=0;
    for (const auto &edge:edges) {
        if (n && edges[n-1].to==edge.to && edges[n-1].from==edge.from)
            edges[n-1].count+=edge.count;
        else edges[n++]=edge;
    }
    edges.resize(n);
}

void CFGIncoming::build(const FunctionCode &code) {
    edges.clear();
    entries.clear();
    for (const auto &[ip,op]:code.ops) {
        if (!op.destination || !op.direct) continue;
        const auto kind=op.ins.meta.category;
        if (kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR)
            edges.push_back({*op.direct,ip,1});
    }
    collect(code.switches,code.jumps,code.switch_edges_closed);
}

void CFGIncoming::build(U32 entry,std::span<const FlowInstruction> ops,const Tables &tables,
                        const Targets &jumps,std::span<const U32> indirect) {
    entries.assign(1,entry);
    edges.clear();
    cfg_direct(ops,[&](const auto &op){entries.push_back(op.target);},
                   [&](const auto &op){edges.push_back({op.target,op.ip,1});});
    add_roots(indirect);
    collect(tables,jumps,true);
}

void CFGIncoming::add_roots(std::span<const U32> more) {
    entries.insert(entries.end(),more.begin(),more.end());
    std::ranges::sort(entries);
    entries.erase(std::unique(entries.begin(),entries.end()),entries.end());
}

unsigned CFGCursor::previous(U32 ip) {
    if (pos && ops[pos-1].ip==ip) --pos;
    else if (pos==ops.size() || ops[pos].ip!=ip)
        pos=static_cast<std::size_t>(std::ranges::lower_bound(ops,ip,{},&FlowInstruction::ip)-ops.begin());
    if (!pos) return 0;
    const auto &prev=ops[pos-1];
    return !prev.stops() && ip-prev.ip==prev.length ? prev.length : 0;
}

std::span<const CFGIncoming::Edge> CFGCursor::into(U32 ip) {
    if (!edge_known || ip!=edge_ip) {
        edge_known=true;
        edge_ip=ip;
        sources=index.into(ip);
    }
    return sources;
}

bool CFGCursor::root(U32 ip,const Image &image) {
    if (!root_known || root_ip!=ip) {
        root_known=true;
        root_ip=ip;
        is_root=index.root(ip) || ip==image.pe.entry_rva || image.runtime_start(ip,interior);
    }
    return is_root;
}

FunctionCFG::FunctionCFG(const FlowListing &code,std::shared_ptr<const CFGExceptionEdges> eh,
                         std::optional<FlowRange> range,std::span<const U32> secondary,CFGPartition partition)
    : instructions(code.ops),entries(secondary.begin(),secondary.end()),call_roots(code.call_entries),
      exceptions(std::move(eh)) {
    build(code,range,{},partition);
    outside_call_root=std::ranges::any_of(code.call_entries,[&](auto ip) {
        return (!range || ip!=range->start) && block_at(ip)==absent;
    });
}

FunctionCFG::FunctionCFG(const FunctionCode &code,std::uint16_t subsystem,std::span<const U32> contracted_falls,
                         CFGPartition partition)
    : exceptions(code.cfg_eh) {
    owned.reserve(code.ops.size());
    for (const auto &[ip,op]:code.ops) {
        owned.push_back(op.as_flow(ip,subsystem));
        if (op.indirect_entry) call_roots.push_back(ip);
    }
    instructions=owned;
    std::optional<FlowRange> range;
    if (!owned.empty() && code.bound && !code.inferred && !code.fragment && !code.overlap && !code.windowed &&
        !code.resume_rva && std::uint64_t(owned.back().ip)+owned.back().length<=*code.bound)
        range=FlowRange{owned.front().ip,code.bound};
    build(code,range,contracted_falls,partition);
}

unsigned FunctionCFG::index_at(U32 ip) const {
    const auto it=std::ranges::lower_bound(instructions,ip,{},&FlowInstruction::ip);
    return it==instructions.end() || it->ip!=ip ? absent : static_cast<unsigned>(it-instructions.begin());
}

unsigned FunctionCFG::block_at(U32 ip) const {
    const auto i=index_at(ip);
    return i==absent ? absent : owner[i];
}

unsigned FunctionCFG::table_slots(const FunctionCode &code,unsigned from,unsigned to) const {
    // Only the owner's canonical graph has sorted (source, target) pairs.
    // Alias projections preserve discovery order and may add speculative edges.
    if (code.cfg.get()!=this) return 0;
    const auto edge=std::pair{from,to};
    const auto at=std::ranges::lower_bound(switch_edges,edge);
    return at==switch_edges.end() || *at!=edge ? 0 : table_counts[at-switch_edges.begin()];
}

// Check the canonical graph once per distinct edge, including all
// physical aliases. A possible indirect target cannot witness a slot.
bool FunctionCFG::linked_tables(const FunctionCode &code) const {
    if (code.cfg.get()!=this || !code.jumps.empty()) return false;
    unsigned prior=absent;
    std::size_t sources=0;
    for (unsigned i=0;i<switch_edges.size();++i) {
        const auto [from,to]=switch_edges[i];
        if (prior!=from) {
            if (blocks[from].exit!=Exit::None || instructions[blocks[from].last].flow!=Flow::IndirectJump) return false;
            prior=from;
            ++sources;
        }
        const auto at=code.ops.find(instructions[blocks[to].first].ip);
        if (!table_counts[i] || at==code.ops.end() || at->second.incoming<table_counts[i]) return false;
    }
    return sources==code.switches.size();
}

std::optional<U32> FunctionCFG::closed_target(const FunctionCode &code,U32 ip,std::uint64_t selector) const {
    const auto table=code.switches.find(ip);
    if (table==code.switches.end()) return {};
    const auto &t=table->second;
    if (!t.indexed_cases() || selector>=t.targets.size()) return {};
    const auto target=t.targets[static_cast<std::size_t>(selector)];
    const auto from=block_at(ip),to=block_at(target);
    if (from==absent || to==absent || blocks[from].exit!=Exit::None ||
        instructions[blocks[from].last].ip!=ip || instructions[blocks[from].last].flow!=Flow::IndirectJump ||
        instructions[blocks[to].first].ip!=target) return {};
    const auto count=table_slots(code,from,to);
    const auto dest=code.ops.find(target);
    if (!count || dest==code.ops.end() || dest->second.incoming<count) return {};
    return target;
}

bool FunctionCFG::call_entry(unsigned block,U32 entry) const {
    if (call_roots.empty()) return false;
    const auto ip=instructions[blocks[block].first].ip;
    return ip!=entry && std::binary_search(call_roots.begin(),call_roots.end(),ip);
}

bool FunctionCFG::has_extra_entry(U32 entry) const {
    return !entries.empty() || !exception_roots.empty() || outside_call_root ||
        call_roots.size()>1 || (!call_roots.empty() && call_roots.front()!=entry);
}

bool FunctionCFG::external(unsigned block) const {
    if (entries.empty() && exception_roots.empty()) return false;
    const auto ip=instructions[blocks[block].first].ip;
    return std::binary_search(entries.begin(),entries.end(),ip) ||
           std::binary_search(exception_roots.begin(),exception_roots.end(),ip);
}

template<class Code>
void FunctionCFG::build(const Code &code,std::optional<FlowRange> range,std::span<const U32> contracted_falls,
                        CFGPartition partition) {
    // Mark actual instruction starts before numbering blocks. Labels
    // can additionally denote a window boundary or an absent cold span.
    owner.resize(instructions.size());
    const auto mark=[&](U32 ip) {
        const auto i=index_at(ip);
        if (i==absent) return false;
        owner[i]=1;
        return true;
    };
    if constexpr (std::is_same_v<Code,FlowListing>) {
        auto label=code.labels.begin();
        for (unsigned i=0;i<instructions.size();++i) {
            while (label!=code.labels.end() && *label<instructions[i].ip) ++label;
            owner[i]=label!=code.labels.end() && *label==instructions[i].ip;
        }
    } else {
        unsigned i=0;
        for (const auto &[ip,op]:code.ops) owner[i++]=op.incoming || op.non_branch_entry;
    }
    const auto normalize=[](auto &ips) {
        std::ranges::sort(ips);
        ips.erase(std::unique(ips.begin(),ips.end()),ips.end());
    };
    if (partition.entry!=absent) mark(partition.entry);
    for (auto ip:partition.starts) mark(ip);
    if (partition.alias_paths)
        for (const auto &[ip,table]:code.switches) for (auto dest:table.other_local) mark(dest);
    normalize(entries);
    for (auto ip:entries) mark(ip);
    if (exceptions) {
        for (const auto &edge:exceptions->edges)
            if (mark(edge.target)) exception_roots.push_back(edge.target);
        normalize(exception_roots);
    }
    cfg_direct(instructions,[&](const auto &op) {
        if (op.target>=instructions.front().ip && op.target<=instructions.back().ip &&
            op.target!=op.ip+op.length) call_roots.push_back(op.target);
    },[&](const auto &op){mark(op.target);});
    normalize(call_roots);
    if (!partition.resumes.empty()) {
        partition_valid=std::ranges::is_sorted(partition.resumes);
        for (auto ip:partition.resumes) {
            const auto i=index_at(ip);
            if (i==absent || i+1>=instructions.size()) {partition_valid=false;break;}
            const auto &op=instructions[i];
            const auto dest=instructions[i+1].ip;
            const auto separates=[&](const auto &roots) {
                const auto next=std::upper_bound(roots.begin(),roots.end(),ip);
                return next!=roots.end() && *next<=dest;
            };
            if (op.no_return || op.flow!=Flow::Stop || op.length!=1 || dest<=ip || dest-ip>16 ||
                separates(entries) || separates(call_roots) || separates(exception_roots) ||
                (partition.entry>ip && partition.entry<=dest)) {partition_valid=false;break;}
            if constexpr (std::is_same_v<Code,FlowListing>) {
                if (!op.interrupt) {partition_valid=false;break;}
            } else if (code.ops.at(ip).ins.mnemonic!=ZYDIS_MNEMONIC_INT3 ||
                       code.ops.at(dest).non_branch_entry) {partition_valid=false;break;}
            owner[i+1]=1;
        }
    }
    if (partition.aliases) for (const auto &[ip,dests]:*partition.aliases) {
        const auto i=index_at(ip);
        if (i==absent || instructions[i].flow!=Flow::IndirectJump || !dests || dests->empty() ||
            code.jumps.contains(ip) || code.switches.contains(ip) ||
            !std::ranges::all_of(*dests,mark)) {partition_valid=false;break;}
    }
    std::erase_if(call_roots,[&](auto ip){return !mark(ip);});
    const auto connected=[&](unsigned i) {
        const auto &op=instructions[i];
        if (partition_valid && !partition.resumes.empty() &&
            std::binary_search(partition.resumes.begin(),partition.resumes.end(),op.ip)) return true;
        return i+1<instructions.size() && !op.stops() &&
            (std::uint64_t(op.ip)+op.length==instructions[i+1].ip ||
             (op.flow==Flow::Next && std::binary_search(contracted_falls.begin(),contracted_falls.end(),op.ip)));
    };
    for (unsigned i=0;i<instructions.size();++i) {
        if (!i || owner[i] || instructions[i-1].flow==Flow::Conditional || !connected(i-1) ||
            (partition.split_calls && instructions[i-1].flow==Flow::Call))
            blocks.push_back({i,i});
        blocks.back().last=i;
        owner[i]=static_cast<unsigned>(blocks.size()-1);
    }
    offsets.resize(blocks.size()+1);
    for (unsigned i=0;i<blocks.size();++i) {
        auto &b=blocks[i];
        const auto &op=instructions[b.last];
        if (op.flow==Flow::Jump || op.flow==Flow::Conditional) b.taken=block_at(op.target);
        if (connected(b.last)) b.fall=owner[b.last+1];
        if (b.taken!=absent) {
            ++offsets[b.taken];
            may_repeat|=b.taken<=i;
        }
        if (b.fall!=absent && b.fall!=b.taken) ++offsets[b.fall];
        if (op.flow==Flow::Conditional) branches.push_back({i,b.taken,b.fall,0});
        if (op.no_return) b.exit=Exit::NoReturn;
        else if (op.flow==Flow::Stop && b.fall==absent) b.exit=Exit::Stop;
        else if (op.flow==Flow::Jump && b.taken==absent && op.target!=absent && code.partial.empty() &&
                 range && range->end && (op.target<range->start || op.target>=*range->end)) b.exit=Exit::Tail;
        else if (op.flow==Flow::IndirectJump || (!op.stops() && b.fall==absent) ||
                ((op.flow==Flow::Conditional || op.flow==Flow::Jump) && b.taken==absent)) b.exit=Exit::Unresolved;
    }

    struct Transfer { unsigned source,dest,count; };
    std::vector<Transfer> transfers;
    cfg_dispatches(code.switches,code.jumps,true,partition.alias_paths,
        [&](U32 ip) -> std::optional<unsigned> {
            const auto source=block_at(ip);
            return source==absent ? std::nullopt : std::optional{source};
        },[&](unsigned source,U32 address,unsigned count,bool proven) {
            const auto dest=block_at(address);
            if (dest==absent) return false;
            transfers.push_back({source,dest,proven ? count : 0});
            return true;
        },[&](unsigned source){blocks[source].exit=Exit::None;});

    if (partition_valid && partition.aliases) for (const auto &[ip,dests]:*partition.aliases) {
        const auto source=block_at(ip);
        for (auto dest:*dests) transfers.push_back({source,block_at(dest),0});
    }

    // Alias-sensitive propagation preserves table order. Other
    // consumers use canonical block order.
    std::vector<unsigned> prior;
    if (partition.alias_paths && !transfers.empty()) {
        std::ranges::stable_sort(transfers,{},&Transfer::source);
        prior.resize(blocks.size(),absent);
    } else std::ranges::sort(transfers,[](auto a,auto b) {
        return std::pair{a.source,a.dest}<std::pair{b.source,b.dest};
    });
    for (const auto &[source,dest,count]:transfers) {
        if (!prior.empty()) {
            auto &slot=prior[dest];
            if (slot!=absent && switch_edges[slot].first==source) {
                table_counts[slot]+=count;
                continue;
            }
            slot=static_cast<unsigned>(switch_edges.size());
        } else if (!switch_edges.empty() && switch_edges.back()==std::pair{source,dest}) {
            table_counts.back()+=count;
            continue;
        }
        switch_edges.emplace_back(source,dest);
        table_counts.push_back(count);
        ++offsets[dest];
        may_repeat|=dest<=source;
    }
    const auto put=predecessor_slots(offsets,parents);
    for (auto i=unsigned(blocks.size());i--;) {
        const auto &b=blocks[i];
        if (b.fall!=absent && b.taken!=b.fall) put(i,b.fall);
        if (b.taken!=absent) put(i,b.taken);
    }
    for (auto it=switch_edges.rbegin();it!=switch_edges.rend();++it) put(it->first,it->second);
}

std::size_t FunctionCFG::storage_bytes() const {
    return sizeof(*this)+known_bytes()+stack_bytes()+owned.capacity()*sizeof(FlowInstruction)+blocks.capacity()*sizeof(Block)+
        (entries.capacity()+exception_roots.capacity()+call_roots.capacity())*sizeof(U32)+
        (owner.capacity()+offsets.capacity()+parents.capacity()+table_counts.capacity())*sizeof(unsigned)+
        branches.capacity()*sizeof(branches.front())+switch_edges.capacity()*sizeof(switch_edges.front())+
        (micro ? micro->storage_bytes()+2*sizeof(void *) : 0);
}

const MicroIR &FunctionCFG::micro_ir() const {
    if (!micro) micro=std::make_shared<MicroIR>();
    return *micro;
}

std::vector<bool> FunctionCFG::reaching(unsigned sink) const {
    if (sink>=blocks.size()) return {};
    std::vector<bool> seen(blocks.size());
    std::vector<unsigned> pending;
    reaching(sink,pending,seen,[&](unsigned id,unsigned){return std::optional{predecessors(id)};});
    return seen;
}

std::vector<unsigned> FunctionCFG::acyclic_order(unsigned root) const {
    if (root>=blocks.size() || !predecessors(root).empty()) return {};
    std::vector<unsigned> remaining(blocks.size());
    for (unsigned i=0;i<blocks.size();++i) remaining[i]=offsets[i+1]-offsets[i];
    std::vector<unsigned> result,ready{root};
    result.reserve(blocks.size());
    while (!ready.empty()) {
        const auto id=ready.back();
        ready.pop_back();
        result.push_back(id);
        // Visit the direct target before fall-through so an unblocked
        // continuation remains adjacent to its producer in the listing.
        successors(id,[&](unsigned dst) { if (!--remaining[dst]) ready.push_back(dst); });
    }
    if (result.size()!=blocks.size()) return {};
    return result;
}

bool CFGOrder::prepare(const FunctionCFG &cfg,unsigned root,std::span<const std::uint8_t> exits) {
    const auto count=cfg.blocks.size();
    if (root>=count || (!exits.empty() && exits.size()!=count)) return false;
    return link(unsigned(count),cfg.parents.size(),[&](unsigned i,auto &out) {
        if (exits.empty() || !exits[i]) cfg.successors(i,[&](unsigned dest) {out.push_back(dest);});
        return true;
    }) && traverse(root);
}

bool CFGOrder::transpose(CFGOrder &reverse,bool newest_first) const {
    if (offsets.size()<2 || !reverse.offsets.empty()) return false;
    const auto n=unsigned(offsets.size()-1);
    auto &ends=reverse.offsets;
    ends.resize(n+1);
    for (auto to:edges) {
        if (to>=n) return false;
        ++ends[to];
    }
    const auto put=predecessor_slots(ends,reverse.edges);
    for (unsigned i=0;i<n;++i) {
        const auto id=newest_first ? i : n-1-i;
        for (auto to:successors(id)) put(id,to);
    }
    return true;
}

bool CFGOrder::regions(CFGOrder &reverse,std::optional<Dominators> &dominance) {
    if (!schedule.empty() || !transpose(reverse)) return false;
    const auto n=unsigned(offsets.size()-1);
    schedule.reserve(n);
    dominance.emplace(0,offsets,edges,[&](unsigned id,auto visit) {
        for (auto p:reverse.successors(id)) visit(p);
    },&schedule);
    if (schedule.size()!=n) return false;
    std::reverse(schedule.begin(),schedule.end());
    return true;
}

void CFGOrder::latches(const Dominators &dom,unsigned head,std::vector<unsigned> &tails) const {
    tails.clear();
    for (auto p:successors(head)) if (dom.dominates(head,p)) tails.push_back(p);
}

bool CFGOrder::first_iteration(const FunctionCFG &cfg,std::vector<std::pair<U32,U32>> *removed) {
    if (!cyclic || schedule.empty()) return false;
    const Dominators dom(schedule.front(),offsets,edges,[&](unsigned dst,auto visit) {
        for (auto id:cfg.predecessors(dst)) visit(id);
    });
    unsigned keep=0;
    for (unsigned id=0;id<cfg.blocks.size();++id) {
        const auto out=successors(id);
        offsets[id]=keep;
        for (auto dst:out) {
            if (!dom.dominates(dst,id)) edges[keep++]=dst;
            else if (removed) removed->emplace_back(cfg.instructions[cfg.blocks[id].last].ip,
                                                    cfg.instructions[cfg.blocks[dst].first].ip);
        }
    }
    offsets.back()=keep;
    if (keep==edges.size()) return false;
    edges.resize(keep);
    if (removed) std::ranges::sort(*removed);
    return true;
}

const FunctionCFG &function_cfg(const Image &image,const FunctionCode &code) {
    if (!code.cfg) code.cfg=std::make_shared<const FunctionCFG>(code,image.pe.subsystem);
    return *code.cfg;
}
} // namespace dfa::native
