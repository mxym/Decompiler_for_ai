#include "native_function_cfg.hpp"
#include "native_function.hpp"
#include "native_micro_ir.hpp"
#include <type_traits>

namespace dfa::native {
using U32=std::uint32_t;

FunctionCFG::FunctionCFG(const FlowListing &code,std::shared_ptr<const CFGExceptionEdges> eh,
                         std::optional<FlowRange> range,std::span<const U32> secondary)
    : instructions(code.ops),entries(secondary.begin(),secondary.end()),call_roots(code.call_entries),
      exceptions(std::move(eh)) {
    build(code,range,{});
    outside_call_root=std::ranges::any_of(code.call_entries,[&](auto ip) {
        return (!range || ip!=range->start) && block_at(ip)==absent;
    });
}

FunctionCFG::FunctionCFG(const FunctionCode &code,std::uint16_t subsystem,std::span<const U32> contracted_falls)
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
    build(code,range,contracted_falls);
}

unsigned FunctionCFG::index_at(U32 ip) const {
    const auto it=std::ranges::lower_bound(instructions,ip,{},&FlowInstruction::ip);
    return it==instructions.end() || it->ip!=ip ? absent : static_cast<unsigned>(it-instructions.begin());
}

unsigned FunctionCFG::block_at(U32 ip) const {
    const auto i=index_at(ip);
    return i==absent ? absent : owner[i];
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
void FunctionCFG::build(const Code &code,std::optional<FlowRange> range,std::span<const U32> contracted_falls) {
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
    normalize(entries);
    for (auto ip:entries) mark(ip);
    if (exceptions) {
        for (const auto &edge:exceptions->edges)
            if (mark(edge.target)) exception_roots.push_back(edge.target);
        normalize(exception_roots);
    }
    for (const auto &op:instructions) {
        if (op.target==absent || op.target<instructions.front().ip || op.target>instructions.back().ip) continue;
        if (op.flow==Flow::Call && op.target!=op.ip+op.length) call_roots.push_back(op.target);
        if (op.flow==Flow::Jump || op.flow==Flow::Conditional) mark(op.target);
    }
    normalize(call_roots);
    std::erase_if(call_roots,[&](auto ip){return !mark(ip);});
    const auto connected=[&](unsigned i) {
        const auto &op=instructions[i];
        return i+1<instructions.size() && !op.stops() &&
            (std::uint64_t(op.ip)+op.length==instructions[i+1].ip ||
             (op.flow==Flow::Next && std::binary_search(contracted_falls.begin(),contracted_falls.end(),op.ip)));
    };
    for (unsigned i=0;i<instructions.size();++i) {
        if (!i || owner[i] || instructions[i-1].flow==Flow::Conditional || !connected(i-1))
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
            ++offsets[b.taken+1];
            may_repeat|=b.taken<=i;
        }
        if (b.fall!=absent && b.fall!=b.taken) ++offsets[b.fall+1];
        if (op.flow==Flow::Conditional) branches.push_back({i,b.taken,b.fall,0});
        if (op.no_return) b.exit=Exit::NoReturn;
        else if (op.flow==Flow::Stop) b.exit=Exit::Stop;
        else if (op.flow==Flow::Jump && b.taken==absent && op.target!=absent && code.partial.empty() &&
                 range && range->end && (op.target<range->start || op.target>=*range->end)) b.exit=Exit::Tail;
        else if (op.flow==Flow::IndirectJump || (!op.stops() && b.fall==absent) ||
                ((op.flow==Flow::Conditional || op.flow==Flow::Jump) && b.taken==absent)) b.exit=Exit::Unresolved;
    }

    struct Transfer { unsigned source,dest,count; };
    std::vector<Transfer> transfers;
    for (const auto &[ip,targets]:code.jumps) {
        const auto source=block_at(ip);
        if (source==absent) continue;
        for (auto address:targets) {
            const auto dest=block_at(address);
            if (dest!=absent) transfers.push_back({source,dest,0});
        }
    }
    for (const auto &[ip,table]:code.switches) {
        const auto source=block_at(ip);
        if (source==absent) continue;
        const auto proven=!table.possible() && !table.roots_only;
        bool closed=proven && !table.targets.empty() && table.other_local.empty() && !table.prefix;
        table.each_transfer([&](auto address,unsigned count) {
            const auto dest=block_at(address);
            if (dest!=absent) transfers.push_back({source,dest,proven ? count : 0});
            else closed=false;
        });
        if (closed) blocks[source].exit=Exit::None;
    }
    std::ranges::sort(transfers,[](auto a,auto b) {
        return std::pair{a.source,a.dest}<std::pair{b.source,b.dest};
    });
    for (const auto &[source,dest,count]:transfers) {
        if (!switch_edges.empty() && switch_edges.back()==std::pair{source,dest}) {
            table_counts.back()+=count;
            continue;
        }
        switch_edges.emplace_back(source,dest);
        table_counts.push_back(count);
        ++offsets[dest+1];
        may_repeat|=dest<=source;
    }
    for (std::size_t i=1;i<offsets.size();++i) offsets[i]+=offsets[i-1];
    parents.resize(offsets.back());
    auto cursors=offsets;
    for (const auto &[source,dest]:switch_edges) parents[cursors[dest]++]=source;
    for (unsigned i=0;i<blocks.size();++i) {
        const auto &b=blocks[i];
        if (b.taken!=absent) parents[cursors[b.taken]++]=i;
        if (b.fall!=absent && b.taken!=b.fall) parents[cursors[b.fall]++]=i;
    }
}

std::size_t FunctionCFG::storage_bytes() const {
    return sizeof(*this)+known_bytes()+owned.capacity()*sizeof(FlowInstruction)+blocks.capacity()*sizeof(Block)+
        (entries.capacity()+exception_roots.capacity()+call_roots.capacity())*sizeof(U32)+
        (owner.capacity()+offsets.capacity()+parents.capacity()+table_counts.capacity())*sizeof(unsigned)+
        branches.capacity()*sizeof(branches.front())+switch_edges.capacity()*sizeof(switch_edges.front())+
        (micro ? micro->storage_bytes()+2*sizeof(void *) : 0);
}

const MicroIR &FunctionCFG::micro_ir() const {
    if (!micro) micro=std::make_shared<MicroIR>();
    return *micro;
}

const FunctionCFG &function_cfg(const Image &image,const FunctionCode &code) {
    if (!code.cfg) code.cfg=std::make_shared<const FunctionCFG>(code,image.pe.subsystem);
    return *code.cfg;
}
} // namespace dfa::native
