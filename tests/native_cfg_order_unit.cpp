// Independent reachability oracle for the two CFG projections.
#include "native_function.hpp"
#include "native_compact_rows.hpp"
#include "native_exception.hpp"
#include "native_xmm.hpp"
#include "native_dominance.hpp"
#include "native_liveness.hpp"
#include "native_input_ssa.hpp"
#include "native_known_facts.hpp"
#include "native_value_flags.hpp"
#include "native_transfer_frontier.hpp"
#include "native_guard_range.hpp"
#include "native_micro_ir.hpp"
#include "native_abi_inputs.hpp"
#include "native_abi_summary.hpp"
#include "native_call_inputs.hpp"
#include "native_register_calls.hpp"
#include "native_stack_reads.hpp"
#include "native_use.hpp"
#include "native_function_cfg.hpp"
#include "native_call_predecessors.hpp"
#include <array>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
using namespace dfa::native;
constexpr unsigned count=4;
using Graph=std::array<unsigned,count>;

void require(bool value,const char *what) {
    if (!value) throw std::runtime_error(what);
}

void tree_intervals() {
    // All 7! parent-before-child trees on eight nodes. Check membership
    // against parent chains and the order needed for EH range charging.
    struct Node { unsigned parent,first,count; };
    for (unsigned seed=0;seed<5040;++seed) {
        std::array<Node,8> nodes{};
        unsigned code=seed;
        for (unsigned i=1;i<nodes.size();++i) {
            nodes[i].parent=code%i;
            code/=i;
        }
        index_subtrees(0,8,[&](unsigned v) { return nodes[v].parent; },
            [&](unsigned v) { return TreeSlots{nodes[v].first,nodes[v].count}; });
        for (unsigned i=0;i<nodes.size();++i) for (unsigned j=0;j<nodes.size();++j) {
            const auto &a=nodes[i],&b=nodes[j];
            auto p=j;
            while (p>i) p=nodes[p].parent;
            require((b.first-a.first<a.count)==(p==i),"tree coverage");
            if (i && i<j && a.parent==b.parent) require(b.first+b.count<=a.first,"unwind sibling order");
        }
    }
}

// Annotating an exit must not visit more graph edges or change the
// writer set. In particular a trivial phi can hide the selected arm.
void marked_sources() {
    using Step=BraunSSA::Step;
    using Sources=BraunSSA::Sources;
    const std::array<std::vector<unsigned>,4> pred{{{},{0,2},{0,1},{1,2}}};
    const BraunSSA::View view{3,4,0,[](unsigned i) {return std::pair{i,i+1};},
        [&](unsigned i) {return std::span<const unsigned>(pred[i]);}};
    auto same=[](const Sources &a,const Sources &b) {
        return a.from_entry==b.from_entry && a.writers==b.writers && a.unresolved==b.unresolved;
    };
    for (unsigned writes=0;writes<16;++writes) for (unsigned budget=0;budget<=12;++budget) {
        auto work=budget;
        const BraunSSA ssa(view,work,[&](unsigned i) {
            return writes&(1u<<i) ? Step::Write : Step::Pass;
        });
        const auto before=work;
        const auto all=ssa.sources();
        for (unsigned marks=0;marks<8;++marks) {
            BraunSSA::Via selected;
            for (unsigned i=0;i<3;++i) if (marks&(1u<<i)) selected.exits.push_back(i);
            require(same(all,ssa.sources(&selected)) && before==work,"exit tag changed the query");
            if (ssa.bounded()) continue;
            // A writer below a marked block ends that path. The selected
            // exits are both arms of a cycle with a common entry.
            unsigned reached=8;
            for (unsigned i=0;i<4;++i)
                for (unsigned b=0;b<4;++b) if (reached&~writes&(1u<<b))
                    for (auto p:pred[b]) reached|=1u<<p;
            unsigned via=reached&marks;
            for (unsigned i=0;i<4;++i)
                for (unsigned b=0;b<4;++b) if (via&~writes&(1u<<b))
                    for (auto p:pred[b]) via|=1u<<p;
            Sources expected;
            expected.from_entry=via&~writes&1;
            for (unsigned b=0;b<3;++b) if (via&writes&(1u<<b)) expected.writers.push_back(b);
            require(same(expected,selected.sources),"incorrect SSA exit provenance");
        }
    }
}

void vector_definitions() {
    using Step=BraunSSA::Step;
    unsigned before=9,work=4;
    bool bounded=false;
    auto writer=[](unsigned i) {return i==6 || i==3 ? Step::Write : Step::Pass;};
    require(BraunSSA::prefix(3,before,work,writer,&bounded)==Step::Write && before==6 && work==1,
            "first local definition");
    require(BraunSSA::prefix(3,before,work,writer,&bounded)==Step::Barrier && before==5 && !work && bounded,
            "linear projection limit");
    work=2;
    require(BraunSSA::prefix(4,before,work,writer)==Step::Pass && before==4 && work==1,"block fence");
    RegisterSet<std::uint8_t> live;
    for (unsigned i=0;i<32;++i) {
        live.need(i,15);
        live.consume(i,3);
        require(live[i]==12,"retain upper lanes");
    }
    live.clear_low();
    require(live.active==0xffff0000u && live[15]==0 && live[16]==12,"upper physical registers survive");
    const auto verify=[&](std::initializer_list<std::uint8_t> bytes,unsigned ids,unsigned primary) {
        MicroInstruction ins{};
        require(intel_decoder().read_data_selected({bytes.begin(),bytes.size()},ins.ins,ins.op),"vector decode");
        const auto micro=micro_op(ins);
        const auto writes=micro.vectors();
        require(writes.written==ids && writes.primary==primary,"vector destinations");
        for (unsigned id=0;id<32;++id)
            require(bool(micro.low_vector(id).written)==bool(ids&(1u<<id)),"SSA vector writer");
    };
    verify({0xc5,0xf8,0x77},0,UINT32_MAX); // vzeroupper
    verify({0xc5,0xfc,0x77},0xffff,UINT32_MAX);
    verify({0x66,0x0f,0x6f,0xca},2,1);
    verify({0x66,0x0f,0x7f,0x14,0x24},0,UINT32_MAX);
    verify({0x62,0x01,0x7c,0x08,0x28,0xfe},1u<<31,31);
}

void transfer_arrivals() {
    using namespace dfa::native::xref;
    struct Point {unsigned ip,flags,value; std::uint16_t link;};
    // All addresses collide. The per-IP limit counts only distinct
    // payloads of that IP. Reset must drop collision chains, including
    // ones whose storage is reused on a later projection.
    ProofQueue<Point,9,0,1,2> q;
    TransferFrontier<unsigned,64> tasks;
    for (unsigned round=0;round<4;++round) {
        q.reset();
        tasks.clear();
        auto add=[&](unsigned ip,unsigned value) {
            return q.admit<2>(ip,0,[&](const Point &p){return p.value==value;},
                [&](auto head,unsigned rank) {
                    tasks.schedule(q.size,rank*63);
                    return Point{ip,UINT32_MAX,value,head};
                });
        };
        for (unsigned ip=0;ip<4;++ip) {
            require(add(ip,round) && add(ip,round+1) && add(ip,round),"duplicate at rank boundary");
            require(!add(ip,round+2),"per-address context limit");
        }
        require(add(9,0) && !add(10,0) && add(0,round) && q.size==9,"full frontier");
        constexpr std::array order{8u,6u,4u,2u,0u,7u,5u,3u,1u};
        unsigned pos=0;
        require(tasks.resume() && tasks.drive([&](bool first) {
            require(pos<order.size() && tasks.active==order[pos],"priority order");
            if (first) return TransferStep::Advance;
            ++pos;
            return TransferStep::Done;
        }) && pos==order.size() && tasks.empty(),"priority drain");
        tasks.schedule(0,63);
    }
    q.reset();
    auto add=[&](unsigned flags) {
        return q.offer(10,flags,0,[](const Point &,unsigned){return true;},
                       [](unsigned bits,auto link){return Point{10,bits,0,link};});
    };
    require(add(5) && add(6) && add(7) && q.size==2,"masked alternatives");
    require(q.next()->flags==5 && q.next()->flags==2 && !q.next(),"masked visit order");
}

void compact_coordinates() {
    using K=BodyRowKind;
    FunctionBody body;
    body.track_sources=true;
    for (unsigned i=0;i<6;++i)
        body.rows.push_back({.rva=i,.kind=i==4 ? K::Assembly : K::Text,.op=nullptr,.text=std::to_string(i)});
    CompactRows identity{body};
    identity.run([](auto,auto,auto &) {return 0u;});
    require(body.compact_rows.empty() && body.alternatives.empty(),"identity leaves the index implicit");
    // Merge a pair, schedule a future condition, and retain its raw
    // action. Reallocation cannot change the original source IDs.
    CompactRows first{body};
    first.run([&](std::size_t i,std::size_t id,const BodyRow &) {
        if (!i) {
            BodyRow pair{.rva=0,.kind=K::Text,.op=nullptr,.text="pair"};
            first.sources(pair,0,2);
            first.emit(std::move(pair));
            first.replace(3,{.rva=3,.kind=K::Condition,.inline_action=5,.op=nullptr,.text={}});
            first.assembly_changed=true;
            return 2u;
        }
        if (i==3) {
            first.keep(id);
            return 2u;
        }
        return 0u;
    });
    require(body.compact_rows==std::vector<std::size_t>{6,2,7,5} && body.compact_assembly==true,
            "deferred and inline rows retain their coordinates");
    require(body.view_size(false)==6 && body.view_at(false,1).text=="1" &&
            body.view_at(true,0).text=="pair" && body.source_links.size()==2 &&
            body.source_links[1].input==1 && body.source_links[0].input==0,"compact evidence and original view");
    CompactRows second{body};
    second.run([&](std::size_t i,std::size_t,const BodyRow &) {
        if (i!=2) return 0u;
        --second.kept;
        second.emit({.rva=2,.kind=K::Text,.op=nullptr,.text="two"});
        second.assembly_changed=true;
        return 1u;
    });
    require(body.compact_rows==std::vector<std::size_t>{6,8,5} && body.compact_assembly==false,
            "preceding row consumption recomputes assembly without renumbering");
}

// Production paths consume the same transfer through different
// projections. Check it against the concrete machine result, including
// wrapped endpoints and replacement of a byte in the middle of a word.
void value_domains() {
    using fixed_width::Facts;
    const auto has=[](const Facts &x,std::uint64_t n) {
        return !x.is_bottom() && n>=x.lo && n<=x.hi && (n&x.known)==x.value;
    };
    for (unsigned x=0;x<256;++x) for (unsigned y=0;y<256;++y) {
        const auto lower=x-x%7;
        const auto a=Facts::top().range(lower,std::min(255u,x+9));
        const auto b=Facts::top().range(y&~3u,std::min(255u,y+2));
        require(has(Facts::arithmetic(ZYDIS_MNEMONIC_ADD,8,a,b),(x+y)&255),"wrapped add");
        require(has(Facts::arithmetic(ZYDIS_MNEMONIC_SUB,8,a,b),(x-y)&255),"wrapped sub");
        require(has(Facts::arithmetic(ZYDIS_MNEMONIC_AND,8,a,b),x&y),"logical and");
        require(has(Facts::arithmetic(ZYDIS_MNEMONIC_OR,8,a,b),x|y),"logical or");
        const auto n=(x<<12)|(y<<4)|3;
        auto prior=Facts::top().range(n-3,n+65);
        require(has(prior.insert(8,8,b),(n&~0xff00u)|(y<<8)),"AH keeps both neighbours");
        require(has(prior.insert(8,0,b),(n&~255u)|y),"AL retains upper bytes");
        require(has(prior.insert(16,0,b),(n&~65535u)|y),"AX retains upper bytes");
    }
    for (const unsigned width:{8u,16u,32u,64u}) {
        const auto top=fixed_width::low(width);
        const auto tail=Facts::top().range(top-4,top-1);
        const auto five=Facts::exact(5);
        const auto plus=Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,tail,five);
        require(plus.lo==0 && plus.hi==3,"uniform overflow remains contiguous");
        const auto sub=Facts::arithmetic(ZYDIS_MNEMONIC_SUB,width,plus,five);
        require(sub.lo==top-4 && sub.hi==top-1,"uniform borrow remains contiguous");
        const auto crossing=Facts::arithmetic(ZYDIS_MNEMONIC_ADD,width,tail,Facts::exact(3));
        require(has(crossing,top) && has(crossing,0),"mixed overflow retains both halves");
    }
    fixed_width::SmallConstSet<unsigned,4> blocked;
    for (unsigned k:{0u,1u,3u,4u}) require(blocked.insert(k,true),"excluded value");
    unsigned first=0,last=4;
    require(blocked.trim(first,last) && first==2 && last==2,"only one survivor");
    first=3;
    last=4;
    require(!blocked.trim(first,last),"excluded range is bottom");
}

// Compute reachability by saturation, without SCCs or dominators.
// Removing a block and rerunning this test determines dominance.
unsigned reachable(const Graph &graph,unsigned root,unsigned omit=count) {
    if (root==omit) return 0;
    unsigned seen=1u<<root;
    for (unsigned pass=0;pass<count;++pass)
        for (unsigned i=0;i<count;++i)
            if (seen&(1u<<i)) seen|=graph[i]&~(1u<<omit);
    return seen;
}

// Compute a separate forward fixed point for each bit. An empty
// successor set represents an open indirect exit in this fixture.
void liveness(const FunctionCFG &cfg,const Graph &graph,unsigned root,unsigned bits) {
    Graph reads{},writes{};
    for (unsigned i=0;i<count;++i) {
        reads[i]=((bits>>(3*i))^(i+root))&3;
        writes[i]=((bits>>(2*i+1))^(root+(3*i)))&15;
    }
    const unsigned mask=1u<<((bits+root)&3);
    unsigned seen=1u<<root;
    bool used=false;
    for (unsigned pass=0;pass<count;++pass) {
        for (unsigned i=0;i<count;++i) {
            if (!(seen&(1u<<i))) continue;
            if (mask&reads[i]) used=true;
            if (mask&writes[i]) continue;
            if (!graph[i]) used=true;
            seen|=graph[i];
        }
    }
    AbiBudget budget{1024};
    const auto apply=[&](LiveInput<unsigned> &row,unsigned index,unsigned &) {
        row.apply(reads[index],writes[index]);
    };
    require(unused_bits(cfg,root,mask,budget,budget,apply)==!used,"cyclic liveness");
}

bool unused(std::initializer_list<std::uint8_t> data,ZydisRegister reg=ZYDIS_REGISTER_RAX) {
    auto remaining=std::span<const std::uint8_t>(data.begin(),data.size());
    Image image(remaining);
    image.pe.image_size=0x2000;
    const auto length=static_cast<std::uint32_t>(data.size());
    image.pe.sections.push_back({".text",0x1000,length,0,length,0x60000020});
    FunctionCode code{std::pmr::get_default_resource()};
    std::uint32_t ip=0x1000;
    while (!remaining.empty()) {
        auto &op=code.ops.try_emplace(ip).first->second;
        require(intel_decoder().read(remaining,op.ins,op.ops),"decode");
        ip+=op.ins.length;
        const auto cat=op.ins.meta.category;
        if ((cat==ZYDIS_CATEGORY_UNCOND_BR || cat==ZYDIS_CATEGORY_COND_BR) && op.ins.raw.imm[0].is_relative)
            op.direct=static_cast<std::uint32_t>(ip+op.ins.raw.imm[0].value.s);
        remaining=remaining.subspan(op.ins.length);
    }
    code.bound=ip;
    for (auto &[pc,op]:code.ops) if (op.direct) {
        auto it=code.ops.find(*op.direct);
        if (it==code.ops.end()) continue;
        op.destination=&it->second;
        ++op.destination->incoming;
    }
    return dead_from(image,code,0x1000,reg);
}

// Leases from a nested query can outlive both cache rotation and the
// graph itself. Each instruction carries its own distinguishable payload.
void micro_leases() {
    constexpr unsigned n=2048,start=0x1000;
    std::vector<std::uint8_t> raw(5*n+1,0xb8);
    for (unsigned i=0;i<n;++i)
        for (unsigned b=0;b<4;++b) raw[5*i+1+b]=std::uint8_t(i>>(8*b));
    Image image{std::span<const std::uint8_t>(raw)};
    const auto length=static_cast<std::uint32_t>(raw.size());
    image.pe.image_size=start+length;
    image.pe.sections.push_back({".text",start,length,0,length,0x60000020});
    const auto valid=[](const MicroOp &op,unsigned value) {
        return op && op.decoded && op.ins==&op.decoded->ins && op.operands.data()==op.decoded->op &&
               op.ins->mnemonic==ZYDIS_MNEMONIC_MOV && op.ins->length==5 && op.operands.size()==2 &&
               op.operands[1].type==ZYDIS_OPERAND_TYPE_IMMEDIATE && op.operands[1].imm.value.u==value;
    };
    std::array<MicroOp,256> leases;
    {
        MicroIR ir;
        for (unsigned i=0;i<n*3;++i) {
            const unsigned index=i<n ? i : (i*617)%n;
            const auto ip=start+5*index;
            if (i%29==0) require(!ir.read(image,ip,4),"uncertified boundary");
            auto op=ir.read(image,ip,5);
            require(valid(op,index) && !ir.read(image,ip,6),"decode or boundary mismatch");
            if (i<leases.size()) leases[i]=op;
            if (i%5==0) require(valid(ir.read(image,ip),index),"hot lease");
            if (i%11==0) require(!ir.read(image,start+5*n),"truncated opcode");
        }
        require(ir.storage_bytes()<=sizeof(ir)+256*(sizeof(MicroInstruction)+128),"decode storage grew");
        for (unsigned i=0;i<leases.size();++i)
            require(valid(leases[i],i) && valid(ir.read(image,start+5*i),i),"reloaded lease");
    }
    for (unsigned i=0;i<leases.size();++i) require(valid(leases[i],i),"orphaned lease");
    auto last=MicroIR{}.read(image,start+5*(n-1));
    require(valid(last,n-1),"temporary graph lease");
}

// Exercise both storage policies with the same logical keys. Equal
// changes to a small entry and its limit keep these in one two-way set.
template<bool sparse>
void abi_summary_costs() {
    AbiSummaryCache<CallInputs,1,sparse> cache;
    unsigned work=20;
    const AbiTarget a{1,AbiId::Win64},b{2,AbiId::Win64},c{3,AbiId::Win64};
    require(!cache.find({},0,work) && work==20,"empty summary hit");
    CallInputs input;
    input.bits[2]=16;
    input.stack[15]=64;
    input.stack_floating=0x8000;
    input.trial.holes=0x100;
    input.trial.bits[1]=8;
    input.trial.site_only=true;
    input.corroborate=true;
    cache.store(a,17,9,input);
    cache.store(b,18,6,{});
    require(!cache.find(a,16,work) && !cache.find({1,AbiId::SysV64},17,work) &&
            work==20,"input key or limit crossed");
    auto hit=cache.find(a,17,work);
    require(hit && work==11 && hit->bits==input.bits && hit->stack==input.stack &&
            hit->stack_floating==input.stack_floating && hit->trial==input.trial &&
            hit->corroborate,"full input proof not retained");
    cache.store(c,19,5,{});
    require(!cache.find(b,18,work) && work==11,"cold way not evicted");
    hit=cache.find(c,19,work);
    require(hit && !hit->resolved && work==6,"negative entry not charged");
    require(!cache.find(a,17,work) && work==6,"overdrawn summary hit");
    cache.store(a,17,6,{});
    hit=cache.find(a,17,work);
    require(hit && !work && !hit->corroborate && !hit->stack[15],"stale entry after replacement");
}

void abi_queue_boundaries() {
    struct Node : AbiEquation<Node> { unsigned visits=0; };
    for (bool ordered:{false,true}) for (bool exact:{false,true}) {
        Node a,b;
        a.depends(a);
        a.depends(b);
        b.depends(a);
        b.depends(a);
        // Four edges, eight notifications and five or six visits.
        // A self-notification can refill the slot just popped. Repeated
        // edges are charged even though a queued node cannot enter twice.
        AbiBudget work{4u+8u+(ordered ? 6u : 5u)};
        if (!exact) --work.remaining;
        std::string order;
        const auto visit=[&](Node &n) {
            order.push_back(&n==&a ? 'a' : 'b');
            return ++n.visits<=2;
        };
        const auto later=[&](Node *x,Node *y) {return x==&a && y==&b;};
        bool ok=ordered ? solve_abi(a,work,visit,later) : solve_abi(a,work,visit);
        std::string_view expected=ordered ? "bababa" : "baaba";
        if (!exact) expected.remove_suffix(1);
        require(ok==exact && !work.remaining && order==expected,"ABI cycle order or budget");
    }
}

void abi_state_lifetime() {
    struct Rejected {};
    struct State {
        unsigned tag;
        explicit State(unsigned tag):tag(tag) {}
        State(const State &s):tag(s.tag) {if (!tag) throw Rejected{};}
        bool merge(const State &) {return false;}
    };
    using Rows=AbiArrivals<State,true,0,AbiBlockRows>;
    Rows rows(17);
    Rows::Slot slot;
    for (unsigned i=1;i<=16;++i) require(rows.add(0,State{i},17,&slot),"ABI admission");
    auto *first=&rows.rows[0];
    try {
        rows.add(0,State{0},17,&slot);
        require(false,"failed copy accepted");
    } catch (const Rejected &) {}
    require(rows.rows.size()==16 && slot.last==15 && rows.rows[15].next==Rows::none,
            "failed admission published a link");
    require(rows.add(0,first->value,17,&slot) && first==&rows.rows[0] &&
            rows.rows[15].next==16 && rows.rows[16].value.tag==1,"ABI tail page retry");

    // Admission must snapshot an initial state borrowed from the output.
    FlowListing listing;
    FunctionCFG cfg(listing);
    cfg.blocks.resize(1);
    cfg.offsets={0,0};
    std::vector<std::optional<State>> inputs(1);
    inputs.front().emplace(7);
    const auto step=[&](unsigned,State &s) {inputs.at(0).value().tag=0;return s.tag==7;};
    require(abi_inputs(cfg,0,1,*inputs.front(),1,step,&inputs) && inputs.size()==1 &&
            inputs[0] && inputs[0]->tag==7,"ABI seed aliases output");
}

// A terminal call has no result that could corroborate a tentative
// signature. Vary the evidence on each side of the call independently.
void terminal_arguments() {
    std::array<std::uint8_t,64> bytes{};
    bytes[0]=0xcc;
    bytes[17]=bytes[21]=bytes[25]=0x10; // one RUNTIME_FUNCTION
    bytes[20]=1;
    bytes[24]=32;
    bytes[32]=1; // UNWIND_INFO v1
    Image image{std::span<const std::uint8_t>(bytes)};
    auto &pe=image.pe;
    pe.pe64=true; pe.machine=0x8664; pe.subsystem=3; pe.image_size=0x2000;
    pe.sections.push_back({".text",0x1000,64,0,64,0x60000020});
    pe.exception.rva=0x1010;
    pe.exception.size=12;
    for (unsigned n=1;n<4;++n) {
        const auto mask=static_cast<std::uint8_t>((1u<<n)-1);
        WinEntryReads reads{};
        reads.complete=reads.terminated=true;
        reads.through=mask;
        CallInputs inputs{};
        inputs.resolved=inputs.corroborate=true;
        inputs.count=n;
        WinRegisterSetup site{};
        site.reset=true;
        site.assigned=site.recent=site.continuous=site.common=site.gpr=mask;
        for (unsigned i=0;i<n;++i) {
            reads.gpr[i]=reads.demanded[i]=i==1 ? 255 : 15;
            inputs.bits[i]=site.written[i]=site.fresh[i]=site.bits[i]=i==1 ? 64 : 32;
        }
        const auto proof=reads.register_inputs(image,0x1000,inputs);
        const auto admitted=[&](const WinRegisterSetup &s) {
            bool peers=false;
            return proof.match(s,peers) && peers;
        };
        require(proof.valid && proof.count==n && proof.terminal && proof.required==mask &&
                proof.peers && admitted(site),"short terminal needs peer");
        auto other=site;
        other.unknown=other.frame_unknown=true;
        require(!admitted(other),"unresolved nonliteral terminal input");
        other.literals=mask;
        require(admitted(other),"fresh constants independent of memory");
        other.partial_stack=true;
        require(!admitted(other),"partial stack preparation");
        other=site;
        other.gpr|=1u<<n;
        require(!admitted(other),"extra prepared input");
        other=site;
        other.continuous&=~1u;
        require(!admitted(other),"missing setter on one branch");
        other=site;
        other.fresh[0]=16;
        require(!admitted(other),"narrow preparation");
        auto open=reads;
        open.through|=1u<<n;
        require(!open.register_inputs(image,0x1000,inputs).valid,"live forwarded suffix");
        open=reads;
        open.demanded[0]=3;
        require(!open.register_inputs(image,0x1000,inputs).valid,"short read cannot prove dword");
        open=reads;
        open.untraced=1;
        require(!open.register_inputs(image,0x1000,inputs).valid,"unverified transfer");
        inputs.resolved=false;
        require(!reads.register_inputs(image,0x1000,inputs).valid,"terminal count cannot be guessed");
    }
}

void consumers() {
    require(unused({0xb0,1,0x0f,0xb6,0xc0,0xc3}),"AL overwritten before zero-extension");
    require(!unused({0xb0,1,0x0f,0xb6,0xc4,0xc3}),"AH remains after AL");
    require(unused({0xb4,1,0x0f,0xb6,0xc4,0xc3}),"AH overwritten before zero-extension");
    require(!unused({0xb4,1,0x0f,0xb7,0xc0,0xc3}),"AX also reads AL");
    require(!unused({0x8b,0x00,0xc3}),"memory base read before overwrite");
    require(!unused({0x0f,0x45,0xc1,0xc3}),"conditional overwrite");
    require(!unused({0x9e,0x31,0xc0,0xc3}),"implicit AH");
    require(!unused({0x0f,0xbc,0xc1,0xc3}),"BSF possibly zero input");
    require(!unused({0x48,0x0f,0xbd,0xc1,0xc3}),"BSR possibly zero input");
    require(!unused({0x11,0xc0,0xc3}),"ADC needs old bits");
    require(!unused({0xd3,0xe0,0xc3}),"variable shift");
    require(!unused({0xf7,0xe3,0xc3}),"implicit accumulator read");
    require(unused({0x99,0xc3},ZYDIS_REGISTER_RDX),"sign extension defines high output");
    require(!unused({0xd3,0xe0,0x31,0xc9,0xc3},ZYDIS_REGISTER_RCX),"implicit CL");
    require(!unused({0x74,2,0xb0,1,0x0f,0xb6,0xc0,0xc3}),"diamond bypass");
    require(unused({0x74,4,0xb0,1,0xeb,2,0xb0,2,0x0f,0xb6,0xc0,0xc3}),"both arms kill AL");
    require(!unused({0x74,4,0xb0,1,0xeb,2,0xb4,2,0x0f,0xb6,0xc0,0xc3}),"different byte per arm");
    require(!unused({0x74,0x24,0x31,0xc0,0xc3}),"unknown exit");
    require(unused({0x19,0xc0,0xc3}),"same operand carry");
    require(!unused({0x19,0xc8,0xc3}),"distinct operands");

    FlowListing listing;
    listing.ops={{0,UINT32_MAX,1,Flow::Next},{1,0,1,Flow::Conditional},{2,UINT32_MAX,1,Flow::Stop}};
    FunctionCFG cfg(listing);
    const auto use=[](LiveInput<unsigned> &v,unsigned i,unsigned &) {
        if (i==0) v.apply(1,0);
    };
    AbiBudget ample{100},empty{0};
    require(!unused_bits(cfg,1,1u,ample,ample,use),"block prefix after a backedge");
    require(unused_bits(cfg,1,2u,ample,ample,use),"dead high lane");
    require(!unused_bits(cfg,1,2u,ample,empty,use),"unfunded graph");
    require(!unused_bits(cfg,1,2u,empty,ample,use),"unfunded decode");
}

// Compare projected regions with reachability on the original graph.
// Duplicate alternating destinations to model several physical slots.
void region_orders(const Graph &adjacency) {
    CFGOrder forward,reverse;
    std::optional<Dominators> dom;
    std::array<std::vector<unsigned>,count> expected;
    require(forward.link(count,count*2,[&](unsigned i,auto &out) {
        for (unsigned j=0;j<count;++j) if (adjacency[i]&(1u<<j))
            for (unsigned copy=0;copy<=((i^j)&1);++copy) {
                out.push_back(j);
                expected[j].push_back(i);
            }
        return true;
    }),"projection");
    CFGOrder descending;
    require(forward.transpose(descending,true),"latest incoming edge first");
    for (unsigned i=0;i<count;++i) {
        const auto list=descending.successors(i);
        require(std::equal(list.begin(),list.end(),expected[i].rbegin(),expected[i].rend()),
                "descending predecessor order");
    }

    // The renderer considers all disconnected components. Siblings
    // already finished may still be active members of a larger SCC.
    std::vector<std::pair<unsigned,unsigned>> wanted,observed;
    unsigned visited=0,active=0;
    auto collect=[&](auto &self,unsigned i)->void {
        visited|=1u<<i;
        active|=1u<<i;
        for (unsigned j=0;j<count;++j) if (adjacency[i]&(1u<<j))
            for (unsigned copy=0;copy<=((i^j)&1);++copy) {
                if (!(visited&(1u<<j))) self(self,j);
                else if (i!=j && (active&(1u<<j))) wanted.emplace_back(j,i);
            }
        active&=~(1u<<i);
    };
    for (unsigned i=0;i<count;++i) if (!(visited&(1u<<i))) collect(collect,i);
    require(forward.traverse(0,false,[&](unsigned head,unsigned tail) {
        observed.emplace_back(head,tail);
        return true;
    }) && wanted==observed,"renderer back edges");
    if (!wanted.empty()) {
        unsigned calls=0;
        require(!forward.traverse(0,false,[&](unsigned,unsigned) {++calls;return false;}) &&
                calls==1,"stop after first reduction");
    }
    const bool complete=reachable(adjacency,0)==(1u<<count)-1;
    require(forward.regions(reverse,dom)==complete,"region reachability");
    for (unsigned i=0;i<count;++i)
        require(std::ranges::equal(reverse.successors(i),expected[i]),"predecessor order and slot count");
    if (!complete) return;

    std::vector<unsigned> latches,members;
    std::vector<bool> seen(count);
    for (unsigned head=0;head<count;++head) {
        reverse.latches(*dom,head,latches);
        std::vector<unsigned> actual;
        const auto without=reachable(adjacency,0,head);
        unsigned mask=1u<<head;
        for (auto p:expected[head]) if (!(without&(1u<<p))) {
            actual.push_back(p);
            mask|=1u<<p;
        }
        require(actual==latches,"all physical back edges");
        if (actual.empty()) continue;
        members.clear();
        unsigned inspected=0;
        require(reverse.natural_loop(head,latches,members,seen,[&](unsigned id,auto) {
            require(id!=head && !(inspected&(1u<<id)),"loop duplicates");
            inspected|=1u<<id;
            return true;
        }),"natural loop");
        for (unsigned i=0;i<count;++i) if (reachable(adjacency,i,head)&mask) mask|=1u<<i;
        require((inspected|(1u<<head))==mask && members.front()==head &&
                members.size()==std::popcount(mask),"natural loop boundary");
        for (auto i:members) seen[i]=false;
    }
    for (bool backward:{false,true}) {
        if (backward) require(forward.traverse(0,true),"opposite branch order");
        std::vector<unsigned> order;
        unsigned visited=0;
        auto walk=[&](auto &self,unsigned i)->void {
            if (visited&(1u<<i)) return;
            visited|=1u<<i;
            for (unsigned k=0;k<count;++k) {
                const auto dst=backward ? count-k-1 : k;
                if (adjacency[i]&(1u<<dst)) self(self,dst);
            }
            order.push_back(i);
        };
        walk(walk,0);
        require(std::equal(order.begin(),order.end(),forward.schedule.rbegin(),forward.schedule.rend()),
                "projected postorder");
    }
}

void graphs() {
    FlowListing listing;
    for (unsigned i=0;i<count;++i) {
        listing.ops.push_back({i,UINT32_MAX,1,Flow::IndirectJump});
        listing.labels.push_back(i);
    }
    FlowListing verified;
    verified.ops=listing.ops;
    verified.labels=listing.labels;
    Graph adjacency{};
    for (unsigned bits=0;bits<(1u<<(count*count));++bits) {
        for (unsigned i=0;i<count;++i) {
            adjacency[i]=(bits>>(i*count))&15;
            auto &targets=listing.jumps[i];
            targets.clear();
            for (unsigned j=0;j<count;++j) if (adjacency[i]&(1u<<j)) targets.push_back(j);
            verified.switches[i].targets=targets;
        }
        // Keep the original unconfirmed jump graph for order checks.
        // Only a verified table can close all live exits.
        region_orders(adjacency);
        FunctionCFG cfg(listing),closed(verified);
        for (unsigned root=0;root<count;++root) {
            liveness(closed,adjacency,root,bits);
            AbiBudget unknown{1024};
            require(!unused_bits(cfg,root,1u,unknown,unknown,[](auto &,unsigned,unsigned &) {}),
                    "unverified jump cannot kill a value");
            CFGOrder traversal;
            const bool complete=reachable(adjacency,root)==15;
            require(traversal.prepare(cfg,root)==complete,"connectivity");
            const auto linear=cfg.acyclic_order(root);
            if (!complete) {
                require(linear.empty(),"partial topological order");
                continue;
            }
            bool cyclic=false,removed=false;
            Graph retained=adjacency;
            for (unsigned i=0;i<count;++i) {
                bool repeats=false;
                for (unsigned j=0;j<count;++j) if (adjacency[i]&(1u<<j)) {
                    repeats|=(reachable(adjacency,j)&(1u<<i))!=0;
                    if (!(reachable(adjacency,root,j)&(1u<<i))) {
                        retained[i]&=~(1u<<j);
                        removed=true;
                    }
                }
                require(repeats==traversal.in_loop[i],"loop membership");
                cyclic|=repeats;
            }
            require(cyclic==traversal.cyclic && linear.empty()==cyclic,"cycle rejection");
            if (!cyclic) {
                unsigned seen=0;
                for (auto id:linear) {
                    seen|=1u<<id;
                    require(!(seen&adjacency[id]),"producer after consumer");
                }
                require(seen==15,"incomplete acyclic order");
            }
            require(traversal.first_iteration(cfg,nullptr)==removed,"natural iterations");
            for (unsigned i=0;i<count;++i) {
                unsigned actual=0,original=0;
                for (auto dst:traversal.successors(i)) actual|=1u<<dst;
                cfg.successors(i,[&](auto dst){ original|=1u<<dst; });
                require(retained[i]==actual && original==adjacency[i],"irreducible edge or mutated graph");
            }
        }
    }
}

void projections() {
    FlowListing code;
    code.ops={{10,UINT32_MAX,3,Flow::Next},{13,90,2,Flow::Conditional},
              {15,UINT32_MAX,3,Flow::IndirectJump},{90,12,5,Flow::Call},
              {95,UINT32_MAX,1,Flow::Stop},{0xeffffff0,UINT32_MAX,4,Flow::Next}};
    code.call_entries={95,95};
    auto &table=code.switches[15];
    table.targets={10,90};
    table.aliases={{10,5,4},{90,7,11}};
    table.other_local={95};
    code.jumps[80]={90};
    CallPredecessors page;
    require(page.prepare_window(10,code),"short listing");
    auto &index=page.incoming;
    const auto edges=index.into(90);
    require(edges.size()==3 && edges[0].from==13 && edges[1].from==15 &&
            edges[1].count==7 && edges[2].from==80,"local, physical, outside");
    require(index.root(10) && index.root(12) && index.root(95) && index.into(95).empty(),
            "calls and alternative roots");
    CFGCursor view(index,code.ops);
    for (unsigned pass=0;pass<3;++pass) {
        require(view.previous(95)==5 && view.previous(90)==0 && view.previous(15)==2 &&
                view.previous(13)==3 && !view.previous(10),"backwards");
        require(!view.previous(14) && !view.previous(18) && !view.previous(0xeffffff0) &&
                view.previous(0xeffffff4)==4 && !view.previous(0xeffffff5),"gaps and interiors");
        require(view.into(90).size()==3 && view.into(90).size()==3 && view.into(15).empty(),
                "source cursor");
    }
    index.add_roots(std::array<std::uint32_t,2>{90,95});
    require(index.root(90) && index.other_root(12,95),"discovered call root");

    // Preparing an index for an earlier callback query cannot buy a
    // larger window. A repeated destination is one source, many slots.
    FlowListing dense;
    dense.switches[10].targets.assign(65537,32);
    CallPredecessors cold,warm;
    warm.incoming.build(10,dense.ops,dense.switches,dense.jumps);
    require(warm.incoming.into(32).size()==1 && warm.incoming.into(32)[0].count==65537,"physical count");
    require(!cold.prepare_window(10,dense) && !warm.prepare_window(10,dense),"equal window budget");
    cold.incoming.build(10,dense.ops,dense.switches,dense.jumps);
    require(!cold.prepare_window(10,dense) && !warm.prepare_window(10,dense),"repeat after callback");
    dense.switches[10].targets.pop_back();
    CallPredecessors exact;
    require(exact.prepare_window(10,dense) && exact.prepare_window(10,dense),"inclusive window bound");
}

void exceptions() {
    // Source order differs from landing order. The first two protected
    // calls share a pad and a third call is discovered in that pad.
    ExceptionPaths paths;
    paths.gnu_roots=true;
    paths.paths={{100,"landing pad","",10,15},{100,"landing pad","",20,30},
                 {50,"landing pad","",100,105},{40,"landing pad","",110,115}};
    const std::array<FlowInstruction,4> normal{{
        {10,500,5,Flow::Call},{15,101,5,Flow::Call},{21,600,6,Flow::Call},{32,0,1,Flow::Stop}}};
    const auto edges=paths.graph_edges();
    CFGProtectedCalls pads(paths,normal,true,edges);
    require(pads.seed([](const auto &){return true;}),"valid unwind sites");
    require(pads.roots==std::vector<std::uint32_t>{100},"single landing entry");
    require(pads.active==std::vector<bool>{true,true,false,false},"independent PC intervals");
    require(pads.activate(100,105)==50 && !pads.activate(100,105),"nested landing");
    require(pads.roots==std::vector<std::uint32_t>{100,50},"retain nested landing for boundary validation");
    require(pads.rejoined(32) && !pads.rejoined(31),"normal continuation");
    require(!pads.activate(109,114) && pads.partial && !pads.invalid && !pads.active[3],"straddling call");
    CFGProtectedCalls other(paths,normal,false,edges);
    require(!other.rejoined(10) && other.activate(21,23)==100,"independent projection");
    require(!other.activate(28,31) && other.partial && !other.invalid,"end of interval");
    require(other.activate(110,115)==40,"disjoint landing after a bad interval");
    paths.paths[1].begin=14;
    require(CFGProtectedCalls(paths).invalid,"overlapping protected PC intervals");
    paths.paths[1].begin=20;
    paths.paths[0].entry=20;
    require(CFGProtectedCalls(paths,normal,true,edges).invalid,"stale exception graph");
}

// Decode all three instruction families, then check the edge facts
// and the rendered interval independently against integer order.
// Validate the shared forward and reverse flag equations without
// consulting the decoder's flag model. Use a widened signed result for OF.
void arithmetic_states() {
    namespace cc=xref::conditions;
    const auto sign=[](unsigned x) {return int(x)-int(x&128u)*2;};
    for (auto m:{ZYDIS_MNEMONIC_ADD,ZYDIS_MNEMONIC_SUB,ZYDIS_MNEMONIC_CMP,
                 ZYDIS_MNEMONIC_OR,ZYDIS_MNEMONIC_AND,ZYDIS_MNEMONIC_XOR,ZYDIS_MNEMONIC_TEST}) {
        const bool add=m==ZYDIS_MNEMONIC_ADD, sub=m==ZYDIS_MNEMONIC_SUB || m==ZYDIS_MNEMONIC_CMP;
        for (unsigned y=0;y<256;++y) {
            const auto any=branch::operand_states(m,8,{},y);
            const auto subset=branch::operand_states(m,8,{},y,false,0x95);
            for (unsigned x=0;x<256;++x) {
                const int wide=add ? sign(x)+sign(y) : sub ? sign(x)-sign(y) : 0;
                const unsigned value=(add || sub) ? unsigned(wide)&255 :
                    m==ZYDIS_MNEMONIC_OR ? x|y : m==ZYDIS_MNEMONIC_XOR ? x^y : x&y;
                const bool carry=add ? x+y>=256 : sub && x<y;
                const bool overflow=wide< -128 || wide>127;
                const unsigned flags=unsigned(carry) | ((std::popcount(value)%2==0)<<1) | ((!value)<<2) |
                                     ((value>=128)<<3) | (overflow<<4);
                const auto expected=1u<<flags;
                require(branch::operand_states(m,8,x,y)==expected,"exact flags");
                require((any&expected) && ((x&~0x95u) || (subset&expected)),"conservative operand flags");
            }
        }
    }
    for (unsigned width:{8u,16u,32u,64u}) {
        const auto neg=std::uint64_t{1}<<(width-1);
        require(!(branch::operand_states(ZYDIS_MNEMONIC_CMP,width,{},0)&(cc::cf|cc::of)), "compare zero");
        require(!(branch::operand_states(ZYDIS_MNEMONIC_CMP,width,{},neg)&(cc::sf^cc::of)), "signed minimum");
        require(!(branch::operand_states(ZYDIS_MNEMONIC_SUB,width,{},neg-1)&~(cc::zf|(cc::sf^cc::of))),
                "signed maximum");
        const auto add_sign=branch::operand_states(ZYDIS_MNEMONIC_ADD,width,{},neg);
        require(add_sign==branch::operand_states(ZYDIS_MNEMONIC_ADD,width,neg,{}) &&
                add_sign && !(add_sign&~(cc::sf^cc::of)), "sign bias");
        require(branch::operand_states(ZYDIS_MNEMONIC_SBB,width,{},{},true)==
                (cc::known_flags(width,0,0,false)|cc::known_flags(width,0,1,false)), "same source borrow");
        require(branch::operand_states(ZYDIS_MNEMONIC_SBB,width,{},{})==UINT32_MAX,"independent carry input");
        require(!(branch::operand_states(ZYDIS_MNEMONIC_OR,width,{},neg)&(cc::zf|~cc::sf)),"forced sign");
        require(branch::operand_states(ZYDIS_MNEMONIC_SUB,width,{},{},true)==cc::known_flags(width,0,0,false),
                "same source subtraction");
        for (auto m:{ZYDIS_MNEMONIC_INC,ZYDIS_MNEMONIC_DEC}) {
            const auto flags=branch::operand_states(m,width,1,{});
            require(flags && cc::flip(flags,0)==flags,"incoming carry retained");
        }
    }
}

void integer_predicates() {
    namespace cc=xref::conditions;
    using U=std::uint64_t;
    ZydisDecoder decoder;
    require(ZYAN_SUCCESS(ZydisDecoderInit(&decoder,ZYDIS_MACHINE_MODE_LONG_64,ZYDIS_STACK_WIDTH_64)),"decoder");
    const auto decode=[&](unsigned op) {
        const std::uint8_t data[]{0x0f,static_cast<std::uint8_t>(op),0xc1,0,0,0};
        ZydisDecodedInstruction ins{};
        require(ZYAN_SUCCESS(ZydisDecoderDecodeInstruction(&decoder,nullptr,data,sizeof(data),&ins)),"cc decode");
        return ins.mnemonic;
    };
    for (unsigned n=0;n<16;++n) {
        const auto j=decode(0x80+n),set=decode(0x90+n),move=decode(0x40+n);
        require(cc::jump_code(j)==n && cc::opposite_jump(j)==decode(0x80+(n^1)),"complement");
        const auto select=n<2 || n==10 || n==11 ? ZYDIS_MNEMONIC_INVALID : j;
        require(cc::selected_jump(set)==select && cc::selected_jump(move)==select &&
                cc::selected_jump(j)==ZYDIS_MNEMONIC_INVALID && cc::jump_code(move)==16,"selection");
        constexpr unsigned fp[]{0,0,9,6,10,5,11,4,0,0,8,7,0,0,0,0};
        constexpr unsigned cfzf[]{0,0,12,3,10,5,14,1,0,0,0,0,0,0,0,0};
        require(cc::floating_set(n)==fp[n] && cc::carry_zero_set(n)==cfzf[n],"unordered and CF/ZF");
    }
    require(cc::jump_code(ZYDIS_MNEMONIC_JRCXZ)==16 &&
            cc::selected_jump(ZYDIS_MNEMONIC_SETSSBSY)==ZYDIS_MNEMONIC_INVALID,"non-flag consumers");
    const auto accepts=[](unsigned n,U x,U y,U sign) {
        const auto less=((x^y)&sign) ? (x&sign)!=0 : x<y;
        const bool take=n<4 ? x<y : n<6 ? x==y : n<8 ? x<=y :
                        n<10 ? (x&sign)!=0 : n<14 ? less : less || x==y;
        return take!=bool(n&1);
    };
    for (unsigned n:{2u,3u,4u,5u,6u,7u,8u,9u,12u,13u,14u,15u}) {
        const auto j=decode(0x80+n);
        for (unsigned y=0;y<256;++y) {
            const auto span=guard_range::interval({j,y},255);
            if (n/2==4 && y) {require(!span,"JS requires zero RHS");continue;}
            require(bool(span),"byte interval");
            const fixed_width::Bound guard(n/2==4 ? n+4 : n,8,0,y,nullptr);
            for (unsigned x=0;x<256;++x) {
                const bool take=accepts(n,x,y,128);
                const bool inside=((x-span->first)&255)<((span->end-span->first)&255);
                require((inside!=span->inverted)==take,"byte domain");
                require(guard.apply(fixed_width::Facts::exact(x)).is_bottom()!=take,"byte refinement");
            }
        }
        for (unsigned width:{8u,16u,32u,64u}) {
            const U sign=U{1}<<(width-1),mask=sign|(sign-1);
            const std::array values{U{0},U{1},sign-1,sign,sign+1,mask-1,mask};
            for (U y:values) {
                if (n/2==4 && y) continue;
                for (U bias:values) {
                    auto a=*guard_range::interval({j,y},mask);
                    a.translate(bias,mask);
                    const auto b=*guard_range::interval({ZYDIS_MNEMONIC_JNZ,bias},mask);
                    std::array<U,6> cuts;
                    std::array<unsigned,6> targets;
                    std::array<guard_range::Split,2> nodes{{{0,1,2,1},{1,2,3,4}}};
                    const auto len=guard_range::partition(mask,std::array{a,b},2,nodes,2,cuts,targets);
                    require(len>=2 && len<=6 && !cuts[0] && std::is_sorted(cuts.begin(),cuts.begin()+len),"cuts");
                    for (U v:values) for (U x:{v,(v+bias)&mask}) {
                        const auto pos=std::upper_bound(cuts.begin(),cuts.begin()+len,x)-cuts.begin()-1;
                        const auto expected=accepts(n,(x-bias)&mask,y,sign) ? 0u : x!=bias ? 1u : 2u;
                        require(targets[pos]==expected,"translated split");
                    }
                }
            }
        }
    }
    std::array<guard_range::Interval,48> keys;
    std::array<guard_range::Split,48> branches;
    for (unsigned i=0;i<48;++i) {
        const U key=(i+238)&255;
        keys[i]={key,(key+1)&255,false};
        branches[i]={i,i+1,48,i==47 ? 49u : i+1};
    }
    std::array<U,98> cuts;
    std::array<unsigned,98> targets;
    const auto n=guard_range::partition(255,keys,48,branches,48,cuts,targets);
    require(n==4 && cuts[0]==0 && cuts[1]==30 && cuts[2]==128 && cuts[3]==238 &&
            !targets[0] && targets[1]==1 && targets[2]==1 && !targets[3],"wrapping equality chain");
    branches[0].no=0;
    require(!guard_range::partition(255,keys,48,branches,48,cuts,targets),"cyclic decision graph");
}

void input_equations() {
    using Use=InputSSA::Use;
    using Bank=InputSSA::Bank;
    struct Copies {
        Use canonical(Use use) const {return use;}
        unsigned origin(Use use) const {return 1u+use.bytes+256u*use.moved;}
        BraunSSA::Sources sources(Use use,unsigned &) const {
            if (use.before==2) return {{1,0}};
            if (use.before==1) return {{0}};
            return {{},true};
        }
        InputSSA::Copy operands(Use use,unsigned pos) const {
            if (use.before==2 && !pos) return {}; // conflicting write
            use.before=pos;
            return {use};
        }
    } copies;
    for (unsigned limit=1;limit<=3;++limit) {
        InputSSA ssa;
        const auto read=[&](Use use,unsigned work){return ssa.read(use,copies,work);};
        const Use closed{0,Bank::Register,4};
        require(read(closed,2)==1,"settled input");
        const Use copied{1,Bank::Register,4,15,true};
        require(read(copied,limit)==InputSSA::unknown,"incomplete copy");
        require(read(closed,1)==1,"old equation survived cancellation");
        require(read(copied,4)==272,"retry after interrupted copy");
        require(read({1,Bank::Register,4,255,true},4)==512,"independent byte masks");
        require(read({1,Bank::Register,4,15},4)==16,"moved evidence is part of the key");
        require(read({2,Bank::Register,4,3},16)==InputSSA::unknown,"unknown arm");
        require(read({1,Bank::Register,4,3},4)==4,"independent copy after unknown arm");
    }
}

void input_table_image(Image &image) {
    auto &pe=image.pe;
    pe.pe64=true; pe.machine=0x8664; pe.subsystem=3; pe.image_size=0x3000;
    pe.sections.push_back({".text",0x1000,160,0,160,0x60000020});
    pe.sections.push_back({".rdata",0x2000,16,160,16,0x40000040});
    pe.exception.rva=0x1080;
    pe.exception.size=12;
}

void input_table_rows(std::array<std::uint8_t,176> &bytes,unsigned start) {
    for (unsigned i=0;i<3;++i) {
        const std::uint32_t relative=start+8*i-0x1000;
        std::memcpy(bytes.data()+160+i*4,&relative,4);
    }
}

// An unsigned bound and the carry from BT restrict an index jointly.
// Each arm may establish a different subset before subtracting the bias.
void bit_selected_tables() {
    const auto check=[](bool expected,unsigned change=0,std::initializer_list<std::uint8_t> patch={},
                        unsigned bits=0x70,unsigned maximum=6,bool raw=false,bool live=true) {
        std::array<std::uint8_t,176> bytes{
            0x0f,0xb6,0xc2,0x83,0xf8,6,0x77,0x38,      // EAX = DL, JA exit
            0x41,0xb8,0x70,0,0,0,0x41,0x0f,0xa3,0xc0    // BT R8D,EAX
        };
        bytes[5]=static_cast<std::uint8_t>(maximum);
        bytes[10]=static_cast<std::uint8_t>(bits);
        std::fill(bytes.begin()+0x12,bytes.begin()+0x1e,0x90);
        const std::uint8_t dispatch[]{
            0x73,0x20,0x0f,0xb6,0xc8,0x83,0xc1,0xfc, // JNC exit, ECX = AL - 4
            0x4c,0x8d,0x15,0xd3,0x0f,0,0,0x49,0x63,4,0x8a,0x4c,1,0xd0,0xff,0xe0
        };
        std::ranges::copy(dispatch,bytes.begin()+0x1e);
        std::ranges::copy(patch,bytes.begin()+change);
        bytes[129]=bytes[133]=bytes[137]=0x10;
        bytes[132]=0x60;
        bytes[136]=0x90;
        bytes[144]=1;
        if (raw) {
            // No normalization. The original check already covers the
            // physical interval including the slot bypassed by BT.
            std::fill(bytes.begin()+0x20,bytes.begin()+0x26,0x90);
            bytes[0x30]=0x82; // index the table with RAX directly
        }
        bytes[0x40]=bytes[0x48]=bytes[0x50]=0xc3;
        input_table_rows(bytes,0x40);
        Image image{std::span<const std::uint8_t>(bytes)};
        input_table_image(image);
        FlowListing trial;
        if (raw) {
            const auto bound=switch_bound(image,0x1000,0x1060,0x102d,0x1034,0,10,{});
            require(bound && bound->maximum==maximum && bound->dense,"BT changed unadjusted table");
            return;
        }
        const auto run=[&](unsigned &work) {
            return close_input_tables(image,trial,0x1000,0x1060,UINT32_MAX,0,work);
        };
        unsigned work=4096;
        require(run(work)==expected,"BT index bounds");
        if (!expected) return;
        unsigned exact=4096-work,low=exact-1;
        require(!run(low) && !low && run(exact) && !exact,"BT index work");
        require(trial.switches.size()==1 && trial.switches.at(0x1034).targets==
                std::vector<std::uint32_t>{0x1040,0x1048,0x1050},"BT slot order");

        FlowSession session(image,dfa::GpuMode::Off);
        const auto page=session.table_cases({0x1000,0x1060},0x1034,2,1);
        require(page && page->scope=="switch; 3 slots" && page->lines.size()==2 &&
                page->lines[0].state_value==1 && page->lines[1].state_value==2 &&
                page->lines[0].text==(live ? "[1] ; al=0x5" : "[1]") &&
                page->lines[1].text==(live ? "[2] ; al=0x6" : "[2]"),"BT physical slot aliases");
    };
    check(true);
    check(true,0,{},6,2,true);
    check(true,0x23,{0x83,0xe9,4});                  // SUB ECX,4
    // The index is still AL - 4 at its definition, but AL changes before
    // the lookup. Keep the verified indices without a stale alias.
    check(true,0x1c,{0x73,0x22,0x0f,0xb6,0xc8,0x83,0xc1,0xfc,0xb0,1},0x70,6,false,false);
    check(true,0x1e,{0x72},0x0f);                    // JC exit
    check(true,14,{0x66,0x41,0x0f,0xa3,0xc0});       // modulo 16 is harmless
    check(true,0x12,{0x72,12,0x41,0xb8,0x20,0,0,0,0x41,0x0f,0xa3,0xc0},0x50);
    check(false,0x12,{0x72,12,0x41,0xb8,0x21,0,0,0,0x41,0x0f,0xa3,0xc0},0x50);
    check(false,6,{0x90,0x90});                      // e.g. DL=36 also selects bit 4
    check(false,14,{0x66,0x41,0x0f,0xa3,0xc0},0x70,22);
    check(false,0x1e,{0x75});                        // ZF does not witness CF
    check(false,0x12,{0xf9});                        // STC replaces CF
    check(false,0x12,{0xb0,0});                      // low index changed
    check(false,0x12,{0x0f,0xb6,0xc1});              // unrelated index
    check(false,0x12,{0x75,12});                     // edge around the carry test
    check(false,0,{},0x71);                          // index zero wraps AL - 4
    check(false,0,{},0xf0,7);                        // no verified fourth slot
}

// The caller restricts EDX, not RDX. Entry zero leaves before the
// decrement. One self-call passes n-1, a second one in case 2 passes 3.
// All three indexed edges must be checked before that bound can escape.
void input_tables() {
    const auto exercise=[](unsigned change=0,std::initializer_list<std::uint8_t> replacement={},
                           std::optional<bool> guarded={}) {
        std::array<std::uint8_t,176> bytes{
            0x53,0x48,0x83,0xec,0x20,0x85,0xd2,0x74,0x1b,0x89,0xd3,0xff,0xcb,
            0x89,0xda,0xe8,0xec,0xff,0xff,0xff,
            0x4c,0x8d,0x15,0xe5,0x0f,0,0,0x49,0x63,0x04,0x9a,0x4c,0x01,0xd0,0xff,0xe0,
            0x31,0xc0,0x48,0x83,0xc4,0x20,0x5b,0xc3,
            0x31,0xc9,0xeb,0xf6,0xcc,0xcc,0xcc,0xcc,
            0xba,3,0,0,0,0xe8,0xc2,0xff,0xff,0xff,0xeb,0xe6
        };
        // RUNTIME_FUNCTION and unwind for PUSH RBX / SUB RSP,32.
        bytes[129]=bytes[133]=bytes[137]=0x10;
        bytes[132]=0x40;
        bytes[136]=0x90;
        bytes[144]=bytes[150]=1;
        bytes[145]=bytes[148]=5;
        bytes[146]=2;
        bytes[149]=0x32;
        bytes[151]=0x30;
        if (guarded) {
            // A case re-enters MOV EAX,EAX at +1008 after the unsigned guard.
            // On the backedge RAX held the jump destination, not the selector.
            const std::uint8_t head[]{
                0x53,0x8b,1,0x83,0xf8,2,0x77,0x1c,0x89,0xc0,
                0x4c,0x8d,0x15,0xef,0x0f,0,0,0x49,0x63,4,0x82,0x4c,1,0xd0,0xff,0xe0
            };
            std::ranges::copy(head,bytes.begin());
            std::fill(bytes.begin()+0x26,bytes.begin()+0x2a,0x90);
            bytes[145]=bytes[146]=bytes[148]=1; // PUSH RBX only
            bytes[149]=0x30;
            bytes[150]=bytes[151]=0;
        }
        input_table_rows(bytes,0x24);
        std::ranges::copy(replacement,bytes.begin()+change);
        Image image{std::span<const std::uint8_t>(bytes)};
        input_table_image(image);
        FlowListing trial;
        const auto attempt=[&](unsigned gpr,unsigned high,unsigned credit,bool expected) {
            unsigned work=credit;
            const auto before=trial.ops.size();
            const auto ok=close_input_tables(image,trial,0x1000,0x1040,gpr,high,work);
            require(ok==expected && work<credit,"private entry table");
            if (!ok) require(trial.ops.size()==before,"failed attempt leaked a partial graph");
            else require(trial.switches.size()==1 && trial.switches.at(guarded?0x1018:0x1022).targets==
                         std::vector<std::uint32_t>{0x1024,0x102c,0x1034},"private slot order");
            return credit-work;
        };
        if (guarded) {
            attempt(UINT32_MAX,0,4096,*guarded);
            attempt(2,3,4096,*guarded);
            return;
        }
        if (change) {
            attempt(2,3,4096,false);
            return;
        }
        attempt(UINT32_MAX,3,4096,false);
        const auto cost=attempt(2,3,4096,true);
        attempt(1,3,4096,false);
        attempt(2,4,4096,false);
        attempt(UINT32_MAX,3,4096,false);
        attempt(2,3,cost-1,false);
        require(attempt(2,3,cost,true)==cost,"table work depends on query order");
    };
    exercise();
    exercise(6,{0xc9});                       // the zero check observes ECX
    exercise(9,{0x48,0x8d,0x5a,0xff});        // RBX=RDX-1 keeps unknown high bits
    exercise(0xe,{0xca});                     // self-call passes ECX
    exercise(0xf,{0xff,0xd0,0x90,0x90,0x90}); // unknown call target
    exercise(0x35,{4});                       // a recursive case exceeds the caller bound
    exercise(0x3a,{0xc3});                    // internal call bypasses the entry
    exercise(0x34,{0xbb,3,0,0,0,0xeb,0xe0});  // a case revisits the load with index 3
    exercise(0x34,{0x49,0x83,0xc2,4,0xeb,0xe1}); // a retry moves the table pointer
    exercise(168,{0x27});                      // overlapping physical destination
    exercise(0x34,{0xeb,0xd2},false);           // stale jump address in EAX
    exercise(0x34,{0xb8,3,0,0,0,0xeb,0xcd},false);
    exercise(0x34,{0xb8,2,0,0,0,0xeb,0xcd},true);
    exercise(0x34,{0x31,0xc0,0xeb,0xd0},true);
}

void case_slots() {
    std::pmr::monotonic_buffer_resource memory;
    FunctionCode code(&memory);
    auto &jump=code.ops[10].ins;
    jump={};
    jump.length=2;
    jump.mnemonic=ZYDIS_MNEMONIC_JMP;
    jump.meta.category=ZYDIS_CATEGORY_UNCOND_BR;
    auto &table=code.switches[10];
    table.targets={30,20,30};
    for (const auto ip:table.targets) {
        auto &row=code.ops[ip];
        ++row.incoming;
        row.ins={};
        row.ins.length=1;
        row.ins.mnemonic=ZYDIS_MNEMONIC_RET;
        row.ins.meta.category=ZYDIS_CATEGORY_RET;
    }
    const auto build=[&] {
        return code.cfg=std::make_shared<const FunctionCFG>(code,0);
    };
    require(build()->linked_tables(code) && !code.cfg->closed_target(code,10,1),
            "a destination list does not identify the physical selector");
    table.case_order=true;
    --code.ops[30].incoming;
    require(!build()->linked_tables(code) && !code.cfg->closed_target(code,10,2),"unlinked duplicate slot");
    ++code.ops[30].incoming;
    const auto cfg=build();
    require(cfg->linked_tables(code) && cfg->closed_target(code,10,0)==30 && cfg->closed_target(code,10,1)==20 &&
            cfg->closed_target(code,10,2)==30,"preserve physical selector order");
    require(cfg->table_slots(code,cfg->block_at(10),cfg->block_at(30))==2,"alias slot count");
    require(!cfg->closed_target(code,10,3) && !cfg->closed_target(code,10,1ull<<32) &&
            !cfg->closed_target(code,20,0),"caller must identify a real table slot");
    table.aliases={{20,1,1},{30,2,2}};
    require(build()->closed_target(code,10,2)==30 && !cfg->closed_target(code,10,2),
            "replaced graph cannot project cases");
    for (auto flag:{&SwitchTable::partial_paths,&SwitchTable::prefix,&SwitchTable::roots_only}) {
        table.*flag=true;
        require(!build()->closed_target(code,10,1),"incomplete table");
        table.*flag=false;
    }
    table.other_local={20};
    require(table.full_table() && !table.closed_cases() && !build()->closed_target(code,10,0),
            "local alternative prevents dispatch proof");
    table.other_local.clear();
    table.aliases.pop_back();
    require(!build()->closed_target(code,10,2) && !code.cfg->closed_target(code,10,1) &&
            !code.cfg->linked_tables(code),"a missing alias opens the table for every selector");
    table.aliases.clear();
    table.targets.push_back(40);
    require(!build()->closed_target(code,10,0),"one unavailable target opens the domain");
}

void partition() {
    FlowListing listing;
    listing.ops={{3,200,1,Flow::Call},{4,UINT32_MAX,1,Flow::Next},{5,UINT32_MAX,1,Flow::IndirectJump},
                 {6,UINT32_MAX,1,Flow::Stop},{7,UINT32_MAX,1,Flow::Stop},{8,UINT32_MAX,1,Flow::Stop}};
    listing.labels={6,7,8};
    auto &table=listing.switches[5];
    table.targets={8,6,8};
    table.other_local={7,6};
    const FunctionCFG ordinary(listing),refined(listing,{},std::nullopt,{},CFGPartition{3,{},true,true});
    require(ordinary.blocks.size()==4 && refined.blocks.size()==5,"call partition");
    require(ordinary.predecessors(ordinary.block_at(7)).empty(),"alternative counted as proven case");
    const auto jump=refined.block_at(5);
    std::vector<unsigned> order;
    refined.successors(jump,[&](auto dst){order.push_back(refined.instructions[refined.blocks[dst].first].ip);});
    require(order==std::vector<unsigned>{8,6,7},"first table witness");
    require(refined.table_counts==std::vector<unsigned>{2,1,0},"duplicate multiplicity");
    require(refined.acyclic_order(0).size()==5,"all aliases scheduled");
    FlowListing mixed;
    mixed.ops={{1,5,1,Flow::Conditional},{2,UINT32_MAX,1,Flow::IndirectJump},
               {3,5,1,Flow::Jump},{4,5,1,Flow::Conditional},{5,UINT32_MAX,1,Flow::Stop}};
    mixed.labels={2,3,4,5};
    mixed.switches[2].targets={5,3,4,5};
    const FunctionCFG joins(mixed);
    require(std::ranges::equal(joins.predecessors(joins.block_at(5)),std::array{
                joins.block_at(2),joins.block_at(1),joins.block_at(3),joins.block_at(4)}),
            "table before direct, identical fallthrough once");
    require(joins.predecessors(joins.block_at(1)).empty(),"entry predecessors");
}
}

int main() {
    try {
        compact_coordinates();
        tree_intervals();
        marked_sources();
        vector_definitions();
        transfer_arrivals();
        value_domains();
        arithmetic_states();
        integer_predicates();
        input_equations();
        projections();
        case_slots();
        input_tables();
        bit_selected_tables();
        partition();
        exceptions();
        micro_leases();
        abi_summary_costs<false>();
        abi_summary_costs<true>();
        abi_queue_boundaries();
        abi_state_lifetime();
        terminal_arguments();
        consumers();
        graphs();
    } catch (const std::exception &e) {
        std::fprintf(stderr,"%s\n",e.what());
        return 1;
    }
}
