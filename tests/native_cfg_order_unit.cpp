// Independent reachability oracle for the two CFG projections.
#include "native_function.hpp"
#include "native_function_cfg.hpp"
#include <array>
#include <stdexcept>

namespace {
using namespace dfa::native;
constexpr unsigned count=4;
using Graph=std::array<unsigned,count>;

void require(bool value,const char *what) {
    if (!value) throw std::runtime_error(what);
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

void graphs() {
    FlowListing listing;
    for (unsigned i=0;i<count;++i) {
        listing.ops.push_back({i,UINT32_MAX,1,Flow::IndirectJump});
        listing.labels.push_back(i);
    }
    Graph adjacency{};
    for (unsigned bits=0;bits<(1u<<(count*count));++bits) {
        for (unsigned i=0;i<count;++i) {
            adjacency[i]=(bits>>(i*count))&15;
            auto &targets=listing.jumps[i];
            targets.clear();
            for (unsigned j=0;j<count;++j) if (adjacency[i]&(1u<<j)) targets.push_back(j);
        }
        FunctionCFG cfg(listing);
        for (unsigned root=0;root<count;++root) {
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
}
}

int main() {
    partition();
    graphs();
}
