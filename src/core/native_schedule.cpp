#include "native_function.hpp"
#include "native_choices.hpp"
#include "native_dominance.hpp"
#include <algorithm>
#include <array>
#include <memory_resource>
#include <unordered_map>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using Form=RegionForm;
constexpr unsigned none=~0u;

// Reconstruct edges between whole display operations. A folded comparison,
// call or return is indivisible. This preserves the input and flag semantics
// already established by the decoder, even when a branch changes polarity.
enum class StepKind { Skip, Action, Stop, Jump, Test };
struct Step {
    StepKind kind=StepKind::Action;
    unsigned yes=none,no=none,block=none,incoming=0,compound=none;
    bool leader=false,shared=false,case_entry=false,redirected=false;
};
struct Block {
    unsigned first=0,end=0,tail=0,yes=none,no=none,ip=0;
    unsigned loop=none,forward=0,weight=0;
    unsigned table=none,parent=none;
    bool header=false,shared=false,case_entry=false;
    bool own_yes=false,own_no=false;
    std::span<unsigned> pred;
    std::vector<unsigned> joins,after;

    bool owns(unsigned u) const {
        return (u==yes && own_yes) || (u==no && own_no);
    }
};
struct Graph {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::span<const std::size_t> ids;
    std::vector<Step> steps;
    std::vector<Block> blocks;
    std::vector<unsigned> offsets,edges,parents,order;
    std::optional<ReverseDominators> dom;
    struct Compound { std::string expr[2]; bool saved=false; };
    std::vector<Compound> predicates;
    struct Dispatch {
        unsigned tail;
        std::vector<unsigned> targets;
        unsigned fallback=none;
    };
    std::vector<Dispatch> tables;

    Graph(const Image &source,const FunctionCode &fn,FunctionBody &output,
          std::span<const std::size_t> index,std::vector<Step> ops)
        : image(source),code(fn),body(output),ids(index),steps(std::move(ops)) {}

    std::size_t id(unsigned i) const { return ids.empty() ? i : ids[i]; }
    const BodyRow &row(unsigned i) const { return body.compact_at(id(i)); }

    bool parse() {
        struct Frame { unsigned open,pivot=none; };
        std::vector<Frame> stack;
        std::array<std::byte,2048> scratch;
        std::pmr::monotonic_buffer_resource storage(scratch.data(),scratch.size());
        std::pmr::unordered_map<std::uint32_t,unsigned> labels{&storage};
        for (unsigned i=0;i<steps.size();++i) {
            const auto &r=row(i);
            if (r.kind==Kind::Text && r.text.starts_with('L') && r.text.ends_with(':')) {
                if (!labels.emplace(r.rva,i).second) return false;
                steps[i].kind=StepKind::Skip;
            }
        }
        for (unsigned i=0;i<steps.size();++i) {
            auto &s=steps[i];
            s.yes=i+1;
            const auto &r=row(i);
            if (s.kind==StepKind::Skip) continue;
            if (r.kind==Kind::Text) {
                s.kind=StepKind::Skip;
                if (r.text=="do {") stack.push_back({i});
                else if (r.text=="} else {") {
                    if (stack.empty() || stack.back().pivot!=none) return false;
                    stack.back().pivot=i;
                } else if (r.text=="}") {
                    if (stack.empty()) return false;
                    const auto [open,pivot]=stack.back();
                    stack.pop_back();
                    if (steps[open].kind!=StepKind::Test) return false;
                    const auto loop=row(open).region==Form::While;
                    if (pivot!=none) {
                        if (loop) return false;
                        steps[pivot].yes=i+1;
                    }
                    steps[open].yes=(pivot==none ? i : pivot)+1;
                    if (loop) s.yes=open;
                } else if (r.text=="nop" || r.text.find(" NOPs, ")!=std::string::npos)
                    s.kind=StepKind::Action;
                else return false;
                continue;
            }
            if (r.kind==Kind::SwitchPage) {
                // The table may span many output pages. Only the last
                // page transfers control. There is no fallthrough.
                if (i+1<steps.size() && row(i+1).kind==Kind::SwitchPage && row(i+1).rva==r.rva) continue;
                const auto &jump=code.switches.at(r.rva);
                if (jump.possible() || jump.targets.empty()) return false;
                auto &table=tables.emplace_back();
                table.tail=i;
                jump.each_transfer([&](auto ip,unsigned) {
                    const auto found=labels.find(ip);
                    table.targets.push_back(found==labels.end() ? none : found->second);
                });
                if (jump.otherwise) {
                    const auto found=labels.find(*jump.otherwise);
                    // A separately decoded cold default stays an explicit
                    // external transfer at the original range check.
                    if (found!=labels.end()) table.fallback=found->second;
                    else if (code.ops.contains(*jump.otherwise)) return false;
                }
                s.kind=StepKind::Stop;
                s.yes=none;
                continue;
            }
            if (!r.op) return false;
            const auto &op=*r.op;
            if (r.conditional()) {
                if (r.has_action() || r.compact_exit() || op.inline_guard) continue;
                s.kind=StepKind::Test;
                s.no=i+1;
                if (r.region==Form::Latch || op.loop_latch) {
                    if (stack.empty() || stack.back().pivot!=none ||
                        row(stack.back().open).text!="do {") return false;
                    s.yes=stack.back().open+1;
                    stack.pop_back();
                    continue;
                }
                if (r.region==Form::If || r.region==Form::While || op.guard) {
                    stack.push_back({i});
                    continue;
                }
                if (r.region!=Form::None) return false;
                if (!op.destination) {
                    // The taken edge leaves this function. Keep the complete
                    // conditional transfer, including its external address.
                    s.kind=StepKind::Action;
                    s.no=none;
                    continue;
                }
            } else if (r.compact_exit() || op.no_return || r.kind==Kind::ReturnValue ||
                       r.kind==Kind::FloatReturn) {
                s.kind=StepKind::Stop;
                s.yes=none;
                continue;
            } else if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR && op.destination) {
                if (r.kind!=Kind::Statement || op.ins.mnemonic!=ZYDIS_MNEMONIC_JMP) return false;
                s.kind=StepKind::Jump;
            } else {
                if (op.ins.meta.category==ZYDIS_CATEGORY_COND_BR) return false;
                if (terminal_instruction(op.ins,image.pe.subsystem) ||
                    op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR) {
                    s.kind=StepKind::Stop;
                    s.yes=none;
                }
                continue;
            }
            if (!op.direct || r.compact_count!=1) return false;
            const auto it=labels.find(*op.direct);
            if (it==labels.end()) return false;
            s.yes=it->second;
        }
        return stack.empty();
    }

    // Group a decision tree only when all internal nodes are private
    // and the tree has precisely two exits. A switch target, a write
    // or another register ends the region without absorbing that step.
    void group_choices(unsigned root,std::optional<Graph> &original) {
        using Tree=IntegerChoices<48>;
        auto child=[&](unsigned v) {
            const auto &s=steps[v];
            return s.kind==StepKind::Test && s.incoming==1 && !s.case_entry && v!=root &&
                   s.yes!=s.no && s.compound==none && row(v).op->comparisons;
        };
        for (unsigned i=root;i<steps.size();++i) {
            auto &s=steps[i];
            if (s.kind!=StepKind::Test || !row(i).op->comparisons || (!child(s.yes) && !child(s.no))) continue;
            Tree tree;
            std::array<unsigned,Tree::first_exit> positions;
            unsigned exits[2]={none,none};
            auto visit=[&](auto &&self,unsigned v)->unsigned {
                const auto &t=steps[v];
                const auto id=tree.size;
                if (t.kind!=StepKind::Test || t.yes==t.no || t.compound!=none ||
                    (id && (v==root || v==i || t.incoming!=1 || t.case_entry)) ||
                    !tree.append(code,row(v))) {
                    if (!id) return none;
                    for (unsigned k=0;k<2;++k) {
                        if (exits[k]==none) exits[k]=v;
                        if (exits[k]==v) return Tree::first_exit+k;
                    }
                    return none;
                }
                positions[id]=v;
                auto &node=tree.nodes[id];
                node.yes=self(self,t.yes);
                if (node.yes==none) return none;
                node.no=self(self,t.no);
                return node.no==none ? none : id;
            };
            Compound pair;
            if (visit(visit,i)!=0 || tree.size<2 || exits[1]==none) continue;
            if (!tree.render(pair.expr)) {
                // A long sparse list can exceed the expression budget. A
                // linear chain with one shared taken edge also has exactly
                // two exits at every cut. Keep the remainder as fallthrough.
                const auto chain=[&] {
                    for (unsigned j=0;j<tree.size;++j) {
                        const auto &node=tree.nodes[j];
                        const auto next=j+1==tree.size ? Tree::first_exit+1 : j+1;
                        if (node.yes!=Tree::first_exit || node.no!=next) return false;
                    }
                    return true;
                };
                if (!chain()) continue;
                while (tree.size>=4) {
                    tree.size/=2;
                    auto &tail=tree.nodes[tree.size-1];
                    tree.count=tail.end;
                    tail.no=Tree::first_exit+1;
                    if (!tree.render(pair.expr)) continue;
                    exits[1]=positions[tree.size];
                    break;
                }
                if (pair.expr[1].empty()) continue;
            }
            if (!original) original.emplace(*this);
            for (unsigned j=0;j<tree.size;++j) {
                auto &v=steps[positions[j]];
                --steps[v.yes].incoming;
                --steps[v.no].incoming;
                s.redirected|=v.redirected;
                if (j) v.kind=StepKind::Skip;
            }
            s.yes=exits[0];
            s.no=exits[1];
            ++steps[s.yes].incoming;
            ++steps[s.no].incoming;
            s.compound=static_cast<unsigned>(predicates.size());
            predicates.push_back(std::move(pair));
        }
    }

    // Try simple truth/equality checks first. More complex tests can
    // absorb a comparison that would have helped another branch, so the
    // planner also measures the layout without these assignments.
    bool defer_input(const BodyRow &input,const BodyRow &test) const {
        const auto &op=*input.op;
        if (op.ins.mnemonic==ZYDIS_MNEMONIC_CALL) return false;
        if (test.kind!=Kind::Condition || !test.op->comparisons) return true;
        const auto cmp=code.ops.find(test.rva);
        if (cmp==code.ops.end()) return true;
        const auto &read=cmp->second;
        const auto branch=std::next(cmp);
        if (branch==code.ops.end() || (branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JZ &&
                                       branch->second.ins.mnemonic!=ZYDIS_MNEMONIC_JNZ) ||
            read.ins.operand_count_visible!=2 || op.ins.operand_count_visible!=2 ||
            read.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || op.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
            read.ops[0].reg.value!=op.ops[0].reg.value) return true;
        return read.ins.mnemonic!=ZYDIS_MNEMONIC_CMP && (read.ins.mnemonic!=ZYDIS_MNEMONIC_TEST ||
            read.ops[1].type!=ZYDIS_OPERAND_TYPE_REGISTER || read.ops[0].reg.value!=read.ops[1].reg.value);
    }

    // Collapse A -> B only if B is private and the other edge of A is
    // also an exit of B. Either edge can lead to B, in any address order.
    void combine(unsigned root,std::optional<Graph> &without_loads) {
        struct State { unsigned parent=none,terms=1; bool conjunction=false; };
        std::vector<State> state(steps.size());
        std::vector<unsigned> work,loads;
        work.reserve(steps.size()/3+1);
        for (auto i=static_cast<unsigned>(steps.size());i>root;) {
            --i;
            const auto &s=steps[i];
            if (s.kind!=StepKind::Test || s.yes==s.no) continue;
            // Read parent only for a node with exactly one incoming edge.
            state[s.yes].parent=state[s.no].parent=i;
            state[i].terms=std::max(1u,unsigned(row(i).op->comparisons));
            work.push_back(i);
        }
        auto saved=[&](unsigned i) {
            const auto p=steps[i].compound;
            return p==none ? row(i).saved_input : predicates[p].saved;
        };
        // Render both senses with the decoder's own comparisons (including
        // unordered FP). Negating a compound exchanges AND and OR.
        auto term=[&](unsigned i,bool take,bool conjunction,const BodyRow *input) {
            const auto p=steps[i].compound;
            auto text=p==none ? branch_expression(image,code,row(i),take,input) : predicates[p].expr[take];
            const bool inner_and=take ? state[i].conjunction : !state[i].conjunction;
            if (p==none ? text.find(conjunction ? " || " : " && ")!=text.npos : inner_and!=conjunction)
                return "("+text+")";
            return text;
        };
        // Combine direct predicates first. A lazy assignment can remove
        // an extra guard, but sometimes forces another branch elsewhere.
        // Keep the initial layout only on a successful load projection.
        bool project=false;
        while (!work.empty() || !loads.empty()) {
            if (work.empty()) {
                project=true;
                work.swap(loads);
            }
            const auto i=work.back();
            work.pop_back();
            auto &a=steps[i];
            if (a.kind!=StepKind::Test) continue;
            for (bool via_yes:{false,true}) {
                const auto entry=via_yes ? a.yes : a.no;
                const auto common=via_yes ? a.no : a.yes;
                // The function entry also has an implicit incoming edge.
                if (entry==root || entry==i || steps[entry].case_entry || steps[entry].incoming!=1) continue;
                auto j=entry;
                const BodyRow *input=nullptr;
                if (steps[j].kind==StepKind::Action) {
                    const auto &r=row(j);
                    if (!r.op || r.compact_count!=1 ||
                        steps[j].yes!=j+1) continue;
                    input=&r;
                    ++j;
                    // Require a unique read at the start of the original test.
                    if (j==root || j==i || steps[j].case_entry || steps[j].incoming!=1 || steps[j].compound!=none) continue;
                }
                auto &b=steps[j];
                if (b.kind!=StepKind::Test || b.yes==b.no || (b.yes!=common && b.no!=common) ||
                    state[i].terms+state[j].terms>8) continue;
                if (!project && input && defer_input(*input,row(j))) {
                    loads.push_back(i);
                    continue;
                }
                const bool common_yes=b.yes==common;
                Compound pair;
                pair.saved=saved(i) || saved(j) || (input && input->saved_input);
                for (bool take:{false,true}) {
                    // AND selects B's distinct exit. OR selects the shared
                    // exit. In either case A stays first and B stays lazy.
                    const bool conjunction=take==via_yes;
                    auto right=term(j,common_yes!=conjunction,conjunction,input);
                    if (right.empty()) break;
                    auto left=term(i,take,conjunction,nullptr);
                    if (left.empty() || left.size()+4+right.size()>120) break;
                    pair.expr[take]=left+(conjunction ? " && " : " || ")+right;
                }
                if (pair.expr[1].empty()) continue;
                if (project && !without_loads) without_loads.emplace(*this);
                if (a.compound==none) {
                    a.compound=static_cast<unsigned>(predicates.size());
                    predicates.push_back(std::move(pair));
                } else predicates[a.compound]=std::move(pair);
                state[i].conjunction=via_yes;
                state[i].terms+=state[j].terms;
                (via_yes ? a.yes : a.no)=common_yes ? b.no : b.yes;
                a.redirected|=b.redirected;
                b.kind=StepKind::Skip;
                if (input) steps[entry].kind=StepKind::Skip;
                // The shared exit loses one edge and can itself become
                // private. Only A and its sole predecessor need another try.
                --steps[common].incoming;
                state[a.yes].parent=state[a.no].parent=i;
                if (i!=root && a.incoming==1 && state[i].parent!=none) work.push_back(state[i].parent);
                work.push_back(i);
                break;
            }
        }
    }

    // Optimizers often duplicate a last comparison instead of jumping
    // into a shared tail. Only factor exactly equal operations with the
    // same pair of successors. A different read address, flag dependence
    // or interpretation of a register keeps the copies separate.
    bool same_op(std::uint32_t a,const FunctionOp &x,std::uint32_t b,const FunctionOp &y,bool *extended) const {
        if (x.names || y.names || x.object_inputs!=y.object_inputs || x.ins.length!=y.ins.length) return false;
        const auto left=image.at(a,true),right=image.at(b,true);
        const auto length=x.ins.length;
        if (left.size()<length || right.size()<length) return false;
        if (!(x.ins.attributes&ZYDIS_ATTRIB_IS_RELATIVE))
            return std::equal(left.begin(),left.begin()+length,right.begin());
        // A load of the same constant can have different displacements
        // at the two sites. Compare the resolved address and all other bytes.
        const auto &d=x.ins.raw.disp,&e=y.ins.raw.disp;
        const auto rip=[](const FunctionOp &op) {
            if (op.ins.operand_count_visible!=2) return false;
            for (unsigned i=0;i<2;++i)
                if (op.ops[i].type==ZYDIS_OPERAND_TYPE_MEMORY &&
                    op.ops[i].mem.base==ZYDIS_REGISTER_RIP) return true;
            return false;
        };
        if (!extended || d.size!=32 || e.size!=32 || d.offset!=e.offset || d.offset+4>length ||
            std::int64_t(a)+d.value!=std::int64_t(b)+e.value || !rip(x) || !rip(y)) return false;
        if (!std::equal(left.begin(),left.begin()+d.offset,right.begin()) ||
            !std::equal(left.begin()+d.offset+4,left.begin()+length,right.begin()+d.offset+4)) return false;
        *extended=true;
        return true;
    }

    bool same_test(unsigned i,unsigned j,bool separate,bool *extended) const {
        const auto &a=row(i),&b=row(j);
        if (a.saved_input!=b.saved_input || a.kind!=b.kind || a.count!=b.count ||
            a.compact_count!=1 || b.compact_count!=1) return false;
        auto left=code.ops.find(a.rva),right=code.ops.find(b.rva);
        const auto end=code.ops.end();
        if (left==end || right==end || b.op->comparisons!=a.op->comparisons) return false;
        if (separate) {
            // A live flag may leave the CMP visible before its Jcc. It
            // must move with the test, with no incoming edge in between.
            const auto private_cmp=[&](unsigned k,auto op) {
                if (op==code.ops.begin() || steps[k].incoming!=1 || steps[k-1].case_entry ||
                    steps[k-1].kind!=StepKind::Action || steps[k-1].yes!=k) return false;
                const auto &cmp=row(k-1);
                return !cmp.saved_input && cmp.op==&std::prev(op)->second &&
                       cmp.rva==std::prev(op)->first && cmp.compact_count==1 && cmp.count==1 &&
                       (cmp.kind==Kind::ShortAssembly || cmp.kind==Kind::Assembly);
            };
            if (!private_cmp(i,left) || !private_cmp(j,right) || row(i-1).kind!=row(j-1).kind) return false;
            --left;
            --right;
        } else if (a.kind==Kind::LoadedCondition) {
            if (!same_op(left->first,left->second,right->first,right->second,extended)) return false;
            ++left;
            ++right;
        }
        if (left==end || right==end || (left->second.ins.mnemonic!=ZYDIS_MNEMONIC_CMP &&
            left->second.ins.mnemonic!=ZYDIS_MNEMONIC_TEST) ||
            !same_op(left->first,left->second,right->first,right->second,extended)) return false;
        ++left;
        ++right;
        if (left==end || right==end || &left->second!=a.op || &right->second!=b.op) return false;
        const bool straight=steps[i].yes==steps[j].yes;
        return branch_expression(image,code,a,true,nullptr)==branch_expression(image,code,b,straight,nullptr) &&
               branch_expression(image,code,a,false,nullptr)==branch_expression(image,code,b,!straight,nullptr);
    }

    Graph *share_tests(unsigned root,std::optional<Graph> &original,bool extend) {
        bool expanded=false;
        const auto n=static_cast<unsigned>(steps.size());
        // Each candidate needs two already shared successors. Use the
        // lower index as a bucket and verify both targets before merging.
        std::vector<unsigned> matches(n,none),live;
        for (auto i=root+1;i<n;++i) {
            auto &test=steps[i];
            if (test.kind!=StepKind::Test || test.case_entry || test.no==test.yes || test.yes==i || test.no==i ||
                steps[test.yes].incoming<2 || steps[test.no].incoming<2) continue;
            const auto &r=row(i);
            const bool separate=!r.op->comparisons;
            if ((r.kind!=Kind::Condition && r.kind!=Kind::LoadedCondition && r.kind!=Kind::ShortAssembly) ||
                r.op->comparisons>1 || r.op->compare_back || r.op->pair!=FunctionOp::Single ||
                r.op->tests_result || (separate && (!extend || i<=root+1))) continue;
            if (separate && live.empty()) live.resize(n,none);
            auto &slot=(separate ? live : matches)[std::min(test.no,test.yes)];
            const unsigned j=slot;
            bool used=false;
            auto *extended=extend ? &used : nullptr;
            if (j==none || std::max(test.no,test.yes)!=std::max(steps[j].no,steps[j].yes) ||
                !same_test(i,j,separate,extended)) { slot=i; continue; }
            if (!original) original.emplace(*this);
            expanded|=separate;
            auto a=i,b=j;
            while (true) {
                auto &x=steps[a];
                auto &y=steps[b];
                y.shared=true;
                x.kind=StepKind::Skip;
                x.yes=b;
                x.no=none;
                if (separate && a==i) {
                    --a;
                    --b;
                    continue;
                }
                if (x.incoming!=1 || y.incoming!=1 || b<=root+1 || i-a>=3+unsigned(separate)) break;
                const auto &before=steps[a-1],&other=steps[b-1];
                if (before.kind!=StepKind::Action || other.kind!=StepKind::Action ||
                    before.case_entry || other.case_entry ||
                    before.yes!=a || other.yes!=b) break;
                // Include a short run of private register copies only.
                // An independently targeted test must never acquire a load.
                const auto &l=row(a-1),&r=row(b-1);
                if (l.kind!=Kind::Statement || r.kind!=Kind::Statement || l.saved_input!=r.saved_input ||
                    l.compact_count!=1 || r.compact_count!=1 || l.count!=1 || r.count!=1 ||
                    l.op->ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER || !same_op(l.rva,*l.op,r.rva,*r.op,extended)) break;
                const auto m=l.op->ins.mnemonic;
                if (m!=ZYDIS_MNEMONIC_MOV) {
                    if (!extend || (m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVZX &&
                        m!=ZYDIS_MNEMONIC_MOVSX && m!=ZYDIS_MNEMONIC_MOVSXD)) break;
                    expanded=true;
                }
                --a;
                --b;
            }
            steps[b].leader=true;
            expanded|=used;
        }
        // A candidate can match the address but fail a later comparison.
        // Only a committed merge creates an alternative graph.
        if (!original) return nullptr;
        redirect_shared();
        return expanded ? &*original : nullptr;
    }

    // Optimizers duplicate the last assignment of otherwise different
    // arms. When both reach the same continuation, share the operation
    // once. A private unconditional jump can be part of the suffix.
    void share_ends(unsigned root,std::optional<Graph> &original) {
        std::vector<unsigned> slots;
        for (unsigned i=root+1;i<steps.size();++i) {
            auto &s=steps[i];
            if (s.kind!=StepKind::Action || s.case_entry || s.shared || s.incoming!=1 || s.redirected) continue;
            const auto &r=row(i);
            if (r.kind!=Kind::Statement || r.compact_label || r.compact_count!=1 || r.count!=1 ||
                r.compact_exit() || r.op->incoming || r.op->ins.operand_count_visible!=2) continue;
            const auto &op=*r.op;
            const auto m=op.ins.mnemonic;
            if (m!=ZYDIS_MNEMONIC_MOV && m!=ZYDIS_MNEMONIC_LEA && m!=ZYDIS_MNEMONIC_MOVSX &&
                m!=ZYDIS_MNEMONIC_MOVZX && m!=ZYDIS_MNEMONIC_MOVSXD &&
                m!=ZYDIS_MNEMONIC_XOR && m!=ZYDIS_MNEMONIC_SUB) continue;
            auto dst=s.yes;
            auto &out=steps[dst];
            const bool skip=out.kind==StepKind::Jump && dst!=root && out.incoming==1 &&
                            !out.case_entry && !out.shared && !out.redirected && !row(dst).op->incoming;
            if (skip) dst=out.yes;
            if (dst==i || steps[dst].incoming<2 || steps[dst].kind==StepKind::Skip) continue;
            if (slots.empty()) slots.resize(steps.size(),none);
            auto &slot=slots[dst];
            bool extended=false;
            if (slot==none || slot==dst || r.saved_input!=row(slot).saved_input ||
                op.live_flags_after!=row(slot).op->live_flags_after ||
                !same_op(r.rva,op,row(slot).rva,*row(slot).op,&extended)) {
                slot=i;
                continue;
            }
            if (!original) original.emplace(*this);
            steps[slot].leader=steps[slot].shared=true;
            s.kind=StepKind::Skip;
            s.yes=slot;
            if (skip) out.kind=StepKind::Skip;
        }
        if (original) redirect_shared();
    }

    void redirect_shared() {
        for (auto &s:steps) s.incoming=0;
        for (const auto &tab:tables)
            for (auto v:tab.targets) ++steps[v].incoming;
        for (auto &s:steps) {
            if (s.kind==StepKind::Skip || s.kind==StepKind::Stop) continue;
            auto redirect=[&](unsigned &to) {
                if (steps[to].kind==StepKind::Skip) {
                    to=steps[to].yes;
                    s.redirected=true;
                }
                ++steps[to].incoming;
            };
            redirect(s.yes);
            if (s.no!=none) redirect(s.no);
        }
    }

    unsigned link() {
        // Bypass punctuation once. A closing brace can be a loop back edge,
        // or it can skip the other arm of an if/else.
        auto resolve=[&](unsigned i) {
            unsigned k=i;
            while (k<steps.size() && steps[k].kind==StepKind::Skip) k=steps[k].yes;
            if (k>=steps.size()) return none;
            while (i!=k) {
                const auto next=steps[i].yes;
                steps[i].yes=k;
                i=next;
            }
            return k;
        };
        const auto root=resolve(0);
        if (root==none) return none;
        steps[root].leader=true;
        for (unsigned i=0;i<steps.size();++i) {
            auto &s=steps[i];
            if (s.kind==StepKind::Skip || s.kind==StepKind::Stop) continue;
            s.yes=resolve(s.yes);
            if (s.yes==none) return none;
            ++steps[s.yes].incoming;
            if (s.kind!=StepKind::Action || s.yes!=i+1) steps[s.yes].leader=true;
            if (s.kind==StepKind::Test) {
                s.no=resolve(s.no);
                if (s.no==none) return none;
                ++steps[s.no].incoming;
                steps[s.no].leader=true;
            }
        }
        // Every case is an independent entry, even when many selectors
        // share it. The default is reached by the preceding range check.
        auto anchor=[&](unsigned label) {
            if (label==none) return none;
            const auto dest=resolve(label);
            if (dest==none || row(dest).rva!=row(label).rva) return none;
            steps[dest].leader=steps[dest].case_entry=true;
            return dest;
        };
        for (auto &table:tables) {
            for (auto &index:table.targets) {
                index=anchor(index);
                if (index==none) return none;
                ++steps[index].incoming;
            }
            if (table.fallback!=none && anchor(table.fallback)==none) return none;
        }
        // A Jcc followed by a private JMP is a two-way choice, not a
        // separate statement in the second arm. Do not bypass labels.
        for (unsigned i=root;i+1<steps.size();++i) {
            auto &s=steps[i],&next=steps[i+1];
            if (s.kind==StepKind::Test && s.no==i+1 && next.kind==StepKind::Jump &&
                next.incoming==1 && !row(i+1).op->incoming && next.yes!=s.yes) {
                s.no=next.yes;
                next.kind=StepKind::Skip;
            }
        }
        return root;
    }

    bool partition(unsigned root) {
        const auto count=std::count_if(steps.begin(),steps.end(),[](const Step &s){
            return s.leader && s.kind!=StepKind::Skip;
        });
        blocks.reserve(count);
        for (unsigned i=root;i<steps.size();) {
            if (steps[i].kind==StepKind::Skip) {++i;continue;}
            if (!steps[i].leader) return false;
            steps[i].block=static_cast<unsigned>(blocks.size());
            auto &b=blocks.emplace_back();
            b.first=i;
            b.shared=steps[i].shared;
            b.case_entry=steps[i].case_entry;
            b.ip=row(i).rva;
            while (steps[i].kind==StepKind::Action && steps[i].yes==i+1 && !steps[i+1].leader) ++i;
            b.tail=i;
            b.end=i+(steps[i].kind==StepKind::Action || steps[i].kind==StepKind::Stop);
            ++i;
        }
        // Store both directions densely. The transpose also supplies
        // predecessor lists to dominance, loop recovery and scheduling.
        offsets.reserve(blocks.size()+1);
        edges.reserve(2*blocks.size());
        unsigned table=0;
        for (unsigned i=0;i<blocks.size();++i) {
            offsets.push_back(static_cast<unsigned>(edges.size()));
            auto &b=blocks[i];
            if (table<tables.size() && b.tail==tables[table].tail) {
                b.table=table++;
                for (auto &dest:tables[b.table].targets) {
                    dest=steps[dest].block;
                    if (dest==none) return false;
                }
                const auto &targets=tables[b.table].targets;
                edges.insert(edges.end(),targets.rbegin(),targets.rend());
            }
            const auto &tail=steps[b.tail];
            auto connect=[&](unsigned to,unsigned &dest) {
                if (to==none) return true;
                dest=steps[to].block;
                if (dest==none) return false;
                edges.push_back(dest);
                return true;
            };
            if (!connect(tail.yes,b.yes) || !connect(tail.no,b.no)) return false;
        }
        offsets.push_back(static_cast<unsigned>(edges.size()));
        parents.resize(edges.size());
        unsigned used=0;
        for (auto &b:blocks) {
            const auto count=steps[b.first].incoming;
            if (count>parents.size()-used) return false;
            b.pred=std::span(parents).subspan(used,count);
            used+=count;
        }
        if (used!=edges.size()) return false;
        for (unsigned i=0;i<blocks.size();++i) {
            for (auto e=offsets[i];e<offsets[i+1];++e) {
                auto &b=blocks[edges[e]];
                if (b.forward>=b.pred.size()) return false;
                b.pred[b.forward++]=i;
            }
        }
        for (unsigned i=0;i<steps.size();++i) {
            if (steps[i].kind!=StepKind::Skip || !row(i).text.starts_with('L')) continue;
            // Every live label was resolved and path-compressed above.
            // A private label consumed with its test must not rename an exit.
            const auto target=steps[i].yes;
            if (target>=steps.size()) return false;
            if (steps[target].kind==StepKind::Skip) continue;
            if (steps[target].block==none) return false;
            blocks[steps[target].block].ip=row(i).rva;
        }
        return table==tables.size() && !blocks.empty();
    }

    // Separate the two private arms once. All layout candidates then
    // see just the shared continuations in their lexical order.
    void attach(unsigned v,unsigned p,bool after) {
        auto &b=blocks[p];
        blocks[v].parent=p;
        if (after) b.after.push_back(v);
        else if (b.yes==v && blocks[v].forward==1) b.own_yes=true;
        else if (b.no==v && blocks[v].forward==1) b.own_no=true;
        else b.joins.push_back(v);
    }

    // This is a description of the one physical return, not a call.
    // Keep its original operations and only redirect edges to its start.
    unsigned epilogue=none,after_prologue=0;
    std::string on_ret;
    void find_epilogue() {
        if (!tables.empty() || image.sysv_abi() || !code.bound || code.inferred) return;
        for (unsigned v=1;v<blocks.size();++v) {
            const auto &b=blocks[v];
            if (b.yes!=none || b.pred.size()<3 || b.first>=b.tail || b.tail-b.first>6 ||
                b.ip!=row(b.first).rva || b.case_entry) continue;
            const auto &ret=row(b.tail);
            if (ret.kind!=Kind::Statement || ret.compact_exit() || !ret.op ||
                ret.op->ins.mnemonic!=ZYDIS_MNEMONIC_RET) continue;
            const auto resume=shared_epilogue(image,code,b.ip,ret.rva);
            if (!resume) return;
            // Check the displayed rows as well as the decoded instructions.
            // Require every operation to still be visible in this view.
            auto op=code.ops.find(b.ip);
            std::string text="before ret { ";
            for (auto j=b.first;j<b.tail;++j) {
                const auto &r=row(j);
                if (op==code.ops.end() || r.op!=&op->second || r.rva!=op->first ||
                    r.compact_exit() || r.saved_input ||
                    (r.kind!=Kind::Stack && r.kind!=Kind::Vector && r.kind!=Kind::Statement)) return;
                const auto count=r.kind==Kind::Stack ? r.count : r.compact_count;
                for (unsigned n=0;n<count;++n) {
                    if (op==code.ops.end()) return;
                    ++op;
                }
                if (j!=b.first) text+="; ";
                text+=compact_operation(image,code,body,r);
            }
            if (op==code.ops.end() || op->first!=ret.rva || text.size()>158) return;
            epilogue=v;
            after_prologue=*resume;
            on_ret=std::move(text)+" }";
            return;
        }
    }

    // Use the same dominator engine as the path queries, here on forward
    // edges from the function entry. Cross edges in an irreducible cycle
    // remain explicit. Only dominated back edges define structured loops.
    bool organize() {
        const auto size=static_cast<unsigned>(blocks.size());
        order.reserve(size);
        dom.emplace(0,offsets,edges,[&](unsigned v,auto add){
            for (auto u:blocks[v].pred) add(u);
        },&order);
        if (order.size()!=size) return false;
        std::reverse(order.begin(),order.end());
        std::vector<unsigned> stack;
        // Visit outer headers first. The predecessor closure of all latches
        // defines one natural loop. Each node remembers only its nearest loop.
        unsigned budget=32*size;
        for (auto v:order) {
            auto &b=blocks[v];
            for (auto u:b.pred) {
                if (!dom->dominates(v,u)) continue;
                --b.forward;
                b.header=true;
                stack.push_back(u);
            }
            while (!stack.empty()) {
                const auto u=stack.back();
                stack.pop_back();
                if (u==v || blocks[u].loop==v) continue;
                if (!budget-- || blocks[u].loop!=b.loop) return false;
                blocks[u].loop=v;
                for (auto p:blocks[u].pred) stack.push_back(p);
            }
        }
        // A loop exit can be dominated by a test deep inside the loop.
        // Schedule its continuation after the outermost loop it leaves.
        for (auto v:order) {
            if (!v) continue;
            auto p=dom->immediate(v);
            const auto loop=blocks[v].loop;
            while (p!=loop && blocks[p].loop!=loop) {
                if (!budget-- || blocks[p].loop==none) return false;
                p=blocks[p].loop;
            }
            attach(v,p,blocks[p].header && p!=loop);
        }
        measure();
        return true;
    }

    // Reverse the successor preference without rebuilding the graph.
    // Natural loops, dominators and subtree weights are order independent.
    // Only a different order of continuations can change the rendering.
    bool reorder() {
        if (std::none_of(blocks.begin(),blocks.end(),[](const Block &b) {
                return b.joins.size()>1 || !b.after.empty();
            })) return false;
        const auto n=static_cast<unsigned>(blocks.size());
        auto cursor=offsets;
        std::vector<unsigned> stack,rank(n,none);
        stack.reserve(n);
        stack.push_back(0);
        rank[0]=0;
        auto last=n;
        while (!stack.empty()) {
            const auto v=stack.back();
            auto &end=cursor[v+1];
            if (end==offsets[v]) {
                rank[v]=--last;
                order[last]=v;
                stack.pop_back();
            } else {
                const auto u=edges[--end];
                if (rank[u]!=none) continue;
                rank[u]=0;
                stack.push_back(u);
            }
        }
        bool changed=false;
        auto before=[&](unsigned a,unsigned b) {return rank[a]<rank[b];};
        auto arrange=[&](std::vector<unsigned> &list) {
            if (list.size()<2 || std::is_sorted(list.begin(),list.end(),before)) return;
            std::sort(list.begin(),list.end(),before);
            changed=true;
        };
        for (auto &b:blocks) {
            arrange(b.after);
            arrange(b.joins);
        }
        return changed;
    }

    void measure() {
        for (auto it=order.rbegin();it!=order.rend();++it) {
            auto &b=blocks[*it];
            b.weight=b.tail-b.first+1;
            if (b.own_yes) b.weight+=blocks[b.yes].weight;
            if (b.own_no) b.weight+=blocks[b.no].weight;
            for (auto v:b.joins) b.weight+=blocks[v].weight;
            for (auto v:b.after) b.weight+=blocks[v].weight;
        }
    }

    // In the first layout every path leaving a natural loop appears
    // after it. Try a second layout where only the shared continuation
    // and the code following it stay there. A private exit can instead
    // sit under the test that owns it and end in break or return.
    bool local_exits() {
        if (std::none_of(blocks.begin(),blocks.end(),[](const Block &b){return !b.after.empty();}))
            return false;
        std::vector<unsigned> outside(blocks.size(),none);
        bool changed=false;
        for (auto v:order) {
            const auto &b=blocks[v];
            if (b.after.empty()) continue;
            unsigned main=none,score=0;
            for (auto u:b.after) {
                const auto &c=blocks[u];
                // Prefer a pre-test or a join shared by several exit paths.
                // Keep a substantial tail outside even with a single entry.
                const bool pretest=b.first==b.end && (b.yes==u || b.no==u);
                const auto price=pretest ? 64u : 32*(std::max(c.forward,1u)-1)+std::min(32u,c.weight/12);
                if (price>score) { score=price; main=u; }
            }
            bool keep=false;
            for (auto u:b.after) {
                keep|=u==main;
                if (keep) outside[u]=v;
                else changed=true;
            }
        }
        if (!changed) return false;
        // Dominators precede their children. Recompute lexical loop
        // membership including any tail moved into a surrounding loop.
        for (auto v:order) {
            auto &b=blocks[v];
            b.joins.clear();
            b.own_yes=b.own_no=false;
            b.after.clear();
            if (!v) continue;
            if (outside[v]!=none) {
                attach(v,outside[v],true);
                b.loop=blocks[outside[v]].loop;
            } else {
                const auto p=dom->immediate(v);
                attach(v,p,false);
                b.loop=blocks[p].header ? p : blocks[p].loop;
            }
        }
        measure();
        return true;
    }

    // Competing continuations live in a common dominator's scope.
    // A fallthrough to a block is more valuable when several paths in
    // the previous subtree can use it. Only reorder unrelated subtrees.
    bool prioritize() {
        using U=unsigned;
        constexpr U limit=9;
        U budget=32*static_cast<U>(blocks.size());
        U work=8192+256*static_cast<U>(blocks.size());
        std::vector<U> index;
        auto plan=[&](U parent,std::vector<U> &list) {
            const auto n=static_cast<U>(list.size());
            if (n<2 || n>limit) return false;
            if (index.empty()) index.resize(blocks.size());
            U node[limit+1]{};
            for (U i=1;i<=n;++i) {
                node[i]=list[i-1];
                index[node[i]]=i;
            }
            U need[limit+1]{},weight[limit+1][limit+1]{};
            for (U i=1;i<=n;++i) {
                for (auto from:blocks[node[i]].pred) {
                    if (!budget) return false;
                    --budget;
                    U v=from;
                    while (v!=parent && blocks[v].parent!=parent) {
                        if (!budget || blocks[v].parent==none) return false;
                        --budget;
                        v=blocks[v].parent;
                    }
                    const U j=v==parent || index[v]>n || node[index[v]]!=v ? 0u : index[v];
                    // Keep the existing order in a cycle with multiple entries.
                    if (j>i) return false;
                    if (j==i) continue;
                    if (j) need[i]|=1u<<(j-1);
                    if (blocks[from].table==none) weight[j][i]+=blocks[from].no==none ? 5 : 4;
                }
            }
            bool forced=true;
            for (U i=2;i<=n;++i) forced&=weight[i-1][i]!=0;
            if (forced) return false;
            struct State { U gain,prev; };
            const U all=(1u<<n)-1;
            const auto effort=(all+1)*(n+1)*n;
            if (effort>work) return false;
            work-=effort;
            std::vector<State> paths((all+1)*(n+1));
            auto at=[&](U set,U last)->State & { return paths[set*(n+1)+last]; };
            at(0,0)={1,0};
            for (U used=0;used<all;++used) {
                for (U i=0;i<=n;++i) {
                    const auto score=at(used,i).gain;
                    if (!score) continue;
                    for (U j=1;j<=n;++j) {
                        const U bit=1u<<(j-1);
                        if ((used&bit) || (need[j]&~used)) continue;
                        auto &next=at(used|bit,j);
                        if (score+weight[i][j]>next.gain) next={score+weight[i][j],i};
                    }
                }
            }
            U v=n,score=1;
            for (U i=1;i<=n;++i) {
                if (at(all,i).gain>at(all,v).gain) v=i;
                score+=weight[i-1][i];
            }
            if (score>=at(all,v).gain) return false;
            U set=all;
            for (U i=n;i;--i) {
                list[i-1]=node[v];
                const auto prior=at(set,v).prev;
                set^=1u<<(v-1);
                v=prior;
            }
            return true;
        };
        bool changed=false;
        for (U i=0;i<blocks.size() && budget;++i) {
            changed|=plan(i,blocks[i].joins);
            changed|=plan(i,blocks[i].after);
        }
        return changed;
    }
};

struct Cost {
    unsigned jumps=0,lines=0,indent=0,depth=0,transfers=0;
    void line(unsigned level) {
        ++lines;
        indent+=level;
        depth=std::max(depth,level);
    }
    unsigned score() const { return 52*jumps+4*lines+indent/2+3*transfers+5*depth; }
};
Cost current(FunctionBody &body) {
    Cost cost;
    auto count=[&](const BodyRow &r) {
        if (r.kind==Kind::Text) {
            cost.jumps+=r.text.starts_with("goto L");
            cost.transfers+=r.text=="break" || r.text=="continue";
        } else if (r.op && r.op->destination && !r.has_action() && !r.compact_exit() &&
                   !r.op->guard && !r.op->loop_latch && r.region==Form::None &&
                   (r.conditional() || r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)) ++cost.jumps;
        if (r.region==Form::BreakIf || r.region==Form::BreakUnless || r.region==Form::ContinueIf)
            ++cost.transfers;
    };
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    for (std::size_t i=0;i<size;++i) {
        const auto &r=body.compact_at(body.compact_rows.empty() ? i : body.compact_rows[i]);
        cost.line(r.indented);
        count(r);
        if (r.has_action()) count(body.compact_at(r.inline_action-1));
    }
    return cost;
}

struct Loop { unsigned head=none,exit=none; };
// Price both the guard and nested forms of every decision. The same
// region can appear with its natural continuation or with a required
// transfer. Cache those cases; do not enumerate whole-function layouts.
struct Planner {
    enum Decision : unsigned char { Nested=0, GuardNo=2, GuardYes=3 };
    static constexpr unsigned levels=8,inf=1u<<26;
    using Score=std::array<unsigned,levels+1>;
    struct State {
        unsigned next=none,exit=none,prev=none;
        Score cost{};
        std::array<Decision,levels> choice{};
    };
    const Graph &g;
    std::vector<unsigned> head;
    std::vector<State> table;
    bool valid=true;

    explicit Planner(const Graph &graph):g(graph),head(g.blocks.size(),none) {
        table.reserve(4*g.blocks.size());
    }
    const State *get(unsigned v,unsigned next,unsigned exit) const {
        for (auto i=head[v];i!=none;i=table[i].prev) {
            const auto &s=table[i];
            if (s.next==next && s.exit==exit) return &s;
        }
        return nullptr;
    }
    // A line gets more expensive below three levels. Long sequences
    // should still be able to use a short guard and stay at the margin.
    static unsigned line(unsigned depth) {
        const auto extra=depth>3 ? depth-3 : 0u;
        return 8+2*depth+extra*extra;
    }
    const State *build(unsigned v,unsigned next,unsigned exit,unsigned nest=0) {
        if (!valid || nest>160) {
            valid=false;
            return nullptr;
        }
        if (auto s=get(v,next,exit)) return s;
        // The cap also keeps references into the reserved table stable.
        if (table.size()>=4*g.blocks.size()) {
            valid=false;
            return nullptr;
        }
        const auto &b=g.blocks[v];
        auto &s=table.emplace_back();
        s.next=next;
        s.exit=exit;
        s.prev=head[v];
        head[v]=static_cast<unsigned>(table.size()-1);
        s.cost[levels]=inf;
        auto continuation=[&](const std::vector<unsigned> &children,unsigned &tail,unsigned out) {
            Score sum{};
            for (auto it=children.rbegin();it!=children.rend();++it) {
                const auto u=*it;
                const auto *piece=build(u,tail,out,nest+1);
                if (!piece) break;
                for (unsigned d=0;d<levels;++d) sum[d]=std::min(inf,sum[d]+piece->cost[d]);
                tail=u;
            }
            return sum;
        };
        auto after=continuation(b.after,next,exit);
        auto loop=Loop{b.loop,exit};
        auto yes=b.yes,no=b.no;
        bool pretest=false;
        if (b.header) {
            loop={v,next};
            next=v;
            pretest=b.first==b.end && no!=none && (yes==loop.exit || no==loop.exit);
            if (pretest) {
                if (yes==loop.exit) yes=no;
                no=none;
            }
        }
        const auto joins=continuation(b.joins,next,loop.exit);
        const State *arm[2]{},*cut[2]{};
        if (b.owns(yes)) arm[0]=build(yes,next,loop.exit,nest+1);
        if (b.owns(no)) arm[1]=build(no,next,loop.exit,nest+1);
        if (arm[0] && arm[1]) {
            cut[0]=build(yes,none,loop.exit,nest+1);
            cut[1]=build(no,none,loop.exit,nest+1);
        }
        if (!valid) return nullptr;
        auto jump=[&](unsigned to) {
            if (to==g.epilogue) return 0u;
            return to==loop.exit || to==loop.head ? 3u : 160u;
        };
        const auto count=b.end-b.first;
        for (unsigned level=0;level<levels;++level) {
            const auto d=level+b.header;
            if (d==levels) { s.cost[level]=inf;continue; }
            const auto unit=line(d);
            unsigned score=count*unit+after[level]+joins[d]+(b.header ? 2*line(level) : 0u);
            if (yes==none) {
                s.cost[level]=std::min(inf,score);
                continue;
            }
            auto move=Nested;
            if (no==none) {
                if (arm[0]) score+=arm[0]->cost[d];
                else if (next!=yes) score+=unit+jump(yes);
            } else if (arm[0] && arm[1]) {
                // The two-arm alternative pays for an else. A terminal
                // arm can end early without nesting the continuation.
                auto pair=arm[0]->cost[d+1]+arm[1]->cost[d+1]+unit;
                auto a=cut[0]->cost[d+1]+arm[1]->cost[d];
                auto c=cut[1]->cost[d+1]+arm[0]->cost[d];
                const bool first=a!=c ? a<c : g.blocks[yes].weight<g.blocks[no].weight;
                const bool early=std::min(a,c)<pair;
                score+=unit*2+(early ? std::min(a,c) : pair);
                if (early) move=first ? GuardYes : GuardNo;
            } else if (arm[0] || arm[1]) {
                const auto &child=arm[0] ? *arm[0] : *arm[1];
                const auto other=arm[0] ? no : yes;
                const auto flat=child.cost[d]+jump(other);
                const auto inner=other==next ? child.cost[d+1]+unit : inf;
                score+=unit+std::min(flat,inner);
                if (flat<inner) move=other==yes ? GuardYes : GuardNo;
            } else {
                score+=unit+jump(yes==next && no!=yes ? no : yes);
                if (next!=yes && next!=no) score+=unit+jump(no);
            }
            s.cost[level]=std::min(inf,score);
            s.choice[level]=move;
        }
        return &s;
    }
};
enum class Item : std::uint8_t { Copy, Test, Label, Goto, Status, Break, Continue, Close, Else, Forever, Do, Omit };
struct Line {
    unsigned pos,target;
    Item item;
    Form form;
    std::uint8_t level;
    bool chained=false;

    Line(Item kind,unsigned index,unsigned depth,Form mode=Form::None,unsigned to=none)
        : pos(index),target(to),item(kind),form(mode),level(static_cast<std::uint8_t>(depth)) {}
};
struct Layout {
    const Graph &g;
    std::vector<Line> lines;
    std::vector<std::uint8_t> marked,seen;
    Cost cost;
    unsigned returns=0;
    bool valid=true,widen=false;
    unsigned budget;
    unsigned span;
    const Planner *plans=nullptr;

    Layout(const Graph &graph,unsigned length):g(graph),marked(g.blocks.size()),seen(g.blocks.size()),
            budget(16*static_cast<unsigned>(g.blocks.size())),span(length) {
        lines.reserve(g.steps.size()+g.blocks.size());
    }
    void put(Item item,unsigned pos,unsigned depth,Form form=Form::None,unsigned target=none) {
        lines.push_back({item,pos,depth,form,target});
        if (depth>7) valid=false;
    }
    // Only the innermost loop has a C break/continue destination. All other
    // non-adjacent edges keep an explicit jump with a real instruction RVA.
    void transfer(unsigned pos,unsigned to,unsigned depth,Loop loop,Form test=Form::None) {
        auto kind=Item::Goto;
        if (to==loop.head) kind=Item::Continue;
        else if (to==loop.exit) kind=Item::Break;
        if (kind==Item::Goto) {
            // Never print a representative's RVA as the target of
            // a jump that originally reached another copy.
            if (g.blocks[to].shared && g.steps[pos].redirected) { valid=false; return; }
            ++cost.jumps;
            if (to==g.epilogue) ++returns;
            marked[to]=true;
        } else ++cost.transfers;
        put(kind,pos,depth,test,to);
    }
    void actions(const Block &b,unsigned depth) {
        for (auto i=b.first;i<b.end;++i) put(Item::Copy,i,depth);
    }

    void sequence(const std::vector<unsigned> &list,unsigned next,unsigned depth,Loop loop,unsigned nest) {
        for (std::size_t i=0;i<list.size() && valid;++i)
            emit(list[i],i+1<list.size() ? list[i+1] : next,depth,loop,nest+1);
    }

    bool reaches(unsigned arm,unsigned follow) {
        if (follow==none) return false;
        for (auto u:g.blocks[follow].pred) {
            if (!budget) return true;
            --budget;
            if (g.dom->dominates(arm,u)) return true;
        }
        return false;
    }

    // Private successors can be placed in the arms. Joins stay in their
    // common dominator's scope, in topological order, and are emitted once.
    void branch(const Block &b,unsigned next,unsigned depth,Loop loop,unsigned nest,bool pretest,Planner::Decision hint) {
        unsigned yes=b.yes,no=b.no;
        if (pretest) {
            const bool positive=no==loop.exit;
            put(Item::Test,b.tail,depth-1,positive ? Form::WhileTaken : Form::While);
            if (!positive) yes=no;
            no=none;
        } else actions(b,depth);
        if (yes==none) {
            if (b.table!=none) sequence(b.joins,next,depth,loop,nest);
            else if (!b.joins.empty()) valid=false;
            return;
        }
        const bool left=b.owns(yes),right=b.owns(no);
        const auto follow=b.joins.empty() ? next : b.joins.front();
        if (no==none) {
            if (left) emit(yes,follow,depth,loop,nest+1);
            else if (yes!=follow) transfer(b.tail,yes,depth,loop);
        } else if (left && right) {
            // A small terminal arm makes a guard clause. The remaining
            // path can then stay at the current depth.
            const auto &a=g.blocks[yes],&c=g.blocks[no];
            const bool stopA=!plans && !reaches(yes,follow),stopC=!plans && !reaches(no,follow);
            const bool first=plans ? hint==Planner::GuardYes :
                             stopA!=stopC ? stopA : a.weight<c.weight;
            const auto u=first ? yes : no,v=first ? no : yes;
            const bool early=plans ? hint!=Planner::Nested :
                             stopA || stopC || depth>=5 || g.blocks[v].weight>span;
            if (!plans && !stopA && !stopC && depth<5 && g.blocks[v].weight>span &&
                g.blocks[v].weight<=384) widen=true;
            put(Item::Test,b.tail,depth,first ? Form::Taken : Form::If);
            emit(u,early ? none : follow,depth+1,loop,nest+1);
            if (early) {
                put(Item::Close,b.tail,depth);
                emit(v,follow,depth,loop,nest+1);
            } else {
                put(Item::Else,b.tail,depth);
                emit(v,follow,depth+1,loop,nest+1);
                put(Item::Close,b.tail,depth);
            }
        } else if (left || right) {
            const auto arm=left ? yes : no,other=left ? no : yes;
            const auto weight=g.blocks[arm].weight;
            const bool flat=plans ? hint!=Planner::Nested :
                            other==g.epilogue || depth>=5 || weight>span || (weight>8 && (other==loop.head || other==loop.exit));
            if (!plans && other==follow && depth<5 && weight>span && weight<=384 &&
                other!=g.epilogue && other!=loop.head && other!=loop.exit) widen=true;
            if (other==follow && !flat) {
                put(Item::Test,b.tail,depth,left ? Form::Taken : Form::If);
                emit(arm,follow,depth+1,loop,nest+1);
                put(Item::Close,b.tail,depth);
            } else {
                transfer(b.tail,other,depth,loop,left ? Form::If : Form::Taken);
                emit(arm,follow,depth,loop,nest+1);
            }
        } else {
            if (yes==follow && yes!=no) transfer(b.tail,no,depth,loop,Form::If);
            else {
                transfer(b.tail,yes,depth,loop,Form::Taken);
                if (no!=follow) transfer(b.tail,no,depth,loop);
            }
        }
        sequence(b.joins,next,depth,loop,nest);
    }

    void emit(unsigned v,unsigned next,unsigned depth,Loop loop,unsigned nest) {
        if (!valid || depth>7 || nest>160 || seen[v]) { valid=false; return; }
        seen[v]=true;
        const auto &b=g.blocks[v];
        const auto *state=plans ? plans->get(v,next,loop.exit) : nullptr;
        if (plans && !state) { valid=false; return; }
        const auto hint=state ? state->choice[depth] : Planner::Nested;
        if (b.case_entry) marked[v]=true;
        put(Item::Label,b.first,depth,Form::None,v);
        if (!b.header) {
            branch(b,next,depth,loop,nest,false,hint);
            return;
        }
        const auto exit=b.after.empty() ? next : b.after.front();
        if (b.joins.empty() && b.yes==v && b.no!=none && b.no==exit && b.end>b.first) {
            put(Item::Do,b.first,depth);
            actions(b,depth+1);
            put(Item::Test,b.tail,depth,Form::Latch);
        } else {
            const bool pretest=b.first==b.end && b.no!=none && (b.yes==exit || b.no==exit);
            const auto start=lines.size();
            if (!pretest) put(Item::Forever,b.first,depth);
            branch(b,v,depth+1,{v,exit},nest,pretest,hint);
            // A trailing break test is a post-test only when no earlier
            // continue can bypass the test. Never move an action past it.
            if (valid && !pretest && lines.size()>start+2 && lines.back().item==Item::Break &&
                lines.back().level==depth+1 && lines.back().form!=Form::None &&
                std::none_of(lines.begin()+start+1,lines.end()-1,[&](const Line &l) {
                    return (l.item==Item::Continue && l.target==v) || (l.item==Item::Break && l.target==exit);
                })) {
                lines[start].item=Item::Do;
                auto &last=lines.back();
                last.item=Item::Test;
                last.form=last.form==Form::If ? Form::Latch : Form::LatchUnless;
                --last.level;
                --cost.transfers;
            } else put(Item::Close,b.tail,depth);
        }
        sequence(b.after,next,depth,loop,nest);
    }

    // At this point all incoming edges are known. An else containing
    // exactly one if can share its braces, unless a jump needs the label
    // immediately before that if. Keep the condition's own address.
    void simplify() {
        std::erase_if(lines,[&](const Line &l){return l.item==Item::Label && !marked[l.target];});
        // A path consisting solely of a jump to the common continuation
        // can become empty. Put the useful arm under the inverse test.
        bool omitted=false,chain=false;
        for (std::size_t i=1;i+1<lines.size();++i) {
            if (lines[i].item!=Item::Else) continue;
            auto &prev=lines[i-1];
            if (prev.item==Item::Test && (prev.form==Form::If || prev.form==Form::Taken)) {
                prev.form=prev.form==Form::If ? Form::Taken : Form::If;
                lines[i].item=Item::Omit;
            } else if (lines[i+1].item==Item::Close) lines[i].item=Item::Omit;
            omitted|=lines[i].item==Item::Omit;
            chain|=lines[i+1].item==Item::Test;
        }
        if (omitted) std::erase_if(lines,[](const Line &l){return l.item==Item::Omit;});
        const auto n=static_cast<unsigned>(lines.size());
        if (chain || omitted) {
            // An else needs only the close of its immediately nested if.
            // Record it in the unused target field before changing levels.
            unsigned ends[9]{};
            for (unsigned i=n;i--;) {
                auto &l=lines[i];
                if (l.item==Item::Close) ends[l.level]=i;
                if (l.item==Item::Else && ends[l.level+1]>i+1 && ends[l.level+1]+1==ends[l.level])
                    l.target=ends[l.level+1];
            }
        }
        for (unsigned i=0;i+2<n;++i) {
            auto &l=lines[i],&next=lines[i+1];
            if (l.item==Item::Else && next.item==Item::Test &&
                (next.form==Form::If || next.form==Form::Taken) &&
                l.target!=none && next.level==l.level+1) {
                next.chained=true;
                l.item=lines[l.target].item=Item::Omit;
                for (auto j=i+1;j<l.target;++j) --lines[j].level;
            }
            if (l.item==Item::Test && !l.chained && (l.form==Form::If || l.form==Form::Taken) &&
                (next.item==Item::Goto || next.item==Item::Break || next.item==Item::Continue) &&
                next.form==Form::None && lines[i+2].item==Item::Close) {
                l.item=next.item;
                l.target=next.target;
                next.item=lines[i+2].item=Item::Omit;
            }
        }
        cost.lines=cost.indent=cost.depth=0;
        for (const auto &l:lines) if (l.item!=Item::Omit) cost.line(l.level);
    }
    bool improve(Cost old,unsigned max_jumps=none) {
        emit(0,none,0,{},0);
        // The shared operations are printed once, just after the saves.
        // A landing RET is needed only if an edge still falls through.
        cost.jumps-=returns;
        if (!valid || cost.jumps>max_jumps || (cost.jumps && cost.jumps>=old.jumps) ||
            std::find(seen.begin(),seen.end(),std::uint8_t{0})!=seen.end()) return false;
        simplify();
        if (returns) {
            const auto &ep=g.blocks[g.epilogue];
            cost.lines-=ep.tail-ep.first+(returns==ep.pred.size());
        }
        // Even without jumps there may be nested alternatives or
        // repeated assignments. Demand a shorter, no deeper body.
        if (!old.jumps && (cost.lines+2>old.lines || cost.depth>old.depth)) return false;
        return cost.score()<old.score();
    }

    // Keep the decision graph intact while recovering short-circuit
    // expressions. Once the layout is settled, an explicit transfer to
    // a proven write/return pair can carry that status directly. Retain
    // a shared landing site if a case or a fallthrough still enters it.
    void inline_status(std::span<const FunctionBody::Cleanup> exits) {
        if (exits.empty() || !cost.jumps) return;
        std::vector<unsigned> terminal(g.body.rows.size(),none),jumps(g.blocks.size());
        for (const auto &exit:exits)
            if (exit.write!=exit.ret) terminal[exit.write]=static_cast<unsigned>(exit.ret);
        for (const auto &l:lines) if (l.item==Item::Goto) ++jumps[l.target];
        for (unsigned v=0;v<jumps.size();++v) {
            if (!jumps[v]) continue;
            const auto &b=g.blocks[v];
            if (b.yes!=none || b.end!=b.first+2 || g.id(b.first)>=terminal.size() ||
                terminal[g.id(b.first)]!=g.id(b.first+1) ||
                (!b.case_entry && jumps[v]>=b.pred.size())) jumps[v]=0;
        }
        for (auto &l:lines) {
            if ((l.item!=Item::Goto && l.item!=Item::Label) || !jumps[l.target]) continue;
            const auto &b=g.blocks[l.target];
            if (l.item==Item::Label) {
                if (!b.case_entry) {
                    l.item=Item::Omit;
                    --cost.lines;
                    cost.indent-=l.level;
                }
                continue;
            }
            if (b.case_entry) {
                const auto ip=g.row(l.pos).rva;
                const auto table=g.code.switches.lower_bound(ip);
                if (table!=g.code.switches.end() && table->second.proof_start<=ip) continue;
            }
            l.item=Item::Status;
            --cost.jumps;
        }
    }

    void commit(std::size_t keep) const {
        auto &body=g.body;
        // The structured layout has already beaten a branch-heavy view.
        // A few delimiters should not force it back to raw instructions.
        body.prefer_assembly=false;
        body.alternatives.resize(keep);
        body.compact_rows.clear();
        body.compact_rows.reserve(cost.lines);
        auto add=[&](BodyRow r) {
            const auto id=body.rows.size()+body.alternatives.size();
            body.alternatives.push_back(std::move(r));
            return id;
        };
        const auto *tail=returns ? &g.blocks[g.epilogue] : nullptr;
        bool inserted=false;
        for (std::size_t i=0;i<lines.size();++i) {
            const auto &l=lines[i];
            if (tail) {
                if (l.item==Item::Label && l.target==g.epilogue) continue;
                if (l.item==Item::Copy && l.pos>=tail->first &&
                    (l.pos<tail->tail || (l.pos==tail->tail && returns==tail->pred.size()))) continue;
                if (!inserted && l.item!=Item::Omit && g.row(l.pos).rva>=g.after_prologue) {
                    inserted=true;
                    body.compact_rows.push_back(add({.rva=tail->ip,.kind=Kind::Text,.op=nullptr,.text=g.on_ret}));
                }
            }
            const auto level=static_cast<std::uint8_t>(l.level);
            if (l.item==Item::Omit) continue;
            if (l.item==Item::Copy && level==g.row(l.pos).indented) {
                body.compact_rows.push_back(g.id(l.pos));
                continue;
            }
            const auto ip=g.row(l.pos).rva;
            BodyRow r{.rva=ip,.kind=Kind::Text,.indented=level,.op=nullptr,.text={}};
            switch (l.item) {
            case Item::Copy: r=g.row(l.pos); break;
            case Item::Label:
                r.rva=g.blocks[l.target].ip;
                r.text="L"+hex_rva(r.rva)+":";
                break;
            case Item::Goto:
                r.text=tail && l.target==g.epilogue ? "ret" : "goto L"+hex_rva(g.blocks[l.target].ip);
                break;
            case Item::Status: {
                const auto &write=g.row(g.blocks[l.target].first);
                r.text=status_return(write);
                r.saved_input=write.saved_input;
                break;
            }
            case Item::Break: r.text="break"; break;
            case Item::Continue: r.text="continue"; break;
            case Item::Close: r.text="}"; break;
            case Item::Else: r.text="} else {"; break;
            case Item::Forever: r.text="while (true) {"; break;
            case Item::Do: r.text="do {"; break;
            case Item::Omit: break;
            case Item::Test: break;
            }
            const auto pair=g.steps[l.pos].compound;
            if (l.item==Item::Test && !l.chained && (l.form==Form::If || l.form==Form::Taken) &&
                i+4<lines.size() && lines[i+1].item==Item::Copy && lines[i+2].item==Item::Else &&
                lines[i+3].item==Item::Copy && lines[i+4].item==Item::Close &&
                lines[i+2].level==level && lines[i+4].level==level) {
                const auto &left=g.row(lines[i+1].pos),&right=g.row(lines[i+3].pos);
                const auto *pred=pair==none ? nullptr : &g.predicates[pair];
                r.text=register_choice(g.image,g.code,g.row(l.pos),left,right,l.form==Form::Taken,
                                       pred ? pred->expr : nullptr);
                if (!r.text.empty()) {
                    r.saved_input=left.saved_input || right.saved_input || (pred ? pred->saved : g.row(l.pos).saved_input);
                    body.compact_rows.push_back(add(std::move(r)));
                    i+=4;
                    continue;
                }
            }
            if (l.chained) {
                const auto &test=g.row(l.pos);
                const bool positive=l.form==Form::Taken;
                r.saved_input=pair==none ? test.saved_input : g.predicates[pair].saved;
                r.text="} else if ("+(pair==none ? branch_expression(g.image,g.code,test,positive,nullptr) :
                                                  g.predicates[pair].expr[positive])+") {";
            } else if (l.form!=Form::None && pair!=none) {
                const auto &cond=g.predicates[pair];
                const bool positive=l.form==Form::Taken || l.form==Form::WhileTaken || l.form==Form::Latch;
                const bool latch=l.form==Form::Latch || l.form==Form::LatchUnless;
                const bool loop=l.form==Form::While || l.form==Form::WhileTaken;
                r.saved_input|=cond.saved;
                r.text=(latch ? "} while (" : loop ? "while (" : "if (")+cond.expr[positive]+
                    (latch ? ")" : l.item==Item::Test ? ") {" : ") "+r.text);
            } else if (l.form!=Form::None) {
                const auto action=l.item==Item::Test ? 0u : static_cast<unsigned>(add(std::move(r))+1);
                r=g.row(l.pos);
                r.text.clear();
                r.structure(l.form);
                r.inline_action=action;
            }
            r.indented=level;
            body.compact_rows.push_back(add(std::move(r)));
        }
    }
};
std::optional<Layout> choose(Graph &graph,unsigned root,Cost old) {
    if (!graph.partition(root) || !graph.organize()) return {};
    const auto &code=graph.code;
    if (old.jumps || old.depth>=3) graph.find_epilogue();
    Layout best(graph,96);
    best.marked[0]=code.ops.begin()->second.non_branch_entry;
    bool changed=best.improve(old);
    bool widen=best.widen;
    auto consider=[&](unsigned span) {
        std::optional<Planner> planner;
        Layout other(graph,span);
        if (!span) {
            planner.emplace(graph);
            const auto *state=planner->build(0,none,none);
            if (!state || state->cost[0]>=Planner::inf) return;
            other.plans=&*planner;
        }
        other.marked[0]=code.ops.begin()->second.non_branch_entry;
        // A planner layout cannot win by adding transfers. Count them
        // before simplifying its lines, once the return sites are known.
        const auto limit=changed && (!span || best.returns) ? best.cost.jumps : none;
        const bool better=other.improve(old,limit);
        widen=other.widen;
        if (!better) return;
        // Keep a compact, fully structured function if at most one
        // extra level eliminates the last explicit jump.
        const auto structured=[](Cost a,Cost b) {
            return !a.jumps && b.jumps && a.depth<=5 && a.depth<=b.depth+1 && a.lines<=b.lines+2;
        };
        if (changed && !structured(other.cost,best.cost) &&
            (structured(best.cost,other.cost) || best.cost.score()<=other.cost.score() ||
             ((!span || best.returns || other.returns) && best.cost.jumps<other.cost.jumps))) return;
        best.lines.swap(other.lines);
        best.returns=other.returns;
        best.cost=other.cost;
        changed=true;
    };
    // A wider arm budget is relevant only if it would change a decision.
    // Compare two topological orders without re-decoding any instruction
    // or recomputing dominance. The first continuation is a free fallthrough.
    if (widen && (!changed || best.cost.jumps)) consider(384);
    if (old.jumps>=4 && (!changed || best.cost.jumps) && graph.reorder()) {
        consider(96);
        if (widen && (!changed || best.cost.jumps)) consider(384);
    }
    if (old.jumps && (!changed || best.cost.jumps)) {
        graph.prioritize();
        consider(0);
        if ((!changed || best.cost.jumps) && graph.local_exits()) {
            graph.prioritize();
            consider(0);
        }
    }
    if (!changed) return {};
    return best;
}

void schedule(const Image &image,const FunctionCode &code,FunctionBody &body,bool go,Cost *result=nullptr,
              std::span<const FunctionBody::Cleanup> exits={}) {
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    const bool candidate=!go && code.has_targets && !image.project && !code.fragment && !code.windowed &&
        !code.overlap && code.partial.empty() && code.jumps.empty() &&
        code.transfers.empty() && size>=8 && size<=16384;
    const auto original=candidate ? body.compact_rows : std::vector<std::size_t>{};
    const auto keep=body.alternatives.size();
    compact_alternatives(image,code,body);
    compact_loops(image,code,body);
    if (!go) compact_joins(image,code,body);
    if (!candidate && !result) return;
    const auto old=current(body);
    if (result) *result=old;
    if (!candidate) return;
    if ((!old.jumps && old.depth<2) || std::any_of(std::next(code.ops.begin()),code.ops.end(),
        [](const auto &op){return op.second.non_branch_entry;})) return;
    Graph graph{image,code,body,original,std::vector<Step>(size)};
    if (!graph.parse()) return;
    const auto root=graph.link();
    if (root==none) return;

    // A shared tail can create an awkward join. Retain the original
    // graph only when there is an actual match and compare the layouts
    // before writing any output.
    std::optional<Graph> simple,plain,unmerged;
    if (auto *before=graph.share_tests(root,simple,true)) before->share_tests(root,plain,false);
    graph.group_choices(root,unmerged);
    std::optional<Graph> distinct;
    graph.share_ends(root,distinct);
    std::optional<Layout> best;
    auto consider=[&](Graph &candidate) {
        auto trial=choose(candidate,root,old);
        if (!trial) return;
        trial->inline_status(exits);
        if (!best || trial->cost.jumps<best->cost.jumps ||
            (trial->cost.jumps==best->cost.jumps && trial->cost.score()<=best->cost.score()))
            best.emplace(std::move(*trial));
    };
    auto &before_ends=distinct ? *distinct : graph;
    auto &before_groups=unmerged ? *unmerged : before_ends;
    Graph *options[]={&before_groups,simple ? &*simple : nullptr,plain ? &*plain : nullptr,
                      unmerged ? &before_ends : nullptr,distinct ? &graph : nullptr};
    std::optional<Graph> direct[std::size(options)];
    for (unsigned i=0;i<std::size(options);++i) {
        if (!options[i]) continue;
        options[i]->combine(root,direct[i]);
        consider(*options[i]);
        if (direct[i]) consider(*direct[i]);
    }
    if (best) {
        best->commit(keep);
        if (result) *result=best->cost;
    }
}
} // namespace

void layout_branches(const Image &image,const FunctionCode &code,FunctionBody &body,bool go) {
    if (body.cleanups.empty()) return schedule(image,code,body,go);
    auto cleanups=std::move(body.cleanups);
    if (std::none_of(cleanups.begin(),cleanups.end(),[](const auto &c){return !c.sites.empty();}))
        return schedule(image,code,body,go,nullptr,cleanups);
    // Inlining a shared fallback too early can split a loop or force a
    // branch over the original return. Compare both on the same decode.
    auto flat=body;
    inline_cleanups(image,code,flat,cleanups);
    // Compare structural costs before formatting turns a conditional
    // transfer into a single text row (and hides the transfer from current).
    Cost before,after;
    schedule(image,code,body,go,&before,cleanups);
    schedule(image,code,flat,go,&after,cleanups);
    if (after.jumps<=before.jumps && after.score()<before.score()) body=std::move(flat);
}
} // namespace dfa::native
