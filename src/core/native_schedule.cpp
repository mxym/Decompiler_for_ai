#include "native_function.hpp"
#include "native_project.hpp"
#include "native_choices.hpp"
#include "native_function_cfg.hpp"
#include "native_integer_select.hpp"
#include "native_state_dispatch.hpp"
#include "native_sources.hpp"
#include "native_use.hpp"
#include "cfg/structured_regions.hpp"
#include <algorithm>
#include <array>
#include <iterator>
#include <memory_resource>
#include <unordered_map>
#include <utility>

namespace dfa::native {
namespace {
using Kind=BodyRowKind;
using Form=RegionForm;
constexpr unsigned none=~0u;
constexpr unsigned layout_levels=8;

// Reconstruct edges between whole display operations. A folded comparison,
// call or return is indivisible. This preserves the input and flag semantics
// already established by the decoder, even when a branch changes polarity.
using schedule_detail::Step;
using schedule_detail::StepKind;
struct Block {
    unsigned first=0,end=0,tail=0,yes=none,no=none,ip=0;
    unsigned loop=none,forward=0,weight=0;
    unsigned table=none,parent=none,shortcut=none;
    bool header=false,shared=false,case_entry=false;
    bool own_yes=false,own_no=false;
    std::span<const unsigned> pred;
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
    std::span<const BodyRow> ordered;
    std::span<const std::pair<unsigned,std::uint32_t>> embedded_transfers;
    unsigned ordered_depth=none;
    const ir::RowText *ordered_renderer=nullptr;
    std::vector<Step> steps;
    std::vector<Block> blocks;
    CFGOrder flow,parents;
    std::optional<Dominators> dom,post;
    std::vector<bool> contains_loop;
    // Each test has at most one projectable input, the row immediately
    // preceding it. Key by that choice, never by a vector element address.
    struct Expressions {
        struct Pair { bool projected; std::string text[2]; };
        std::vector<unsigned> by_step;
        std::vector<Pair> pairs;
    };
    Expressions *expressions=nullptr;
    std::string expression(unsigned i,bool take,const BodyRow *input) const {
        const auto render=[&]() -> std::string {
            if (!ordered_renderer) return branch_expression(image,code,row(i),take,input);
            auto test=row(i);
            test.text.clear();
            test.structure(take ? Form::Taken : Form::If);
            auto text=(*ordered_renderer)(std::move(test));
            if (!text.starts_with("if (") || !text.ends_with(") {") ||
                text.find_first_of(";\n")!=text.npos) return {};
            return text.substr(4,text.size()-7);
        };
        if (!expressions) return render();
        auto &[slots,pairs]=*expressions;
        if (slots.empty()) slots.resize(steps.size(),none);
        auto &slot=slots[i];
        if (slot==none || pairs[slot].projected!=(input!=nullptr)) {
            slot=static_cast<unsigned>(pairs.size());
            pairs.push_back({input!=nullptr,{}});
        }
        auto &text=pairs[slot].text[take];
        if (text.empty()) text=render();
        return text;
    }
    struct Compound {
        std::string expr[2];
        bool saved=false;
        // Test step numbers. Each source CALL is the action immediately
        // before that test, regardless of the merged predicate's polarity.
        std::vector<unsigned> calls;
        // Physical steps, not necessarily contiguous or in address order.
        std::vector<unsigned> sources;
    };
    std::vector<Compound> predicates;
    // (representative, physical copy). Keep this on the candidate graph:
    // several layouts may be tried against the same input rows.
    std::vector<std::pair<unsigned,unsigned>> duplicates;
    std::vector<schedule_detail::OrderedTopology::Dispatch> tables;

    Graph(const Image &source,const FunctionCode &fn,FunctionBody &output,
          std::span<const std::size_t> index,std::vector<Step> ops,std::span<const BodyRow> full={})
        : image(source),code(fn),body(output),ids(index),ordered(full),steps(std::move(ops)) {}

    std::size_t id(unsigned i) const { return ids.empty() ? i : ids[i]; }
    const BodyRow &row(unsigned i) const { return ordered.empty() ? body.compact_at(id(i)) : ordered[i]; }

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
                } else if (r.text=="nop" || r.text.find(" NOPs, ")!=std::string::npos) {
                    if (i+1>=steps.size() || !alignment_before_join(code,r,row(i+1))) s.kind=StepKind::Action;
                    else if (i) steps[i-1].aligned=true;
                }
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
                    // read_switch validated cold destinations in other
                    // runtime ranges. The printed table keeps those exits.
                    if (found!=labels.end()) table.targets.push_back(found->second);
                    else if (code.ops.contains(ip)) table.targets.push_back(none);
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
            if (op.ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR && !op.direct) {
                // A resolved register jump has the same graph shape as a
                // table. Keep the actual instruction and every local entry.
                if (auto edges=code.jumps.find(r.rva);edges!=code.jumps.end()) {
                    if (r.compact_count!=1 || r.has_action()) return false;
                    auto &table=tables.emplace_back();
                    table.tail=i;
                    for (auto target:edges->second) {
                        const auto found=labels.find(target);
                        if (found==labels.end()) return false;
                        table.targets.push_back(found->second);
                    }
                }
                s.kind=StepKind::Stop;
                s.yes=none;
                continue;
            }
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

    // Recover a display-only switch. Keep it separate from physical
    // tables: its case labels were direct tests and have no indirect xrefs.
    struct Choice {
        struct Arm { std::uint64_t key; unsigned begin,end; };
        ZydisRegister selector;
        std::vector<Arm> arms;
        std::vector<unsigned> actions,tests;
    };
    std::vector<Choice> choices;

    void group_dispatches(unsigned root,std::optional<Graph> &original) {
        using Tree=DispatchChoices;
        if (!tables.empty() || !code.partial.empty()) return;
        struct Visit { unsigned owner=none,incoming=0; };
        std::vector<Visit> visited;
        std::vector<unsigned> region;
        auto condition=[&](unsigned v) {
            return steps[v].kind==StepKind::Test && steps[v].yes!=steps[v].no;
        };
        auto candidate=[&](unsigned v) {
            if (condition(v)) return row(v).op->comparisons!=0;
            if (steps[v].kind!=StepKind::Action || !row(v).op || !condition(steps[v].yes)) return false;
            const auto &next=*row(steps[v].yes).op;
            return next.tests_result || row(v).op->ins.mnemonic==ZYDIS_MNEMONIC_CMP;
        };
        for (unsigned i=root;i<steps.size();++i) {
            if (!candidate(i)) continue;
            const auto first=condition(i) ? i : steps[i].yes;
            if (!candidate(steps[first].yes) && !candidate(steps[first].no) &&
                !(condition(steps[first].no) && !row(steps[first].no).op->comparisons)) continue;
            Tree tree;
            struct Exit { unsigned pos; bool changed; };
            std::array<Exit,Tree::first_exit+1> exits;
            unsigned count=0;
            region.clear();
            auto collect=[&](auto &&self,unsigned v,Tree::Path path)->unsigned {
                auto exit=[&] {
                    for (unsigned k=0;k<count;++k) {
                        if (exits[k].pos!=v) continue;
                        exits[k].changed|=path.written;
                        return Tree::first_exit+k;
                    }
                    exits[count]={v,path.written};
                    return Tree::first_exit+count++;
                };
                const auto id=tree.size;
                if ((id && (v<=i || steps[v].incoming!=1)) || !candidate(v)) return exit();
                auto branch=v,tail=id;
                if (condition(v)) {
                    if (!tree.comparison(code,row(v),path)) return exit();
                } else {
                    const auto &r=row(v);
                    auto next_test=[&](unsigned pos) {
                        const auto next=steps[pos].kind==StepKind::Test ? steps[pos].no : steps[pos].yes;
                        if (!condition(next) || steps[next].incoming!=1 || next<=pos) return none;
                        const auto &a=row(pos),&b=row(next);
                        return a.rva+a.op->ins.length==b.rva && !b.op->incoming && b.op->direct &&
                               !b.op->comparisons && !b.op->compare_back && !b.op->loop_latch &&
                               b.op->pair==FunctionOp::Single ? next : none;
                    };
                    branch=next_test(v);
                    if (branch==none || !r.op || r.count!=1 || r.compact_count!=1 || r.saved_input ||
                        r.has_action() || r.compact_exit()) return exit();
                    if (r.kind==Kind::ShortAssembly) {
                        const auto second=next_test(branch);
                        if (second==none || !tree.pair(*r.op,*row(branch).op,*row(second).op,path)) return exit();
                        region.push_back(branch);
                        tail=id+1;
                        tree.nodes[id].no=tail;
                        tree.nodes[id].yes=self(self,steps[branch].yes,path);
                        branch=second;
                    } else if (r.kind!=Kind::Statement || !tree.update(*r.op,*row(branch).op,path)) return exit();
                    region.push_back(v);
                }
                region.push_back(branch);
                auto &node=tree.nodes[tail];
                node.yes=self(self,steps[branch].yes,path);
                node.no=self(self,steps[branch].no,path);
                return id;
            };
            if (collect(collect,i,{}) || count<4) continue;
            Tree::Cuts cuts;
            Tree::Outcomes outcomes;
            const auto n=tree.partition(cuts,outcomes);
            // All gaps must lead to the same default. A differently
            // guarded range is better left as the original predicate.
            unsigned fallback=none;
            for (unsigned k=0;k<n;++k) {
                const auto last=k+1<n ? cuts[k+1]-1 : tree.mask;
                if (last==cuts[k]) continue;
                if (fallback!=none && fallback!=outcomes[k]) { fallback=none; break; }
                fallback=outcomes[k];
            }
            if (fallback==none) continue;
            const auto join=exits[fallback].pos;
            if (join==i) continue;
            std::array<bool,Tree::first_exit+1> reached{};
            reached[fallback]=true;
            Choice choice{tree.reg,{},{},{}};
            if (body.track_sources) choice.tests=region;
            if (visited.empty()) visited.resize(steps.size());
            // Shared straight-line tails may be repeated in the display
            // but are charged only one incoming edge per physical source.
            // A side entry, back edge or transfer outside the region vetoes
            // the whole fold. Bound both abandoned trials and duplication.
            auto trace=[&](unsigned v) {
                if (steps[v].kind!=StepKind::Action) return false;
                for (unsigned left=32;left;--left) {
                    if (v==root || v==i || steps[v].case_entry || choice.actions.size()>=256) return false;
                    const auto &s=steps[v];
                    if (s.kind==StepKind::Action) {
                        const auto &r=row(v);
                        // Never duplicate a call, guard or annotated transfer.
                        // A private arm keeps its original rows unchanged.
                        if (visited[v].owner==i && (!r.op || r.conditional() || r.has_action() ||
                            r.compact_exit() || r.op->ins.meta.category==ZYDIS_CATEGORY_CALL)) return false;
                        choice.actions.push_back(v);
                    } else if (s.kind!=StepKind::Jump) return false;
                    if (visited[v].owner!=i) {
                        visited[v]={i,0};
                        region.push_back(v);
                    }
                    v=s.yes;
                    if (v==join) return true;
                }
                return false;
            };
            bool valid=true;
            for (unsigned k=0;k<n && valid;++k) {
                const auto out=outcomes[k];
                if (out==fallback) continue;
                const auto begin=static_cast<unsigned>(choice.actions.size());
                valid=!reached[out] && trace(exits[out].pos);
                reached[out]=true;
                choice.arms.push_back({cuts[k],begin,static_cast<unsigned>(choice.actions.size())});
            }
            if (!valid || choice.arms.size()+1!=count || choice.actions.size()>region.size()+count) continue;
            // Every exit with a translated value has to kill the old
            // register before any read, including on the default path.
            for (unsigned k=0;k<count && valid;++k)
                if (exits[k].changed) valid=dead_from(image,code,row(exits[k].pos).rva,tree.reg);
            if (!valid) continue;
            unsigned merged=0;
            for (auto v:region) visited[v]={i,0};
            for (auto v:region) {
                auto edge=[&](unsigned to) {
                    if (to==join) ++merged;
                    else if (to==i || visited[to].owner!=i) valid=false;
                    else ++visited[to].incoming;
                };
                edge(steps[v].yes);
                if (steps[v].no!=none) edge(steps[v].no);
            }
            if (!valid || !merged || merged>steps[join].incoming || visited[join].owner==i ||
                std::ranges::any_of(region,[&](unsigned v) {
                    return v!=i && visited[v].incoming!=steps[v].incoming;
                })) continue;
            if (!original) original.emplace(*this);
            for (auto v:region) steps[v].kind=StepKind::Skip;
            auto &s=steps[i];
            s.kind=StepKind::Choice;
            s.compound=static_cast<unsigned>(choices.size());
            s.yes=join;
            s.no=none;
            steps[join].leader=true;
            steps[join].incoming-=merged-1;
            choices.push_back(std::move(choice));
        }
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
            if (s.kind!=StepKind::Test || s.compound!=none || !row(i).op->comparisons ||
                (!child(s.yes) && !child(s.no))) continue;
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
                if (body.track_sources) pair.sources.push_back(positions[j]);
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
            auto text=p==none ? expression(i,take,input) : predicates[p].expr[take];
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
                    // Full output keeps every ordinary action as its own
                    // row. Combine only the two existing lazy tests.
                    if (!ordered.empty()) continue;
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
                // Preserve the identities of all projected tests across
                // merges and polarity changes. Only the chosen layout will
                // publish them as anchors on a final row.
                if (body.track_sources || !ordered.empty()) {
                    auto include=[&](unsigned pos) {
                        const auto part=steps[pos].compound;
                        if (part==none) pair.sources.push_back(pos);
                        else {
                            const auto &rows=predicates[part].sources;
                            pair.sources.insert(pair.sources.end(),rows.begin(),rows.end());
                        }
                    };
                    include(i);
                    if (input) pair.sources.push_back(j-1);
                    include(j);
                }
                if (a.compound!=none) pair.calls=std::move(predicates[a.compound].calls);
                if (b.compound!=none) {
                    const auto &right=predicates[b.compound].calls;
                    pair.calls.insert(pair.calls.end(),right.begin(),right.end());
                }
                if (row(j).predicate_call(code,input)!=UINT32_MAX) pair.calls.push_back(j);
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

    // A register calculation may already occupy a single display row.
    // Compare every physical instruction, including the flag dependencies
    // and register names used to render it, before sharing that row.
    bool same_update(const BodyRow &l,const BodyRow &r,bool *extended) const {
        if (!extended || l.kind!=r.kind || l.saved_input!=r.saved_input ||
            l.compact_count!=1 || r.compact_count!=1 || l.count!=r.count ||
            l.compact_exit() || r.compact_exit() ||
            (l.kind!=Kind::Statement && l.kind!=Kind::Update && l.kind!=Kind::PointerLoad)) return false;
        auto a=code.ops.find(l.rva),b=code.ops.find(r.rva);
        const unsigned n=l.kind==Kind::PointerLoad ? 2u : l.count;
        for (unsigned k=0;k<n;++k,++a,++b) {
            if (a==code.ops.end() || b==code.ops.end()) return false;
            const auto &x=a->second,&y=b->second;
            if ((k && (x.incoming || y.incoming)) || x.live_flags_after!=y.live_flags_after ||
                !x.ins.operand_count_visible || x.ops[0].type!=ZYDIS_OPERAND_TYPE_REGISTER ||
                !same_op(a->first,x,b->first,y,extended)) return false;
            switch (x.ins.mnemonic) {
            case ZYDIS_MNEMONIC_MOV: case ZYDIS_MNEMONIC_LEA:
            case ZYDIS_MNEMONIC_MOVZX: case ZYDIS_MNEMONIC_MOVSX: case ZYDIS_MNEMONIC_MOVSXD:
            case ZYDIS_MNEMONIC_ADD: case ZYDIS_MNEMONIC_SUB: case ZYDIS_MNEMONIC_INC: case ZYDIS_MNEMONIC_DEC:
            case ZYDIS_MNEMONIC_OR: case ZYDIS_MNEMONIC_AND: case ZYDIS_MNEMONIC_XOR:
            case ZYDIS_MNEMONIC_SHL: case ZYDIS_MNEMONIC_SHR: case ZYDIS_MNEMONIC_SAR: break;
            default: return false;
            }
            if (k+1==n) return &x==l.op && &y==r.op;
            if (std::next(a)==code.ops.end() || std::next(b)==code.ops.end() ||
                a->first+x.ins.length!=std::next(a)->first || b->first+y.ins.length!=std::next(b)->first) return false;
        }
        return false;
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
        return expression(i,true,nullptr)==expression(j,straight,nullptr) &&
               expression(i,false,nullptr)==expression(j,!straight,nullptr);
    }

    bool merged_aligned=false;
    Graph *share_tests(unsigned root,std::optional<Graph> &original,bool extend,bool *updates=nullptr,
                       bool separate_aligned=false) {
        bool expanded=false;
        const auto n=static_cast<unsigned>(steps.size());
        // Each candidate needs two already shared successors. Use the
        // lower index as a bucket and verify both targets before merging.
        std::vector<unsigned> matches(n,none),live;
        for (auto i=root+1;i<n;++i) {
            auto &test=steps[i];
            if (separate_aligned && test.aligned) continue;
            if (test.kind!=StepKind::Test || test.compound!=none || test.case_entry ||
                test.no==test.yes || test.yes==i || test.no==i ||
                steps[test.yes].incoming<2 || steps[test.no].incoming<2) continue;
            const auto &r=row(i);
            const bool separate=!r.op->comparisons;
            if ((r.kind!=Kind::Condition && r.kind!=Kind::LoadedCondition && r.kind!=Kind::ShortAssembly) ||
                r.op->comparisons>1 || r.op->compare_back || r.op->pair!=FunctionOp::Single ||
                r.op->tests_result || (separate && (!extend || i<=root+1))) continue;
            // A locally proven comparison may look live to the initial
            // flag pass. Keep the option to share the other tests without
            // pulling this pair into a shared exit or loop.
            if (!extend && r.op->live_flags_after) continue;
            if (separate && live.empty()) live.resize(n,none);
            auto &slot=(separate ? live : matches)[std::min(test.no,test.yes)];
            const unsigned j=slot;
            bool used=false;
            auto *extended=extend ? &used : nullptr;
            if (j==none || std::max(test.no,test.yes)!=std::max(steps[j].no,steps[j].yes) ||
                !same_test(i,j,separate,extended)) { slot=i; continue; }
            if (!original) original.emplace(*this);
            merged_aligned|=test.aligned || steps[j].aligned;
            expanded|=separate || r.op->live_flags_after || row(j).op->live_flags_after;
            auto a=i,b=j;
            while (true) {
                auto &x=steps[a];
                auto &y=steps[b];
                y.shared=true;
                if (body.track_sources) duplicates.emplace_back(b,a);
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
                const auto &l=row(a-1),&r=row(b-1);
                const auto m=l.op ? l.op->ins.mnemonic : ZYDIS_MNEMONIC_INVALID;
                if (l.kind==Kind::Statement && r.kind==Kind::Statement &&
                    l.saved_input==r.saved_input && l.compact_count==1 && r.compact_count==1 &&
                    l.count==1 && r.count==1 &&
                    (m==ZYDIS_MNEMONIC_MOV || (extend && (m==ZYDIS_MNEMONIC_LEA || m==ZYDIS_MNEMONIC_MOVZX ||
                     m==ZYDIS_MNEMONIC_MOVSX || m==ZYDIS_MNEMONIC_MOVSXD))) &&
                    l.op->ops[0].type==ZYDIS_OPERAND_TYPE_REGISTER && same_op(l.rva,*l.op,r.rva,*r.op,extended)) {
                    expanded|=m!=ZYDIS_MNEMONIC_MOV;
                } else if (updates && same_update(l,r,extended)) {
                    *updates=true;
                    expanded=true;
                } else break;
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
            if (body.track_sources) duplicates.emplace_back(slot,i);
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
            b.end=i+(steps[i].kind==StepKind::Action || steps[i].kind==StepKind::Stop || steps[i].kind==StepKind::Choice);
            ++i;
        }
        unsigned table=0;
        const auto emit=[&](unsigned i,auto &edges) {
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
            return connect(tail.yes,b.yes) && connect(tail.no,b.no);
        };
        if (!flow.link(unsigned(blocks.size()),2*blocks.size(),emit) || !flow.regions(parents,dom)) return false;
        for (unsigned i=0;i<blocks.size();++i) {
            auto &b=blocks[i];
            b.pred=parents.successors(i);
            if (steps[b.first].incoming!=b.pred.size()) return false;
            b.forward=unsigned(b.pred.size());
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

    // A shortcut is valid only after matching every visible RET to its
    // decoded restore sequence. Other instructions stay in their blocks.
    struct RestoreSite {
        unsigned block,first;
        std::string action;
    };
    std::vector<RestoreSite> restores;
    unsigned after_prologue=0;
    std::string on_ret;
    ZydisRegister result_source=ZYDIS_REGISTER_NONE;
    bool shortcut(unsigned v) const { return v!=none && blocks[v].shortcut!=none; }

    // A declared or machine-proven scalar width permits a literal return.
    // A register read could instead refer to a value restored before RET.
    // Keep the write explicit in that case, or if a move overwrites EAX.
    std::string status(const BodyRow &write,const BodyRow &ret,ZydisRegister source=ZYDIS_REGISTER_NONE) const {
        if (write.kind!=Kind::Statement || write.saved_input || write.compact_exit() ||
            write.count!=1 || write.compact_count!=1 || !write.op) return {};
        auto text=status_return(write,source);
        if (!ret.result_bits || text.empty()) return text;
        if (source!=ZYDIS_REGISTER_NONE || (write.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV &&
            write.op->ops[1].type!=ZYDIS_OPERAND_TYPE_IMMEDIATE)) return {};
        auto result=write;
        result.text.clear();
        result.result_bits=ret.result_bits;
        return compact_operation(image,code,body,std::move(result));
    }
    std::string status(const Block &b) const {
        const auto &write=row(b.first);
        if (!write.op || std::uint64_t(write.rva)+write.op->ins.length!=row(b.first+1).rva) return {};
        return status(write,row(b.tail));
    }

    void find_epilogue() {
        if (!tables.empty() || !choices.empty() || image.sysv_abi() || !code.bound || code.inferred) return;
        const auto entry=[&](const Block &b) {
            return b.pred.size()>=2 && !b.case_entry && b.ip==row(b.first).rva;
        };
        auto is_return=[&](const Block &b) {
            const auto &r=row(b.tail);
            return b.yes==none && r.op && r.op->ins.mnemonic==ZYDIS_MNEMONIC_RET;
        };
        // Infer a length from a block with a shared entry. On some
        // paths this is the entire block, on others only its suffix.
        unsigned count=0,length=none,single=none;
        for (unsigned v=0;v<blocks.size();++v) {
            const auto &b=blocks[v];
            if (!is_return(b)) continue;
            ++count;
            if (b.first==b.tail) return;
            if (v && entry(b) && b.tail-b.first<=7) {
                const auto start=b.first+(b.first+1<b.tail && !status(b).empty());
                single=v;
                length=std::min(length,row(b.tail).rva-row(start).rva);
            }
        }
        if (!length || length==none) return;
        if (count==1) {
            const auto &b=blocks[single];
            if (b.pred.size()<3) return;
            const auto op=row(b.first).op;
            if (op && op->ins.mnemonic==ZYDIS_MNEMONIC_MOV && op->ins.operand_count_visible==2 &&
                op->ops[1].type==ZYDIS_OPERAND_TYPE_REGISTER)
                length=row(b.tail).rva-b.ip;
        }
        std::vector<RestoreRange> ranges;
        std::vector<RestoreSite> sites;
        bool useful=false;
        for (unsigned v=0;v<blocks.size();++v) {
            const auto &b=blocks[v];
            if (!is_return(b)) continue;
            const auto &ret=row(b.tail);
            if ((ret.kind!=Kind::Statement && ret.kind!=Kind::ReturnValue) ||
                ret.bare_exit || ret.saved_input || ret.count!=1 || ret.compact_count!=1 ||
                ret.rva<length) return;
            auto first=b.tail;
            while (first>b.first && b.tail-first<7 && row(first).rva>ret.rva-length) --first;
            if (row(first).rva!=ret.rva-length) return;
            RestoreSite site{v,first,{}};
            if (v && entry(b)) {
                if (first==b.first)
                    site.action=ret.result_bits ? compact_operation(image,code,body,ret) : "ret";
                else if (first==b.first+1) site.action=status(b);
                useful|=!site.action.empty();
            }
            ranges.push_back({row(first).rva,ret.rva});
            sites.push_back(std::move(site));
        }
        if (!useful) return;
        const auto resume=shared_epilogue(image,code,ranges);
        if (!resume) return;
        std::string text="before ret { ";
        for (const auto &site:sites) {
            const auto &b=blocks[site.block];
            auto op=code.ops.find(row(site.first).rva);
            for (auto j=site.first;j<b.tail;++j) {
                const auto &r=row(j);
                if (op==code.ops.end() || r.op!=&op->second || r.rva!=op->first || r.compact_exit() ||
                    r.saved_input || r.has_action() ||
                    (r.kind!=Kind::Stack && r.kind!=Kind::Vector && r.kind!=Kind::Statement)) return;
                const unsigned width=r.kind==Kind::Stack ? r.count : r.compact_count;
                for (unsigned n=0;n<width;++n) {
                    if (op==code.ops.end()) return;
                    ++op;
                }
                if (&site!=&sites.front()) continue;
                // shared_epilogue has checked the one optional register
                // move into (E)AX. Record where it gets its result.
                if (r.op->ins.mnemonic==ZYDIS_MNEMONIC_MOV) result_source=r.op->ops[1].reg.value;
                if (j!=site.first) text+="; ";
                text+=compact_operation(image,code,body,r);
            }
            if (op==code.ops.end() || op->first!=row(b.tail).rva || text.size()>158) return;
        }
        if (result_source!=ZYDIS_REGISTER_NONE) {
            for (const auto &site:sites) {
                const auto &b=blocks[site.block];
                if (!site.action.empty() && site.first!=b.first && row(b.tail).result_bits) return;
            }
        }
        restores=std::move(sites);
        for (unsigned i=0;i<restores.size();++i) {
            const auto &site=restores[i];
            if (!site.action.empty()) blocks[site.block].shortcut=i;
        }
        after_prologue=*resume;
        on_ret=std::move(text)+" }";
    }

    // Each nested natural loop needs at least one indentation level.
    // In an oversized nest, keep the inner loops and leave room for
    // their guards. Outer back edges remain explicit jumps to real RVAs.
    // Use weight as scratch until measure() computes the lexical sizes.
    void limit_nesting() {
        for (auto it=flow.schedule.rbegin();it!=flow.schedule.rend();++it) {
            auto &b=blocks[*it];
            if (!b.header) continue;
            ++b.weight;
            if (b.loop!=none) {
                auto &outer=blocks[b.loop];
                outer.weight=std::max(outer.weight,b.weight);
            }
        }
        // Parents precede their children. Only continue shortening a
        // nest if its enclosing loop already exceeded the depth budget.
        for (auto v:flow.schedule) {
            auto &b=blocks[v];
            const bool lifted=b.loop!=none && !blocks[b.loop].header;
            if (lifted) b.loop=blocks[b.loop].loop;
            if (b.header && (b.weight>=layout_levels || (lifted && b.weight>layout_levels/2))) {
                b.header=false;
                b.forward=static_cast<unsigned>(b.pred.size());
            }
        }
    }

    // Use the same dominator engine as the path queries, here on forward
    // edges from the function entry. Cross edges in an irreducible cycle
    // remain explicit. Only dominated back edges define structured loops.
    bool organize() {
        const auto size=static_cast<unsigned>(blocks.size());
        std::vector<unsigned> tails,members;
        std::vector<bool> inside(size);
        // Nested headers consume the same node budget as before. The
        // inverse graph owns both latch discovery and the loop closure.
        unsigned budget=32*size,headers=0;
        for (auto v:flow.schedule) {
            parents.latches(*dom,v,tails);
            if (tails.empty()) continue;
            auto &b=blocks[v];
            b.forward-=unsigned(tails.size());
            b.header=true;
            ++headers;
            members.clear();
            if (!parents.natural_loop(v,tails,members,inside,[&](unsigned u,auto) {
                    if (!budget || blocks[u].loop!=b.loop) return false;
                    --budget;
                    blocks[u].loop=v;
                    return true;
                })) return false;
            for (auto u:members) inside[u]=false;
        }
        if (headers>=layout_levels) limit_nesting();
        // A loop exit can be dominated by a test deep inside the loop.
        // Schedule its continuation after the outermost loop it leaves.
        for (auto v:flow.schedule) {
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

    // Use the same projected edges for postdominance and layout. The
    // synthetic exit joins terminal paths only. Paths that never reach
    // it do not establish a continuation for the guard heuristic.
    void ordered_joins() {
        const auto exit=static_cast<unsigned>(blocks.size());
        contains_loop.resize(exit);
        for (unsigned v=0;v<exit;++v) if (blocks[v].header)
            for (auto at=v;at!=none && !contains_loop[at];at=blocks[at].parent) contains_loop[at]=true;
        CFGOrder to_exit,backwards;
        if (!to_exit.link(exit+1,flow.edges.size()+exit,[&](unsigned v,auto &edges) {
                if (v==exit) return true;
                const auto successors=flow.successors(v);
                if (successors.empty()) edges.push_back(exit);
                else edges.insert(edges.end(),successors.begin(),successors.end());
                return true;
            }) || !to_exit.transpose(backwards)) return;
        post.emplace(exit,backwards.offsets,backwards.edges,[&](unsigned v,auto visit) {
            for (auto next:to_exit.successors(v)) visit(next);
        });
    }

    // Reverse the successor preference without rebuilding the graph.
    // Natural loops, dominators and subtree weights are order independent.
    // Only a different order of continuations can change the rendering.
    bool reorder() {
        if (std::none_of(blocks.begin(),blocks.end(),[](const Block &b) {
                return b.joins.size()>1 || !b.after.empty();
            })) return false;
        if (!flow.traverse(0,true)) return false;
        std::vector<unsigned> rank(blocks.size());
        for (unsigned i=0;i<flow.schedule.size();++i) rank[flow.schedule[i]]=i;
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
        for (auto it=flow.schedule.rbegin();it!=flow.schedule.rend();++it) {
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
    bool local_exits(std::vector<unsigned> &late,std::vector<unsigned> &inner) {
        if (std::none_of(blocks.begin(),blocks.end(),[](const Block &b){return !b.after.empty();}))
            return false;
        std::vector<unsigned> outside(blocks.size(),none);
        late.resize(blocks.size(),none);
        bool changed=false,different=false;
        for (auto v:flow.schedule) {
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
            // A loop's pre-test can lead to a short private assignment
            // rather than the common exit. Try putting that assignment
            // and the other private arms back under their own guards.
            if (main!=none && b.first==b.end && (b.yes==main || b.no==main)) {
                for (auto it=std::find(b.after.begin(),b.after.end(),main);it!=b.after.end();++it) {
                    const auto &c=blocks[*it];
                    if (c.forward!=1 || c.yes==none || c.no!=none || c.weight>=12) break;
                    inner.push_back(*it);
                }
            }
            unsigned landing=main;
            if (main!=none) for (auto u:b.after) if (blocks[u].forward>=2) landing=u;
            different|=landing!=main;
            bool keep=false,second=false;
            for (auto u:b.after) {
                second|=u==landing;
                if (second) late[u]=v;
                keep|=u==main;
                if (keep) outside[u]=v;
                else changed=true;
            }
        }
        if (!different) late.clear();
        if (!inner.empty()) {
            auto arms=std::move(inner);
            inner=outside;
            for (auto u:arms) inner[u]=none;
            if (inner==late) inner.clear();
        }
        if (changed) place_exits(outside);
        return changed;
    }
    void place_exits(const std::vector<unsigned> &outside) {
        // Dominators precede their children. Recompute lexical loop
        // membership including any tail moved into a surrounding loop.
        for (auto v:flow.schedule) {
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
    }

    // Competing continuations live in a common dominator's scope.
    // A fallthrough to a block is more valuable when several paths in
    // the previous subtree can use it. Only reorder unrelated subtrees.
    bool large_joins=false;
    bool prioritize(bool greedy=false) {
        using U=unsigned;
        constexpr U limit=9;
        U budget=32*static_cast<U>(blocks.size());
        U work=8192+256*static_cast<U>(blocks.size());
        std::vector<U> index;
        // For wide fan-out use a dependency count and outgoing lists.
        // A successor is eligible only after its last predecessor. Prefer
        // a direct fallthrough; keep the old order unless the gain is real.
        struct Source { U first=none,degree=0; bool used=false; };
        struct Edge { U to,weight,prev; };
        std::vector<Source> nodes;
        std::vector<Edge> links;
        std::vector<U> ready,path;
        auto wide=[&](U n) {
            ready.clear();
            path.clear();
            for (U v=n;v;--v) if (!nodes[v].degree) ready.push_back(v);
            U score=0,original=0,from=0;
            for (U step=0;step<n;++step) {
                U best=0,points=0;
                for (auto k=nodes[from].first;k!=none;k=links[k].prev) {
                    const auto &e=links[k];
                    if (e.to==from+1) original+=e.weight;
                    if (--nodes[e.to].degree) continue;
                    ready.push_back(e.to);
                    if (e.weight>points || (points && e.weight==points && e.to<best)) {
                        best=e.to;
                        points=e.weight;
                    }
                }
                if (!best) {
                    while (!ready.empty() && nodes[ready.back()].used) ready.pop_back();
                    if (ready.empty()) return false;
                    best=ready.back();
                    ready.pop_back();
                }
                path.push_back(best);
                nodes[best].used=true;
                score+=points;
                from=best;
            }
            return score>original;
        };
        auto plan=[&](U parent,std::vector<U> &list) {
            const auto n=static_cast<U>(list.size());
            if (n<2 || n>budget) return false;
            const auto effort=n>limit ? none : (1u<<n)*(n+1)*n;
            const bool large=effort>work;
            if (large!=greedy) {
                large_joins|=large;
                return false;
            }
            if (large) {
                nodes.assign(n+1,{});
                links.clear();
            }
            if (index.empty()) index.resize(blocks.size());
            for (U i=1;i<=n;++i) index[list[i-1]]=i;
            U need[limit+1]{},weight[limit+1][limit+1]{};
            for (U i=1;i<=n;++i) {
                for (auto from:blocks[list[i-1]].pred) {
                    if (!budget) return false;
                    --budget;
                    U v=from;
                    while (v!=parent && blocks[v].parent!=parent) {
                        if (!budget || blocks[v].parent==none) return false;
                        --budget;
                        v=blocks[v].parent;
                    }
                    const U j=v==parent || !index[v] || index[v]>n || list[index[v]-1]!=v ? 0u : index[v];
                    // Keep the existing order in a cycle with multiple entries.
                    if (j>i) return false;
                    if (j==i) continue;
                    const U w=blocks[from].table!=none ? 0u : blocks[from].no==none ? 5u : 4u;
                    if (!large) {
                        if (j) need[i]|=1u<<(j-1);
                        weight[j][i]+=w;
                    } else {
                        auto &slot=nodes[j].first;
                        if (slot==none || links[slot].to!=i) {
                            ++nodes[i].degree;
                            links.push_back({i,0,slot});
                            slot=static_cast<U>(links.size()-1);
                        }
                        links[slot].weight+=w;
                    }
                }
            }
            if (large) {
                if (!wide(n)) return false;
                for (auto &v:path) v=list[v-1];
                list.swap(path);
                return true;
            }
            bool forced=true;
            for (U i=2;i<=n;++i) forced&=weight[i-1][i]!=0;
            if (forced) return false;
            struct State { U gain,prev; };
            const U all=(1u<<n)-1;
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
            U node[limit+1]{};
            for (U i=1;i<=n;++i) node[i]=list[i-1];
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
Cost current(FunctionBody &body,bool full=false) {
    Cost cost;
    auto count=[&](const BodyRow &r) {
        if (r.kind==Kind::Text) {
            cost.jumps+=r.text.starts_with("goto L");
            cost.transfers+=r.text=="break" || r.text=="continue";
        } else if (r.op && r.op->destination && !r.has_action() && (full || !r.compact_exit()) &&
                   !r.op->guard && !r.op->loop_latch && r.region==Form::None &&
                   (r.conditional() || r.op->ins.meta.category==ZYDIS_CATEGORY_UNCOND_BR)) ++cost.jumps;
        if (r.region==Form::BreakIf || r.region==Form::BreakUnless || r.region==Form::ContinueIf)
            ++cost.transfers;
    };
    const auto size=body.view_size(!full);
    for (std::size_t i=0;i<size;++i) {
        const auto &r=body.view_at(!full,i);
        cost.line(r.indented);
        count(r);
        if (!full && r.has_action()) count(body.compact_at(r.inline_action-1));
    }
    return cost;
}

struct Loop { unsigned head=none,exit=none; };
// Price both the guard and nested forms of every decision. The same
// region can appear with its natural continuation or with a required
// transfer. Cache those cases; do not enumerate whole-function layouts.
struct Planner {
    enum Decision : unsigned char { Nested=0, GuardNo=2, GuardYes=3 };
    static constexpr unsigned levels=layout_levels,inf=1u<<26;
    using Score=std::array<unsigned,levels+1>;
    struct State {
        unsigned next=none,exit=none,prev=none;
        Score cost{};
        std::array<Decision,levels> choice{};
        unsigned through=0;
    };
    const Graph &g;
    const unsigned jump_price;
    std::vector<unsigned> head;
    std::vector<State> table;
    bool valid=true;

    explicit Planner(const Graph &graph,unsigned price=160):g(graph),jump_price(price),head(g.blocks.size(),none) {
        table.reserve(4*g.blocks.size());
    }
    unsigned lookup(unsigned v,unsigned next,unsigned exit) const {
        for (auto i=head[v];i!=none;i=table[i].prev) {
            const auto &s=table[i];
            if (s.next==next && s.exit==exit) return i;
        }
        return none;
    }
    const State *get(unsigned v,unsigned next,unsigned exit,unsigned depth) const {
        const auto i=lookup(v,next,exit);
        return i!=none && depth<=table[i].through ? &table[i] : nullptr;
    }
    // A line gets more expensive below three levels. Long sequences
    // should still be able to use a short guard and stay at the margin.
    static unsigned line(unsigned depth) {
        constexpr unsigned weight[levels]{8,10,12,14,17,22,29,38};
        return weight[depth];
    }
    // A continuation stays at its parent's level. A loop body or
    // conditional arm adds at most one. Score only reachable depths,
    // extending a memoized interval if a second path needs more of it.
    const State *build(unsigned v,unsigned next,unsigned exit,unsigned nest=0,unsigned through=0) {
        if (!valid || nest>160) {
            valid=false;
            return nullptr;
        }
        auto index=lookup(v,next,exit);
        unsigned begin=0;
        if (index!=none) {
            if (table[index].through>=through) return &table[index];
            begin=table[index].through+1;
        } else {
            // The cap also keeps references into the reserved table stable.
            if (table.size()>=4*g.blocks.size()) {
                valid=false;
                return nullptr;
            }
            index=static_cast<unsigned>(table.size());
            auto &created=table.emplace_back();
            created.next=next;
            created.exit=exit;
            created.prev=head[v];
            head[v]=index;
            created.cost[levels]=inf;
        }
        const auto &b=g.blocks[v];
        auto &s=table[index];
        s.through=through;
        if (b.no==none && !b.header && b.joins.empty() && b.after.empty() && !b.own_yes) {
            const bool transfer=b.yes!=none && b.yes!=next;
            const auto count=b.end-b.first+transfer;
            const auto cost=!transfer || g.shortcut(b.yes) ? 0u : b.yes==exit || b.yes==b.loop ? 3u : jump_price;
            for (unsigned level=begin;level<=through;++level) s.cost[level]=count*line(level)+cost;
            return &s;
        }
        auto continuation=[&](const std::vector<unsigned> &children,unsigned &tail,unsigned out,unsigned top) {
            Score sum{};
            for (auto it=children.rbegin();it!=children.rend();++it) {
                const auto u=*it;
                const auto *piece=build(u,tail,out,nest+1,top);
                if (!piece) break;
                for (unsigned d=begin;d<=top;++d) sum[d]=std::min(inf,sum[d]+piece->cost[d]);
                tail=u;
            }
            return sum;
        };
        auto after=continuation(b.after,next,exit,through);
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
        const auto top=std::min(levels-1,through+unsigned(b.header));
        const auto arm_top=std::min(levels-1,top+unsigned(no!=none));
        const auto joins=continuation(b.joins,next,loop.exit,top);
        const State *arm[2]{},*cut[2]{};
        if (b.owns(yes)) arm[0]=build(yes,next,loop.exit,nest+1,arm_top);
        if (b.owns(no)) arm[1]=build(no,next,loop.exit,nest+1,arm_top);
        if (arm[0] && arm[1]) {
            cut[0]=build(yes,none,loop.exit,nest+1,arm_top);
            cut[1]=build(no,none,loop.exit,nest+1,arm_top);
        }
        if (!valid) return nullptr;
        auto jump=[&](unsigned to) {
            if (g.shortcut(to)) return 0u;
            return to==loop.exit || to==loop.head ? 3u : jump_price;
        };
        const auto count=b.end-b.first;
        for (unsigned level=begin;level<=through;++level) {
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
using Item=schedule_detail::LayoutItem;
using Line=schedule_detail::LayoutLine;
struct Layout {
    const Graph &g;
    std::vector<Line> lines;
    std::vector<std::uint8_t> marked,seen;
    Cost cost;
    unsigned returns=0;
    std::vector<unsigned> paid;
    bool valid=true,widen=false,inlined=false;
    unsigned budget;
    unsigned span,limit=none;
    const Planner *plans=nullptr;
    bool lexical_cases=false;
    bool flatter_loops=false,tight_guards=false;

    Layout(const Graph &graph,unsigned length):g(graph),marked(g.blocks.size()),seen(g.blocks.size()),
            budget(16*static_cast<unsigned>(g.blocks.size())),span(length) {
        lines.reserve(g.steps.size()+g.blocks.size());
    }
    void put(Item item,unsigned pos,unsigned depth,Form form=Form::None,unsigned target=none) {
        lines.push_back({item,pos,depth,form,target});
        if (depth>=layout_levels) valid=false;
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
            if (g.shortcut(to)) ++returns;
            else if (cost.jumps-returns>limit) valid=false;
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
        if (g.post && g.post->dominates(follow,arm)) return true;
        for (auto u:g.blocks[follow].pred) {
            if (!budget) return true;
            --budget;
            if (g.dom->dominates(arm,u)) return true;
        }
        return false;
    }

    // Only independently entered, private table arms can be written as
    // cases. Keep their common continuation in its surrounding scope.
    bool switch_arms(const Block &b,unsigned next,unsigned depth,Loop loop,unsigned nest) {
        if (!lexical_cases || b.table==none || b.header || depth>=g.ordered_depth) return false;
        const auto &table=g.tables[b.table];
        if (table.first<b.first || table.first>b.tail || table.tail!=b.tail) return false;
        const auto source=g.steps[b.first].block;
        std::vector<bool> cases(g.blocks.size());
        for (auto v:table.targets) {
            const auto &arm=g.blocks[v];
            if (arm.parent!=source || arm.pred.size()!=1 || arm.pred.front()!=source) return false;
            cases[v]=true;
        }
        std::vector<unsigned> continuation;
        for (auto v:b.joins) if (!cases[v]) continuation.push_back(v);
        const auto follow=continuation.empty() ? next : continuation.front();
        for (auto i=b.first;i<table.first;++i) put(Item::Copy,i,depth);
        put(Item::Switch,b.tail,depth);
        lines.back().dispatch=b.table;
        for (auto v:table.targets) {
            emit(v,follow,depth+1,{none,follow},nest+1,b.table);
            if (reaches(v,follow)) {
                ++cost.transfers;
                put(Item::CaseBreak,g.blocks[v].tail,depth+1);
            }
        }
        for (auto target:table.external) {
            put(Item::ExternalCase,b.tail,depth+1,Form::None,target);
            lines.back().dispatch=b.table;
            put(Item::ExternalJump,b.tail,depth+1,Form::None,target);
            lines.back().dispatch=b.table;
        }
        put(Item::Close,b.tail,depth);
        sequence(continuation,next,depth,loop,nest);
        return true;
    }

    // Private successors can be placed in the arms. Joins stay in their
    // common dominator's scope, in topological order, and are emitted once.
    void branch(const Block &b,unsigned next,unsigned depth,Loop loop,unsigned nest,bool pretest,Planner::Decision hint) {
        if (switch_arms(b,next,depth,loop,nest)) return;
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
        } else if (left && right && depth>=g.ordered_depth) {
            // Place a terminal arm before the arm that reaches the join.
            // Its terminal edge cannot need another leap over that arm.
            const bool taken_first=!reaches(yes,follow) && reaches(no,follow);
            transfer(b.tail,taken_first ? no : yes,depth,loop,taken_first ? Form::If : Form::Taken);
            emit(taken_first ? yes : no,none,depth,loop,nest+1);
            emit(taken_first ? no : yes,follow,depth,loop,nest+1);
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
            const bool loop_guard=flatter_loops && depth+2>=g.ordered_depth && g.contains_loop[arm];
            const bool flat=depth>=g.ordered_depth || loop_guard || (plans ? hint!=Planner::Nested :
                g.shortcut(other) || depth>=5 || weight>span || (weight>8 && (other==loop.head || other==loop.exit)));
            if (!plans && other==follow && depth<5 && weight>span && weight<=384 &&
                !g.shortcut(other) && other!=loop.head && other!=loop.exit) widen=true;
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

    bool post_test(std::size_t start,unsigned head,unsigned exit) const {
        const auto tail=lines.back().pos;
        // A separate flag producer and branch need equal indentation
        // for the later flag pass to fold them into a single test.
        const bool separate=g.steps[tail].compound==none && !g.row(tail).op->comparisons;
        unsigned prefix=0;
        for (auto i=start+1;i+1<lines.size();++i) {
            const auto &line=lines[i];
            if (line.item==Item::Label) continue;
            // A continue in a do loop would start evaluating the latch.
            // An earlier break still leaves without evaluating it. Keep
            // the first test (possibly with one preceding input) available
            // to loop_test for recovering a while condition.
            if (line.item==Item::Continue && line.target==head) return false;
            if (line.item==Item::Break && line.target==exit && (prefix<2 || separate)) return false;
            ++prefix;
        }
        return true;
    }

    void emit(unsigned v,unsigned next,unsigned depth,Loop loop,unsigned nest,unsigned dispatch=none) {
        if (!valid || depth>=layout_levels || nest>160 || seen[v]) { valid=false; return; }
        seen[v]=true;
        const auto &b=g.blocks[v];
        const auto *state=plans ? plans->get(v,next,loop.exit,depth) : nullptr;
        if (plans && !state && g.ordered.empty()) { valid=false; return; }
        const auto hint=state ? state->choice[depth] : Planner::Nested;
        if (b.case_entry) marked[v]=true;
        put(dispatch==none ? Item::Label : Item::Case,b.first,depth,Form::None,v);
        lines.back().dispatch=dispatch;
        if (!b.header) {
            branch(b,next,depth,loop,nest,false,hint);
            return;
        }
        const auto exit=b.after.empty() ? next : b.after.front();
        if (depth>=g.ordered_depth) {
            // At the display depth limit this loop retains its explicit
            // back edges. Only a lexically enclosing loop owns break or
            // continue in the emitted code.
            branch(b,exit,depth,loop,nest,false,hint);
            sequence(b.after,next,depth,loop,nest);
            return;
        }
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
                post_test(start,v,exit)) {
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

    // An edge that skips a private terminal arm can test the inverse
    // condition around that arm. The surrounding loop still owns its
    // break or continue, and the landing remains if another edge uses it.
    void guard_exits() {
        if (g.ordered.empty()) return;
        std::vector<Line> guarded;
        std::vector<bool> landings;
        for (std::size_t i=0;i<lines.size();) {
            const auto &head=lines[i];
            if (head.item==Item::Goto &&
                (head.form==Form::If || head.form==Form::Taken)) {
                auto at=i+1;
                while (at<lines.size() && lines[at].level==head.level && lines[at].item==Item::Copy &&
                       g.steps[lines[at].pos].kind==StepKind::Action) ++at;
                if (at+1<lines.size() && lines[at].level==head.level && lines[at].form==Form::None &&
                    (lines[at].item==Item::Break || lines[at].item==Item::Continue ||
                     (lines[at].item==Item::Copy && g.steps[lines[at].pos].kind==StepKind::Stop)) &&
                    lines[at+1].item==Item::Label && lines[at+1].target==head.target &&
                    lines[at+1].level==head.level) {
                    if (head.level>=g.ordered_depth) {
                        tight_guards=true;
                        if (!guarded.empty()) guarded.push_back(head);
                        ++i;
                        continue;
                    }
                    if (guarded.empty()) {
                        guarded.reserve(lines.size());
                        guarded.insert(guarded.end(),lines.begin(),lines.begin()+i);
                        landings.resize(g.blocks.size());
                    }
                    const auto form=head.form==Form::If ? Form::Taken : Form::If;
                    guarded.emplace_back(Item::Test,head.pos,head.level,form);
                    for (++i;i<=at;++i) {
                        guarded.push_back(lines[i]);
                        ++guarded.back().level;
                    }
                    guarded.emplace_back(Item::Close,head.pos,head.level);
                    landings[head.target]=true;
                    --cost.jumps;
                    continue;
                }
            }
            if (!guarded.empty()) guarded.push_back(head);
            ++i;
        }
        if (guarded.empty()) return;
        for (const auto &line:guarded) if (line.item==Item::Goto) landings[line.target]=false;
        std::erase_if(guarded,[&](const Line &line) {
            return line.item==Item::Label && line.target && landings[line.target] && !g.blocks[line.target].case_entry;
        });
        lines=std::move(guarded);
    }

    // At this point all incoming edges are known. An else containing
    // exactly one if can share its braces, unless a jump needs the label
    // immediately before that if. Keep the condition's own address.
    void simplify() {
        std::erase_if(lines,[&](const Line &l){return l.item==Item::Label && !marked[l.target];});
        guard_exits();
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
            unsigned ends[layout_levels+1]{};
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
        if (plans || span>96) limit=std::min(max_jumps,old.jumps ? old.jumps-1 : 0u);
        emit(0,none,0,{},0);
        // The shared operations are printed once, just after the saves.
        // A landing RET is needed only if an edge still falls through.
        cost.jumps-=returns;
        if (!valid || cost.jumps>max_jumps || (cost.jumps && cost.jumps>=old.jumps) ||
            std::find(seen.begin(),seen.end(),std::uint8_t{0})!=seen.end()) return false;
        simplify();
        if (returns) {
            paid.resize(g.restores.size());
            for (const auto &l:lines) if (l.item==Item::Goto && g.shortcut(l.target))
                ++paid[g.blocks[l.target].shortcut];
            ++cost.lines;
            for (unsigned i=0;i<paid.size();++i) {
                const auto &site=g.restores[i];
                const auto &b=g.blocks[site.block];
                if (paid[i]>b.pred.size()) return false;
                cost.lines-=b.tail-site.first;
                if (!paid[i]) continue;
                --cost.lines; // the branch label
                if (paid[i]==b.pred.size()) cost.lines-=1+site.first-b.first;
            }
        }
        // Even without jumps there may be nested alternatives or
        // repeated assignments. Demand a shorter, no deeper body.
        if (!old.jumps && (cost.lines+2>old.lines || cost.depth>old.depth)) return false;
        return cost.score()<old.score();
    }

    // A test merged into a compound expression can have fewer graph
    // edges than original branches. Check a private, contiguous terminal
    // directly when the earlier address-ordered pass left it in place.
    bool local_return(const Block &b) const {
        if (!g.code.bound || g.code.inferred || !g.tables.empty() || b.shared ||
            b.case_entry || b.first+1<b.tail || b.end!=b.tail+1) return false;
        const auto &ret=g.row(b.tail);
        if ((ret.kind!=Kind::Statement && ret.kind!=Kind::ReturnValue) ||
            ret.bare_exit || ret.saved_input || ret.count!=1 || ret.compact_count!=1 || !ret.op) return false;
        const auto &ins=ret.op->ins;
        if (ins.mnemonic!=ZYDIS_MNEMONIC_RET || ins.operand_width!=64 ||
            ins.meta.branch_type!=ZYDIS_BRANCH_TYPE_NEAR || ins.operand_count_visible ||
            ins.raw.prefix_count || ret.op->names) return false;
        return b.first==b.tail || (!ret.op->incoming && !g.status(b).empty());
    }

    // A private assignment can fall through to (or jump to) the
    // verified restore. Show that write before the shared actions.
    bool forwarded(const Block &b) const {
        if (!returns || b.no!=none || b.first+1!=b.end || b.case_entry || b.shared ||
            !g.shortcut(b.yes)) return false;
        const auto &ret=g.blocks[b.yes];
        return ret.first==g.restores[ret.shortcut].first &&
               !g.status(g.row(b.first),g.row(ret.tail),g.result_source).empty();
    }

    // Keep the decision graph intact while recovering short-circuit
    // expressions. Once the layout is settled, an explicit transfer to
    // a proven write/return pair can carry that status directly. Retain
    // a shared landing site if a case or a fallthrough still enters it.
    void inline_status(std::span<const FunctionBody::Cleanup> exits) {
        if (inlined || !cost.jumps) return;
        inlined=true;
        std::vector<unsigned> terminal(exits.empty() ? 0 : g.body.rows.size(),none),jumps(g.blocks.size());
        std::vector<std::uint8_t> dead;
        for (const auto &exit:exits)
            terminal[exit.write]=static_cast<unsigned>(exit.ret);
        for (const auto &l:lines) if (l.item==Item::Goto) ++jumps[l.target];
        bool found=false;
        for (unsigned v=0;v<jumps.size();++v) {
            if (!jumps[v]) continue;
            const auto &b=g.blocks[v];
            const auto id=g.id(b.first);
            const bool last=b.end==b.first+1 || b.end==b.first+2;
            const bool cleanup=last && id<terminal.size() && terminal[id]==g.id(b.end-1);
            if (!v || g.shortcut(v) || !last || (!b.case_entry && jumps[v]>b.pred.size()) ||
                (b.yes==none ? !cleanup && !local_return(b) : !forwarded(b))) {
                jumps[v]=0;
                continue;
            }
            found=true;
            if (!b.case_entry && jumps[v]==b.pred.size()) {
                if (dead.empty()) dead.resize(g.steps.size());
                dead[b.first]=dead[b.tail]=1;
            }
        }
        if (!found) return;
        for (auto &l:lines) {
            if (!dead.empty() && dead[l.pos] && (l.item==Item::Copy ||
                ((l.item==Item::Goto || l.item==Item::Break) && l.form==Form::None && g.shortcut(l.target)))) {
                if (l.item==Item::Break) --cost.transfers;
                l.item=Item::Omit;
                --cost.lines;
                cost.indent-=l.level;
            }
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

    bool keeps_transfers() const {
        if (!g.choices.empty()) {
            const auto copies=std::ranges::count_if(lines,[&](const auto &line) {
                return line.item==Item::Copy && g.steps[line.pos].kind==StepKind::Choice;
            });
            if (static_cast<std::size_t>(copies)!=g.choices.size()) return false;
        }
        if (g.code.transfers.empty()) return true;
        // A cheaper layout must not delete, combine or duplicate an
        // annotated indirect instruction. Check only the winning layout.
        std::vector<std::uint32_t> retained;
        retained.reserve(g.code.transfers.size());
        for (const auto &line:lines) {
            if (line.item!=Item::Copy) continue;
            const auto &r=g.row(line.pos);
            if (!r.op) continue;
            auto ip=r.rva;
            if (r.kind==Kind::CallSetup) {
                // The row starts at the first argument write. render_call_site
                // appends the note at the actual transfer, after all writes.
                // Do not credit any other note in the intervening range.
                const auto &ops=g.code.ops;
                const auto call=std::ranges::next(ops.find(ip),r.count,ops.end());
                if (call==ops.end() || &call->second!=r.op) return false;
                ip=call->first;
            }
            if (g.code.transfers.contains(ip)) retained.push_back(ip);
            // A full guard can still own an original indirect action. Its
            // verified PC differs from the guard's comparison address.
            if (r.conditional() && r.op->inline_guard && !g.embedded_transfers.empty()) {
                const auto embedded=std::ranges::lower_bound(g.embedded_transfers,line.pos,{},
                    [](const auto &entry) {return entry.first;});
                if (embedded!=g.embedded_transfers.end() && embedded->first==line.pos)
                    retained.push_back(embedded->second);
            }
        }
        if (retained.size()!=g.code.transfers.size()) return false;
        std::sort(retained.begin(),retained.end());
        return std::equal(retained.begin(),retained.end(),g.code.transfers.begin(),
                          [](auto ip,const auto &note){return ip==note.first;});
    }

    // One last alternative on the winning graph only. A stronger bias
    // against explicit jumps can expose a shared continuation, but also
    // generate a deeply nested ladder. Require an actual improvement
    // after simplifying both layouts, with no extra depth or lines.
    void refine(Cost old,std::span<const FunctionBody::Cleanup> exits) {
        if (!cost.jumps || !old.jumps || !cost.depth) return;
        Planner planner(g,256);
        const auto *state=planner.build(0,none,none);
        if (!state || state->cost[0]>=Planner::inf) return;
        Layout other(g,0);
        other.plans=&planner;
        other.marked[0]=g.code.ops.begin()->second.non_branch_entry;
        if (!other.improve(old,cost.jumps)) return;
        other.inline_status(exits);
        const auto c=other.cost;
        if (c.jumps>cost.jumps || c.depth>cost.depth || c.lines>cost.lines ||
            c.indent>cost.indent || c.score()>=cost.score() || !other.keeps_transfers()) return;
        lines.swap(other.lines);
        paid.swap(other.paid);
        returns=other.returns;
        inlined=other.inlined;
        cost=c;
    }

    void commit(std::size_t keep) const {
        auto &body=g.body;
        // The structured layout has already beaten a branch-heavy view.
        // A few delimiters should not force it back to raw instructions.
        body.prefer_assembly=false;
        body.choice_layout=!g.choices.empty();
        body.alternatives.resize(keep);
        body.compact_rows.clear();
        body.compact_rows.reserve(cost.lines);
        auto add=[&](BodyRow r) {
            const auto id=body.rows.size()+body.alternatives.size();
            body.alternatives.push_back(std::move(r));
            return id;
        };
        // Remap only the rows a winning graph has actually combined.
        // A later dispatch layout can still discard all these alternatives.
        std::vector<std::size_t> revised;
        if (!g.duplicates.empty()) {
            revised.assign(g.steps.size(),SIZE_MAX);
            for (const auto &[pos,other]:g.duplicates) {
                auto &slot=revised[pos];
                if (slot==SIZE_MAX) slot=add(g.row(pos));
                body.include_source(body.compact_at(slot),g.id(other));
            }
        }
        const auto row_id=[&](unsigned pos) {
            return !revised.empty() && revised[pos]!=SIZE_MAX ? revised[pos] : g.id(pos);
        };
        const auto row=[&](unsigned pos)->const BodyRow & { return body.compact_at(row_id(pos)); };
        std::vector<std::uint8_t> skip;
        if (returns) {
            skip.resize(g.steps.size());
            for (unsigned i=0;i<paid.size();++i) {
                const auto &site=g.restores[i];
                const auto &b=g.blocks[site.block];
                const bool all=paid[i] && paid[i]==b.pred.size();
                std::fill(skip.begin()+(all ? b.first : site.first),skip.begin()+b.tail+all,1);
            }
        }
        bool inserted=false;
        for (std::size_t i=0;i<lines.size();++i) {
            const auto &l=lines[i];
            if (returns) {
                if (l.item==Item::Label && g.shortcut(l.target)) continue;
                if (l.item==Item::Copy && skip[l.pos]) continue;
                if (!inserted && l.item!=Item::Omit && g.row(l.pos).rva>=g.after_prologue) {
                    inserted=true;
                    const auto ip=g.row(g.restores.front().first).rva;
                    BodyRow restore{.rva=ip,.kind=Kind::Text,.op=nullptr,.text=g.on_ret};
                    if (body.track_sources)
                        for (const auto &site:g.restores)
                            for (auto j=site.first;j<g.blocks[site.block].tail;++j)
                                body.include_source(restore,row_id(j));
                    body.compact_rows.push_back(add(std::move(restore)));
                }
            }
            const auto level=static_cast<std::uint8_t>(l.level);
            if (l.item==Item::Omit) continue;
            if (l.item==Item::Copy && g.steps[l.pos].kind==StepKind::Choice) {
                const auto &choice=g.choices[g.steps[l.pos].compound];
                auto text=[&](unsigned at,unsigned indent,std::string value,std::span<const unsigned> steps={}) {
                    BodyRow r{.rva=at,.kind=Kind::Text,.indented=static_cast<std::uint8_t>(indent),
                              .op=nullptr,.text=std::move(value)};
                    if (body.track_sources) for (auto step:steps) body.include_source(r,row_id(step));
                    body.compact_rows.push_back(add(std::move(r)));
                };
                text(g.row(l.pos).rva,level,"switch ("+std::string(ZydisRegisterGetString(choice.selector))+") {",
                     choice.tests);
                for (const auto &arm:choice.arms) {
                    const auto &first=g.row(choice.actions[arm.begin]);
                    auto key=std::to_string(arm.key)+" =>";
                    if (arm.end==arm.begin+2) {
                        auto update=dispatch_update(g.image,g.code,first,g.row(choice.actions[arm.begin+1]));
                        if (!update.empty()) {
                            text(first.rva,level+1,key+" "+update,std::span(choice.actions).subspan(arm.begin,2));
                            continue;
                        }
                    }
                    text(first.rva,level+1,std::move(key));
                    for (unsigned j=arm.begin;j<arm.end;++j) {
                        auto action=row(choice.actions[j]);
                        action.indented=level+2;
                        body.compact_rows.push_back(add(std::move(action)));
                    }
                }
                text(g.row(g.steps[l.pos].yes).rva,level,"}");
                continue;
            }
            if (l.item==Item::Copy && level==g.row(l.pos).indented) {
                body.compact_rows.push_back(row_id(l.pos));
                continue;
            }
            const auto ip=g.row(l.pos).rva;
            BodyRow r{.rva=ip,.kind=Kind::Text,.indented=level,.op=nullptr,.text={}};
            switch (l.item) {
            case Item::Copy: r=row(l.pos); break;
            case Item::Label:
                r.rva=g.blocks[l.target].ip;
                r.text="L"+hex_rva(r.rva)+":";
                break;
            case Item::Goto:
                if (g.shortcut(l.target)) {
                    const auto &exit=g.blocks[l.target];
                    const auto &site=g.restores[exit.shortcut];
                    if (exit.first!=site.first) body.include_source(r,row_id(exit.first));
                    body.include_source(r,row_id(exit.tail));
                    r.text=site.action;
                } else r.text="goto L"+hex_rva(g.blocks[l.target].ip);
                break;
            case Item::Status: {
                const auto &exit=g.blocks[l.target];
                const auto &write=g.row(exit.first);
                if (exit.yes==none && exit.end==exit.first+1) r.text=compact_operation(g.image,g.code,body,write);
                else if (exit.yes==none) r.text=g.row(exit.tail).result_bits ? g.status(exit) : status_return(write);
                else r.text=g.status(write,g.row(g.blocks[exit.yes].tail),g.result_source);
                r.saved_input=write.saved_input;
                body.include_source(r,row_id(exit.first));
                const auto last=exit.yes==none ? exit.tail : g.blocks[exit.yes].tail;
                if (last!=exit.first) body.include_source(r,row_id(last));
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
            if (body.track_sources && r.source_rows && g.steps[l.pos].kind==StepKind::Jump)
                body.include_source(r,row_id(l.pos));
            const auto pair=g.steps[l.pos].compound;
            if (body.track_sources && (l.chained || l.form!=Form::None)) {
                if (pair!=none && g.steps[l.pos].kind==StepKind::Test) {
                    for (auto step:g.predicates[pair].sources) body.include_source(r,row_id(step));
                } else if (l.chained) body.include_source(r,row_id(l.pos));
            }
            if (pair!=none && g.steps[l.pos].kind==StepKind::Test && (l.chained || l.form!=Form::None))
                for (auto test:g.predicates[pair].calls) {
                    const auto site=g.row(test).predicate_call(g.code,&g.row(test-1));
                    body.project_call(r,site,g.id(test-1),g.id(test));
                }
            if (l.item==Item::Test && !l.chained && (l.form==Form::If || l.form==Form::Taken) &&
                i+4<lines.size() && lines[i+1].item==Item::Copy && lines[i+2].item==Item::Else &&
                lines[i+3].item==Item::Copy && lines[i+4].item==Item::Close &&
                lines[i+2].level==level && lines[i+4].level==level &&
                g.steps[lines[i+1].pos].kind!=StepKind::Choice && g.steps[lines[i+3].pos].kind!=StepKind::Choice) {
                const auto &left=g.row(lines[i+1].pos),&right=g.row(lines[i+3].pos);
                const auto *pred=pair==none ? nullptr : &g.predicates[pair];
                r.text=register_choice(g.image,g.code,g.row(l.pos),left,right,l.form==Form::Taken,
                                       pred ? pred->expr : nullptr);
                if (!r.text.empty()) {
                    r.saved_input=left.saved_input || right.saved_input || (pred ? pred->saved : g.row(l.pos).saved_input);
                    if (!pred) body.include_source(r,row_id(l.pos));
                    body.include_source(r,row_id(lines[i+1].pos));
                    body.include_source(r,row_id(lines[i+3].pos));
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
                // Retain the generated guard form for single-action
                // compaction without parsing an expression as text.
                if (!latch && !loop && l.item==Item::Test) r.region=Form::If;
                r.saved_input|=cond.saved;
                r.text=(latch ? "} while (" : loop ? "while (" : "if (")+cond.expr[positive]+
                    (latch ? ")" : l.item==Item::Test ? ") {" : ") "+r.text);
            } else if (l.form!=Form::None) {
                const auto action=l.item==Item::Test ? 0u : static_cast<unsigned>(add(std::move(r))+1);
                r=row(l.pos);
                r.text.clear();
                r.structure(l.form);
                r.inline_action=action;
            }
            r.indented=level;
            body.compact_rows.push_back(add(std::move(r)));
        }
    }
};
template<class Accept>
std::optional<Layout> choose(Graph &graph,unsigned root,Cost &old,Accept accept,
                             std::span<const FunctionBody::Cleanup> exits) {
    if (!graph.partition(root) || !graph.organize()) return {};
    const auto &code=graph.code;
    const bool compact=graph.ordered.empty();
    if (compact && (old.jumps || old.depth>=3)) graph.find_epilogue();
    if (!compact) graph.ordered_joins();
    Layout best(graph,96);
    best.marked[0]=code.ops.begin()->second.non_branch_entry;
    bool changed=best.improve(old) && accept(best);
    bool widen=best.widen;
    auto consider=[&](unsigned span,bool private_arms=false,bool lexical_cases=false,bool flatter_loops=false) {
        std::optional<Planner> planner;
        Layout other(graph,span);
        other.lexical_cases=lexical_cases;
        other.flatter_loops=flatter_loops;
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
        if (!better || !accept(other)) return;
        if (flatter_loops && other.cost.jumps>=best.cost.jumps) return;
        if (private_arms && changed) {
            if (compact) other.inline_status(exits);
            const auto &a=other.cost,&b=best.cost;
            if (a.jumps>b.jumps) return;
            // One guard and its close per saved jump. Avoid burying a
            // long suffix under new levels to remove a short transfer.
            const auto saved=b.jumps-a.jumps;
            if (a.depth>b.depth+1 || a.lines>b.lines+2*saved || a.indent>b.indent+8*saved) return;
        }
        // Keep a compact, fully structured function if at most one
        // extra level eliminates the last explicit jump.
        const auto structured=[](Cost a,Cost b) {
            return !a.jumps && b.jumps && a.depth<=5 && a.depth<=b.depth+1 && a.lines<=b.lines+2;
        };
        // A switch competes with the ordinary layout on visible jumps
        // first. Keep a shorter candidate that also removes jumps even
        // when its long, straight-line arms pay more for indentation.
        const bool fewer=!graph.choices.empty() && other.cost.jumps<best.cost.jumps &&
                         other.cost.lines<=best.cost.lines && other.cost.depth<=5;
        if (changed && !fewer && !structured(other.cost,best.cost) &&
            (structured(best.cost,other.cost) || best.cost.score()<=other.cost.score() ||
             ((!span || best.returns || other.returns) && best.cost.jumps<other.cost.jumps))) return;
        best.lines.swap(other.lines);
        best.returns=other.returns;
        best.inlined=other.inlined;
        best.paid.swap(other.paid);
        best.cost=other.cost;
        best.tight_guards=other.tight_guards;
        changed=true;
    };
    if (!compact && !graph.tables.empty()) consider(96,false,true);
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
        std::vector<unsigned> late,inner;
        if ((!changed || best.cost.jumps) && graph.local_exits(late,inner)) {
            graph.prioritize();
            consider(0);
        }
        if ((!changed || best.cost.jumps) && !late.empty()) {
            graph.place_exits(late);
            graph.prioritize();
            consider(0);
        }
        if ((!changed || best.cost.jumps) && graph.large_joins && graph.prioritize(true)) consider(0);
        if (!inner.empty() && (!changed || best.cost.jumps)) {
            // Refinement uses the current loop membership. Preserve its
            // best result before moving any exit across the loop boundary.
            if (changed && compact) {
                best.inline_status(exits);
                best.refine(old,exits);
            }
            if (!changed || best.cost.jumps) {
                graph.place_exits(inner);
                graph.prioritize();
                consider(0,true);
            }
        }
    }
    if (!changed) return {};
    if (!compact && best.tight_guards && best.cost.jumps && graph.contains_loop.front()) {
        // An explicit pre-loop guard can save more transfers inside the
        // loop by making room for its private breaks at the same depth cap.
        const auto lexical=std::ranges::any_of(best.lines,[](const auto &line) {return line.item==Item::Switch;});
        consider(96,false,lexical,true);
    }
    // One physical epilogue saves no repeated restores. Its shared rule
    // belongs near the top, so price that text before displacing useful
    // rows. Reuse the partition, expression cache and successor order.
    if (best.returns && graph.restores.size()==1) {
        auto &shortcut=graph.blocks[graph.restores.front().block].shortcut;
        const auto saved=std::exchange(shortcut,none);
        Layout ordinary(graph,96);
        ordinary.marked[0]=code.ops.begin()->second.non_branch_entry;
        if (ordinary.improve(old,best.cost.jumps)) {
            ordinary.inline_status(exits);
            ordinary.refine(old,exits);
            const auto &a=ordinary.cost,&b=best.cost;
            const auto cost=b.score()+graph.on_ret.size()/2;
            if (a.jumps<=b.jumps && a.score()<=cost && ordinary.keeps_transfers()) return ordinary;
        }
        shortcut=saved;
    }
    return best;
}

// Full rows keep the original expressions, flag witnesses and instructions.
// Only scheduling punctuation and explicit transfers are rematerialized.
bool commit_ordered(const Layout &layout,const schedule_detail::OrderedTopology &topology,
                    const ir::RowText &render) {
    const auto &g=layout.g;
    auto &body=g.body;
    std::vector<BodyRow> result;
    std::vector<Item> items;
    std::vector<FunctionBody::SourceLink> control_sources;
    std::map<std::uint32_t,unsigned> label_positions;
    result.reserve(layout.cost.lines);
    items.reserve(layout.cost.lines);
    std::vector<unsigned> visible(g.steps.size(),none);
    std::vector<unsigned> condition_owner;
    const auto source_edge=[&](BodyRow &row,std::uint32_t pc) {
        control_sources.push_back({pc,row.source_rows});
        row.source_rows=static_cast<std::uint32_t>(control_sources.size());
    };
    std::vector<std::map<std::uint32_t,std::string>> case_keys(g.tables.size());
    const auto collect_cases=[](auto &labels,const SwitchTable &table) {
        for (std::size_t i=0;i<table.targets.size();) {
            const auto first=i++;
            const auto target=table.targets[first];
            while (i<table.targets.size() && table.targets[i]==target) ++i;
            auto &keys=labels[target];
            if (!keys.empty()) keys+=",";
            keys+=std::to_string(first);
            if (i>first+1) keys+=".."+std::to_string(i-1);
        }
    };
    for (const auto &line:layout.lines) {
        if (line.item==Item::Omit) continue;
        const auto &original=g.row(line.pos);
        BodyRow r{.rva=original.rva,.kind=Kind::Text,.op=nullptr,.text={}};
        switch (line.item) {
        case Item::Copy: r=original; break;
        case Item::Test: break;
        case Item::Label:
            r.rva=g.blocks[line.target].ip;
            r.text="L"+hex_rva(r.rva)+":";
            break;
        case Item::Goto: r.text="goto L"+hex_rva(g.blocks[line.target].ip)+";"; break;
        case Item::Break: r.text="break;"; break;
        case Item::Continue: r.text="continue;"; break;
        case Item::Close: r.text="}"; break;
        case Item::Else: r.text="} else {"; break;
        case Item::Forever: r.text="while (true) {"; break;
        case Item::Do: r.text="do {"; break;
        case Item::Switch: {
            r=original;
            const auto &table=g.code.switches.at(r.rva);
            r.first_case=0;
            r.text="switch ("+table.selector+" at +0x"+hex_rva(table.compare)+") {";
            if (table.otherwise) r.text+=" /* default:+0x"+hex_rva(*table.otherwise)+" */";
            r.compact=false;
            collect_cases(case_keys[line.dispatch],table);
            break;
        }
        case Item::Case: case Item::ExternalCase: {
            r.rva=line.item==Item::Case ? g.blocks[line.target].ip : line.target;
            const auto &labels=case_keys[line.dispatch];
            const auto at=labels.find(r.rva);
            if (at==labels.end()) return false;
            auto keys=at->second;
            if (keys.find_first_of(",.")!=keys.npos) keys="["+keys+"]";
            r.text="case "+keys+": /* +0x"+hex_rva(r.rva)+" */";
            break;
        }
        case Item::ExternalJump: r.text="jump_to(image+0x"+hex_rva(line.target)+");"; break;
        case Item::CaseBreak: r.text="break;"; break;
        default: return false;
        }
        if (line.form!=Form::None) {
            auto action=std::move(r.text);
            r=original;
            r.text.clear();
            r.structure(line.form);
            const auto compound=g.steps[line.pos].compound;
            if (compound!=none) {
                const auto &test=g.predicates[compound];
                const bool take=line.form==Form::Taken || line.form==Form::WhileTaken || line.form==Form::Latch;
                const bool latch=line.form==Form::Latch || line.form==Form::LatchUnless;
                const bool loop=line.form==Form::While || line.form==Form::WhileTaken;
                r.text=(latch ? "} while (" : loop ? "while (" : line.chained ? "} else if (" : "if (")+
                       test.expr[take]+(latch ? ");" : action.empty() ? ") {" : ") "+action);
                r.compact=false;
                r.saved_input=test.saved;
                if (condition_owner.empty()) condition_owner.resize(g.steps.size(),none);
                for (auto position:test.sources) condition_owner[position]=line.pos;
            } else if (!action.empty() || line.chained) {
                auto predicate=render(r);
                if (!predicate.starts_with("if (") || !predicate.ends_with(") {")) return false;
                if (!action.empty()) predicate.replace(predicate.size()-1,1,action);
                r.text=line.chained ? "} else "+predicate : std::move(predicate);
                r.compact=false;
            }
        }
        r.source_rows=0;
        if (line.form==Form::None && (line.item==Item::Goto || line.item==Item::Break || line.item==Item::Continue)) {
            // A projected fall-through has no branch instruction of its
            // own. Do not attribute it to an ordinary action or to padding.
            const auto source=g.code.ops.find(topology.continuation_pc[line.pos]);
            if (source==g.code.ops.end()) return false;
            r.rva=source->first;
            const auto kind=source->second.ins.meta.category;
            source_edge(r,kind==ZYDIS_CATEGORY_COND_BR || kind==ZYDIS_CATEGORY_UNCOND_BR ? r.rva : none);
        } else if (line.item==Item::Case || line.item==Item::CaseBreak || line.item==Item::ExternalCase) {
            source_edge(r,none);
        } else if (line.item==Item::ExternalJump) {
            source_edge(r,original.rva);
        }
        if (line.item==Item::Copy || line.item==Item::Switch || line.form!=Form::None ||
            (g.steps[line.pos].kind==StepKind::Jump &&
             (line.item==Item::Goto || line.item==Item::Break || line.item==Item::Continue)))
            visible[line.pos]=static_cast<unsigned>(result.size());
        if (line.item==Item::Label || line.item==Item::Case)
            label_positions.emplace(r.rva,static_cast<unsigned>(result.size()));
        r.indented=line.level;
        result.push_back(std::move(r));
        items.push_back(line.item);
    }

    // Keep a removed jump on its control edge. A gate can own a private
    // bridge, and a closing marker can spell an arm's fall-through. When
    // the scheduled successor is simply adjacent, its physical landing
    // label carries the edge evidence without annotating an assignment.
    std::vector<std::pair<std::uint32_t,std::uint32_t>> sources;
    std::map<std::pair<unsigned,std::uint32_t>,BodyRow> inserted;
    auto work=schedule_detail::OrderedLayoutBudget::edges_per_instruction*g.steps.size();
    const auto preserve=[&](unsigned step,std::uint32_t source) {
        const auto ip=g.code.ops.find(source);
        if (ip==g.code.ops.end() || !ip->second.direct) return false;
        const auto real_target=*ip->second.direct;
        const auto bind_test=[&](unsigned test) {
            if (!condition_owner.empty() && condition_owner[test]!=none) test=condition_owner[test];
            if (visible[test]==none || !result[visible[test]].conditional()) return false;
            source_edge(result[visible[test]],source);
            return true;
        };
        auto before=visible[step];
        if (before!=none) {
            if ((items[before]==Item::Goto || items[before]==Item::Break || items[before]==Item::Continue) &&
                result[before].rva==source) return true;
            if (bind_test(step)) return true;
        } else if (step && g.steps[step].kind==StepKind::Skip && g.row(step-1).conditional() && bind_test(step-1)) {
            return true;
        }
        if (before==none && g.steps[step].block!=none) {
            const auto &block=g.blocks[g.steps[step].block];
            for (auto pos=step;pos>block.first && work && before==none;) {
                --work;
                before=visible[--pos];
            }
        }
        if (before!=none) for (auto pos=before+1;pos<result.size() && work;++pos,--work) {
            const auto item=items[pos];
            if (item==Item::Else || item==Item::Close || item==Item::CaseBreak ||
                ((item==Item::Label || item==Item::Case) && result[pos].rva==real_target)) {
                source_edge(result[pos],source);
                return true;
            }
            if (item!=Item::Label) break;
        }
        if (const auto label=label_positions.find(real_target);label!=label_positions.end()) {
            source_edge(result[label->second],source);
            return true;
        }
        auto landing=g.steps[step].yes;
        for (;landing<visible.size() && visible[landing]==none && work;--work) {
            const auto &s=g.steps[landing];
            if (s.kind!=StepKind::Jump && s.kind!=StepKind::Skip && g.row(landing).kind!=Kind::SwitchPage)
                return false;
            landing=s.yes;
        }
        if (landing>=visible.size() || visible[landing]==none) return false;
        const auto at=visible[landing];
        auto label=inserted.try_emplace({at,real_target},
            BodyRow{.rva=real_target,.kind=Kind::Text,.indented=result[at].indented,
                    .op=nullptr,.text="L"+hex_rva(real_target)+":"}).first;
        source_edge(label->second,source);
        return true;
    };

    if (!condition_owner.empty()) {
        NativeAnswer evidence;
        evidence.lines.emplace_back(NativeLine{});
        const auto include=[&](unsigned owner,unsigned i) {
            if (visible[owner]==none) return false;
            evidence.lines.back().has_sources=false;
            evidence.sources.clear();
            map_body_row(evidence,g.code,body,g.row(i),false,{});
            const auto &row=result[visible[owner]];
            for (auto pc:evidence.sources.front().rvas) sources.emplace_back(row.rva,pc);
            return true;
        };
        for (unsigned i=0;i<condition_owner.size();++i) {
            const auto owner=condition_owner[i];
            if (owner!=none && owner!=i && !include(owner,i)) return false;
        }
    }
    for (const auto &[step,ip]:topology.implicit_transfers) if (!preserve(step,ip)) return false;
    for (unsigned i=0;i<g.steps.size();++i) {
        const auto &r=g.row(i);
        if ((g.steps[i].kind==StepKind::Jump || g.steps[i].kind==StepKind::Skip) &&
            r.kind==Kind::Statement && r.op->ins.mnemonic==ZYDIS_MNEMONIC_JMP && !preserve(i,r.rva)) return false;
    }
    for (const auto &[at,ip]:sources) body.ordered_inputs[at].push_back(ip);
    if (!inserted.empty()) {
        std::vector<BodyRow> with_landings;
        with_landings.reserve(result.size()+inserted.size());
        auto label=inserted.begin();
        for (unsigned i=0;i<result.size();++i) {
            while (label!=inserted.end() && label->first.first==i)
                with_landings.push_back(std::move((label++)->second));
            with_landings.push_back(std::move(result[i]));
        }
        result=std::move(with_landings);
    }
    body.ordered_control_sources=std::move(control_sources);
    body.ordered_rows=std::move(result);
    return true;
}

// Layouts reference their input graph until the selected view is
// committed. Keep only alternatives that actually transform a path.
struct Layouts {
    std::optional<Graph> simple,plain,loads,unmerged,distinct,direct[6];
    template<class Accept>
    void try_graph(Graph &graph,unsigned root,Cost &old,std::span<const FunctionBody::Cleanup> exits,
                   std::optional<Layout> &best,Accept accept,std::optional<Graph> *alternate=nullptr) {
        // A shared tail can create an awkward join. Retain the original
        // graph only when there is an actual match and compare the layouts
        // before writing any output.
        bool updates=false;
        // A fallthrough across alignment can make two tests look alike.
        // If that match changes the graph, keep a second candidate with
        // just those tests separate. Both reuse the same resolved edges.
        const bool separate=!alternate;
        auto *before=graph.share_tests(root,simple,true,&updates,separate);
        if (alternate && graph.merged_aligned) alternate->emplace(*simple);
        if (before) {
            if (!updates) before->share_tests(root,plain,false,nullptr,separate);
            else if (auto *base=before->share_tests(root,loads,true,nullptr,separate))
                base->share_tests(root,plain,false,nullptr,separate);
        }
        // The last snapshot precedes every test merge. The first pass
        // has already measured it, including its direct-load variant.
        const bool skip_first=separate && !simple;
        if (separate && simple) {
            auto &original=plain ? plain : loads ? loads : simple;
            original.reset();
        }

        graph.group_choices(root,unmerged);
        graph.share_ends(root,distinct);
        auto consider=[&](Graph &candidate) {
            auto trial=choose(candidate,root,old,accept,exits);
            if (!trial) return;
            trial->inline_status(exits);
            if (!best || trial->cost.jumps<best->cost.jumps ||
                (trial->cost.jumps==best->cost.jumps && trial->cost.score()<=best->cost.score()))
                best.emplace(std::move(*trial));
        };
        auto &before_ends=distinct ? *distinct : graph;
        auto &before_groups=unmerged ? *unmerged : before_ends;
        Graph *options[]={&before_groups,simple ? &*simple : nullptr,plain ? &*plain : nullptr,
                          loads ? &*loads : nullptr,unmerged ? &before_ends : nullptr,distinct ? &graph : nullptr};
        static_assert(std::size(options)==std::extent_v<decltype(direct)>);
        for (unsigned i=skip_first;i<std::size(options);++i) {
            if (!options[i]) continue;
            options[i]->combine(root,direct[i]);
            consider(*options[i]);
            if (direct[i]) consider(*direct[i]);
        }
    }
};

void schedule(const Image &image,const FunctionCode &code,FunctionBody &body,bool go,Cost *result=nullptr,
              std::span<const FunctionBody::Cleanup> exits={}) {
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    // A project signature is a presentation hint. Only interior user
    // labels constrain the order of blocks. Notes follow physical PCs.
    const bool named_block=image.project && (image.legacy_text || std::ranges::any_of(code.ops,[&](const auto &p) {
        return p.first!=code.ops.begin()->first && !image.project->label(p.first).empty();
    }));
    const bool candidate=!go && code.has_targets && !named_block && !code.fragment && !code.windowed &&
        !code.overlap && code.local_branches_known() && size>=(body.split_entry ? 5u : 8u) && size<=16384;
    auto local=[&]() {
        // The local passes search contiguous address-ordered ranges.
        // A rotated function can still use the explicit successor graph.
        if (body.split_entry) return;
        compact_alternatives(image,code,body);
        compact_loops(image,code,body);
        if (!go) compact_joins(image,code,body);
    };
    if (!candidate) {
        local();
        if (result) *result=current(body);
        return;
    }
    const auto original=body.compact_rows;
    const auto keep=body.alternatives.size();
    auto old=current(body);
    bool pending=true;
    auto fallback=[&]() {
        if (!pending) return;
        pending=false;
        local();
        old=current(body);
        if (result) *result=old;
    };
    if (old.jumps<4) fallback();
    const auto check=body.split_entry ? code.ops.begin() : std::next(code.ops.begin());
    if ((!old.jumps && old.depth<2) || std::any_of(check,code.ops.end(),
        [](const auto &op){return op.second.non_branch_entry;})) return fallback();
    Graph graph{image,code,body,original,std::vector<Step>(size)};
    if (!graph.parse()) return fallback();
    Graph::Expressions expressions;
    graph.expressions=&expressions;
    const auto root=graph.link();
    if (root==none) return fallback();
    auto restored=schedule_detail::state_dispatch(image,code,body,original,graph.steps,root);
    std::optional<Graph> ungrouped;
    graph.group_dispatches(root,ungrouped);

    // Skip a second layout when the first viable plan eliminates at least
    // four jumps, halves the remainder and adds at most one level per
    // original line on average. For deep or marginal plans, compute the
    // local layout now and use its tighter bound for the remaining trials.
    auto accept=[&](Layout &trial) {
        if (!pending) return true;
        const auto &c=trial.cost;
        if (old.jumps>=2*c.jumps+4 && c.depth<=5 && c.indent<=old.indent+old.lines) {
            pending=false;
            return true;
        }
        fallback();
        // A pending jump to a plain return may disappear entirely. Charge
        // the visible transfer count when comparing against a tighter bound.
        if (exits.empty() && c.jumps && (c.jumps>=old.jumps || c.score()>=old.score()))
            trial.inline_status(exits);
        if (!old.jumps && (c.lines+2>old.lines || c.depth>old.depth)) return false;
        return (!c.jumps || c.jumps<old.jumps) && c.score()<old.score();
    };
    auto arrange=[&](Graph &input,const Cost *previous=nullptr)->std::optional<Cost> {
        std::optional<Graph> alternate;
        Layouts main,extra;
        std::optional<Layout> best;
        main.try_graph(input,root,old,exits,best,accept,&alternate);
        if (alternate && (!best || best->cost.jumps)) extra.try_graph(*alternate,root,old,exits,best,accept);
        if (!best || !best->keeps_transfers()) return {};
        best->refine(old,exits);
        if (previous) {
            // Account for the expanded arms, not just their placeholder.
            auto &cost=best->cost;
            for (const auto &line:best->lines) {
                if (line.item!=Item::Copy || best->g.steps[line.pos].kind!=StepKind::Choice) continue;
                const auto &c=best->g.choices[best->g.steps[line.pos].compound];
                cost.line(line.level);
                for (const auto &arm:c.arms) {
                    cost.line(line.level+1);
                    for (auto k=arm.begin;k<arm.end;++k) cost.line(line.level+2);
                }
            }
            if (cost.jumps>previous->jumps ||
                (cost.jumps==previous->jumps && previous->depth<=cost.depth+1)) return {};
        }
        best->commit(keep);
        return best->cost;
    };
    if (!restored.steps.empty()) {
        Graph direct{image,code,body,original,std::move(restored.steps)};
        direct.duplicates=std::move(restored.sources);
        for (auto &expr:restored.predicates)
            direct.predicates.push_back({{std::move(expr[0]),std::move(expr[1])}});
        // A recovered test is rendered from an expression. Link its
        // representative row after any state-transition sources merge.
        if (body.track_sources) for (unsigned i=root;i<direct.steps.size();++i) {
            const auto &s=direct.steps[i];
            if (s.kind==StepKind::Test && s.compound!=none) direct.predicates[s.compound].sources.push_back(i);
        }
        direct.expressions=&expressions;
        if (const auto result_cost=arrange(direct)) {
            const auto raw=[](const BodyRow &r){return r.kind==Kind::Assembly || r.short_assembly();};
            body.compact_assembly=std::ranges::any_of(body.compact_rows,[&](auto id) {
                const auto &r=body.compact_at(id);
                return raw(r) || (r.has_action() && raw(body.compact_at(r.inline_action-1)));
            });
            if (result) *result=*result_cost;
            return;
        }
    }
    if (!ungrouped) {
        const auto final=arrange(graph);
        if (!final) return fallback();
        if (result) *result=*final;
        return;
    }
    // Preserve the ordinary layout even if the grouped graph fails to
    // keep all arms together. Both use the same immutable input rows.
    auto ordinary=arrange(*ungrouped);
    if (!ordinary) fallback();
    const auto baseline=ordinary.value_or(old);
    const auto final=(baseline.jumps || baseline.depth>=3) ? arrange(graph,&baseline) : std::nullopt;
    if (result) *result=final.value_or(baseline);
}

void select_layout(const Image &image,const FunctionCode &code,FunctionBody &body,bool go) {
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
    if ((after.jumps<=before.jumps && after.score()<before.score()) ||
        (!after.jumps && before.jumps && after.depth<=before.depth+1 && after.lines<=before.lines+2))
        body=std::move(flat);
}
} // namespace

bool schedule_detail::order_structured_regions(const Image &image,const FunctionCode &code,FunctionBody &body,
                                                const ir::RowText &render) {
    if (body.split_entry) return false;
    auto old=current(body,true);
    if (!old.jumps) return false;
    const auto &rows=body.ordered_rows.empty() ? body.rows : body.ordered_rows;
    auto topology=ordered_topology(image,code,rows);
    if (!topology) return false;
    // A body with only predicates and terminal actions has no statement
    // region to schedule. Keep the existing guarded-return projection.
    if (std::ranges::none_of(topology->steps,[](const Step &s) {return s.kind==StepKind::Action;})) return false;
    Graph graph{image,code,body,{},std::move(topology->steps),rows};
    graph.embedded_transfers=topology->embedded_transfers;
    graph.tables=std::move(topology->dispatches);
    graph.ordered_depth=OrderedLayoutBudget::normal_depth;
    const auto root=graph.link();
    if (root==none) return false;
    Graph combined=graph;
    Graph::Expressions expressions;
    combined.expressions=&expressions;
    combined.ordered_renderer=&render;
    std::optional<Graph> unchanged;
    combined.combine(root,unchanged);
    const auto accept=[&](const Layout &trial) {
        const auto &candidate=trial.g;
        const auto &c=trial.cost;
        if (c.jumps>=old.jumps || c.depth>candidate.ordered_depth ||
            c.lines>old.lines+(old.jumps-c.jumps) || !trial.keeps_transfers()) return false;
        std::vector<std::pair<unsigned,unsigned>> anchored;
        std::vector<std::pair<unsigned,unsigned>> display_pages;
        for (const auto &table:candidate.tables) {
            for (auto target:table.targets) anchored.emplace_back(target,candidate.blocks[target].first);
            if (table.fallback!=none) {
                const auto block=candidate.steps[table.fallback].block;
                if (block==none) return false;
                anchored.emplace_back(block,table.fallback);
            }
        }
        for (const auto &line:trial.lines) if (line.item==Item::Switch) {
            const auto &table=candidate.tables[line.dispatch];
            display_pages.emplace_back(table.first,table.tail);
        }
        return preserves_ordered_paths(candidate.steps,root,trial.lines,candidate.blocks.size(),anchored,display_pages);
    };
    const auto layout=choose(graph,root,old,accept,{});
    if (!combined.predicates.empty()) {
        const auto lazy=choose(combined,root,old,accept,{});
        if (lazy && (!layout || (lazy->cost.jumps<=layout->cost.jumps && lazy->cost.score()<layout->cost.score())) &&
            commit_ordered(*lazy,*topology,render)) return true;
    }
    return layout && commit_ordered(*layout,*topology,render);
}

void layout_branches(const Image &image,const FunctionCode &code,FunctionBody &body,bool go) {
    select_layout(image,code,body,go);
    if (!go && !body.split_entry) {
        compact_guards(image,code,body);
        compact_integer_selects(image,code,body);
    }
}
} // namespace dfa::native
