#include "native_function.hpp"
#include "native_dominance.hpp"
#include <algorithm>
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
    bool leader=false;
};
struct Block {
    unsigned first=0,end=0,tail=0,yes=none,no=none,ip=0;
    unsigned loop=none,forward=0,weight=0;
    bool header=false;
    std::vector<unsigned> pred,inside,after;
};
struct Graph {
    const Image &image;
    const FunctionCode &code;
    FunctionBody &body;
    std::span<const std::size_t> ids;
    std::vector<Step> steps;
    std::vector<Block> blocks;
    std::optional<ReverseDominators> dom;
    struct Compound { std::string expr[2]; bool saved=false; };
    std::vector<Compound> predicates;
    std::size_t id(unsigned i) const { return ids.empty() ? i : ids[i]; }
    const BodyRow &row(unsigned i) const { return body.compact_at(id(i)); }

    bool parse() {
        struct Frame { unsigned open,pivot=none; };
        std::vector<Frame> stack;
        std::unordered_map<std::uint32_t,unsigned> labels;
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
            if (!r.op || r.kind==Kind::SwitchPage) return false;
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

    // A || B with separately lowered tests. B can include a call only
    // when its sole read is already representable as a call expression.
    // Build both polarities in evaluation order, including unordered FP.
    void combine(unsigned i) {
        auto &a=steps[i];
        if (a.kind!=StepKind::Test || a.no!=i+1 || a.yes==a.no ||
            steps[i+1].incoming!=1) return;
        auto j=i+1;
        const BodyRow *call=nullptr;
        if (steps[j].kind==StepKind::Action) {
            const auto &r=row(j);
            if (!r.op || r.op->ins.mnemonic!=ZYDIS_MNEMONIC_CALL || steps[j].yes!=j+1 ||
                steps[j+1].incoming!=1) return;
            call=&r;
            ++j;
        }
        auto &b=steps[j];
        if (b.kind!=StepKind::Test || b.yes==b.no || (b.yes!=a.yes && b.no!=a.yes)) return;
        const bool positive=b.yes==a.yes;
        Compound pair;
        pair.saved=row(i).saved_input || row(j).saved_input || (call && call->saved_input);
        for (unsigned take=0;take<2;++take) {
            auto right=branch_expression(image,code,row(j),positive==bool(take),call);
            if (right.empty()) return;
            auto left=branch_expression(image,code,row(i),bool(take),nullptr);
            if (left.empty() || left.size()+right.size()>112) return;
            const auto other=take ? " && " : " || ";
            if (left.find(other)!=left.npos) left="("+left+")";
            if (right.find(other)!=right.npos) right="("+right+")";
            pair.expr[take]=left+(take ? " || " : " && ")+right;
        }
        a.compound=static_cast<unsigned>(predicates.size());
        predicates.push_back(std::move(pair));
        a.no=positive ? b.no : b.yes;
        for (auto k=i+1;k<=j;++k) steps[k].kind=StepKind::Skip;
    }

    bool partition() {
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
        if (root==none) return false;
        steps[root].leader=true;
        for (unsigned i=0;i<steps.size();++i) {
            auto &s=steps[i];
            if (s.kind==StepKind::Skip || s.kind==StepKind::Stop) continue;
            s.yes=resolve(s.yes);
            if (s.yes==none) return false;
            ++steps[s.yes].incoming;
            if (s.kind!=StepKind::Action || s.yes!=i+1) steps[s.yes].leader=true;
            if (s.kind==StepKind::Test) {
                s.no=resolve(s.no);
                if (s.no==none) return false;
                ++steps[s.no].incoming;
                steps[s.no].leader=true;
            }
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
        for (unsigned i=root;i+1<steps.size();++i) combine(i);
        for (unsigned i=root;i<steps.size();) {
            if (steps[i].kind==StepKind::Skip) {++i;continue;}
            if (!steps[i].leader) return false;
            steps[i].block=static_cast<unsigned>(blocks.size());
            auto &b=blocks.emplace_back();
            b.first=i;
            b.ip=row(i).rva;
            while (steps[i].kind==StepKind::Action && steps[i].yes==i+1 && !steps[i+1].leader) ++i;
            b.tail=i;
            b.end=i+(steps[i].kind==StepKind::Action || steps[i].kind==StepKind::Stop);
            b.weight=i-b.first+1;
            ++i;
        }
        for (unsigned i=0;i<blocks.size();++i) {
            auto &b=blocks[i];
            const auto &tail=steps[b.tail];
            auto connect=[&](unsigned to,unsigned &dest) {
                if (to==none) return true;
                dest=steps[to].block;
                if (dest==none) return false;
                blocks[dest].pred.push_back(i);
                return true;
            };
            if (!connect(tail.yes,b.yes) || !connect(tail.no,b.no)) return false;
        }
        for (unsigned i=0;i<steps.size();++i) {
            if (steps[i].kind!=StepKind::Skip || !row(i).text.starts_with('L')) continue;
            const auto target=resolve(i);
            if (target==none || steps[target].block==none) return false;
            blocks[steps[target].block].ip=row(i).rva;
        }
        return !blocks.empty();
    }

    // Use the same dominator engine as the path queries, here on forward
    // edges from the function entry. Cross edges in an irreducible cycle
    // remain explicit. Only dominated back edges define structured loops.
    bool organize(bool reversed=false) {
        const auto size=static_cast<unsigned>(blocks.size());
        std::vector<unsigned> offsets,edges,order,stack{0},rank(size,none);
        for (auto &b:blocks) {
            offsets.push_back(static_cast<unsigned>(edges.size()));
            if (reversed) {
                b.forward=0;
                b.weight=b.tail-b.first+1;
                b.loop=none;
                b.header=false;
                b.inside.clear();
                b.after.clear();
                if (b.no!=none) edges.push_back(b.no);
            }
            if (b.yes!=none) edges.push_back(b.yes);
            if (!reversed && b.no!=none) edges.push_back(b.no);
        }
        offsets.push_back(static_cast<unsigned>(edges.size()));
        if (!dom) dom.emplace(0,offsets,edges,[&](unsigned v,auto add){
            for (auto u:blocks[v].pred) add(u);
        });
        auto cursor=offsets;
        rank[0]=0;
        while (!stack.empty()) {
            const auto v=stack.back();
            if (cursor[v]==offsets[v+1]) {
                order.push_back(v);
                stack.pop_back();
            } else {
                const auto u=edges[cursor[v]++];
                if (rank[u]!=none) continue;
                rank[u]=0;
                stack.push_back(u);
            }
        }
        if (order.size()!=size) return false;
        std::reverse(order.begin(),order.end());
        for (unsigned i=0;i<size;++i) rank[order[i]]=i;

        // Visit outer headers first. The predecessor closure of all latches
        // defines one natural loop. Each node remembers only its nearest loop.
        unsigned budget=32*size;
        for (auto v:order) {
            auto &b=blocks[v];
            for (auto u:b.pred) {
                if (rank[u]<rank[v] || !dom->dominates(v,u)) { ++b.forward; continue; }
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
            auto &parent=blocks[p];
            (parent.header && p!=loop ? parent.after : parent.inside).push_back(v);
        }
        for (auto it=order.rbegin();it!=order.rend();++it) {
            auto &b=blocks[*it];
            for (auto v:b.inside) b.weight+=blocks[v].weight;
            for (auto v:b.after) b.weight+=blocks[v].weight;
        }
        return true;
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
enum class Item { Copy, Test, Label, Goto, Break, Continue, Close, Else, Forever, Do, Omit };
struct Line {
    Item item;
    unsigned pos,level;
    Form form=Form::None;
    unsigned target=none;
    bool chained=false;
};
struct Layout {
    const Graph &g;
    std::vector<Line> lines;
    std::vector<bool> marked,seen;
    Cost cost;
    bool valid=true;
    unsigned budget;
    unsigned span;

    Layout(const Graph &graph,unsigned length):g(graph),marked(g.blocks.size()),seen(g.blocks.size()),
            budget(16*static_cast<unsigned>(g.blocks.size())),span(length) {
        lines.reserve(g.steps.size()+g.blocks.size());
    }
    void put(Item item,unsigned pos,unsigned depth,Form form=Form::None,unsigned target=none) {
        lines.push_back({item,pos,depth,form,target});
        if (item!=Item::Label) cost.line(depth);
    }
    // Only the innermost loop has a C break/continue destination. All other
    // non-adjacent edges keep an explicit jump with a real instruction RVA.
    void transfer(unsigned pos,unsigned to,unsigned depth,Loop loop,Form test=Form::None) {
        auto kind=Item::Goto;
        if (to==loop.head) kind=Item::Continue;
        else if (to==loop.exit) kind=Item::Break;
        if (kind==Item::Goto) {
            ++cost.jumps;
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
    void branch(const Block &b,unsigned next,unsigned depth,Loop loop,unsigned nest,bool pretest) {
        unsigned yes=b.yes,no=b.no;
        if (pretest) {
            const bool positive=no==loop.exit;
            put(Item::Test,b.tail,depth-1,positive ? Form::WhileTaken : Form::While);
            if (!positive) yes=no;
            no=none;
        } else actions(b,depth);
        if (yes==none) {
            if (!b.inside.empty()) valid=false;
            return;
        }
        std::vector<unsigned> joins;
        bool left=false,right=false;
        for (auto u:b.inside) {
            if (g.blocks[u].forward==1 && u==yes) left=true;
            else if (g.blocks[u].forward==1 && u==no) right=true;
            else joins.push_back(u);
        }
        const auto follow=joins.empty() ? next : joins.front();
        if (no==none) {
            if (left) emit(yes,follow,depth,loop,nest+1);
            else if (yes!=follow) transfer(b.tail,yes,depth,loop);
        } else if (left && right) {
            // A small terminal arm makes a guard clause. The remaining
            // path can then stay at the current depth.
            const auto &a=g.blocks[yes],&c=g.blocks[no];
            const bool stopA=!reaches(yes,follow),stopC=!reaches(no,follow);
            const bool first=stopA!=stopC ? stopA : a.weight<c.weight;
            const auto u=first ? yes : no,v=first ? no : yes;
            const bool early=stopA || stopC || depth>=5 || g.blocks[v].weight>span;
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
            const bool flat=depth>=5 || weight>span || (weight>8 && (other==loop.head || other==loop.exit));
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
        sequence(joins,next,depth,loop,nest);
    }

    void emit(unsigned v,unsigned next,unsigned depth,Loop loop,unsigned nest) {
        if (!valid || depth>7 || nest>160 || seen[v]) { valid=false; return; }
        seen[v]=true;
        const auto &b=g.blocks[v];
        put(Item::Label,b.first,depth,Form::None,v);
        if (!b.header) {
            branch(b,next,depth,loop,nest,false);
            return;
        }
        const auto exit=b.after.empty() ? next : b.after.front();
        if (b.inside.empty() && b.yes==v && b.no!=none && b.no==exit && b.end>b.first) {
            put(Item::Do,b.first,depth);
            actions(b,depth+1);
            put(Item::Test,b.tail,depth,Form::Latch);
        } else {
            const bool pretest=b.first==b.end && b.no!=none && (b.yes==exit || b.no==exit);
            const auto start=lines.size();
            if (!pretest) put(Item::Forever,b.first,depth);
            branch(b,v,depth+1,{v,exit},nest,pretest);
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
                --cost.indent;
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
        for (std::size_t i=1;i+1<lines.size();++i) {
            if (lines[i].item!=Item::Else) continue;
            auto &prev=lines[i-1];
            if (prev.item==Item::Test && (prev.form==Form::If || prev.form==Form::Taken)) {
                prev.form=prev.form==Form::If ? Form::Taken : Form::If;
                lines[i].item=Item::Omit;
            } else if (lines[i+1].item==Item::Close) lines[i].item=Item::Omit;
        }
        std::erase_if(lines,[](const Line &l){return l.item==Item::Omit;});
        const auto n=static_cast<unsigned>(lines.size());
        std::vector<unsigned> close(n,none);
        unsigned ends[9]{};
        for (unsigned i=n;i--;) {
            const auto &l=lines[i];
            if (l.item==Item::Close) ends[l.level]=i;
            if (l.item==Item::Else || l.item==Item::Test) close[i]=ends[l.level];
        }
        for (unsigned i=0;i+2<n;++i) {
            auto &l=lines[i],&next=lines[i+1];
            if (l.item==Item::Else && next.item==Item::Test &&
                (next.form==Form::If || next.form==Form::Taken) &&
                close[i+1]>i+1 && close[i+1]+1==close[i]) {
                next.chained=true;
                l.item=lines[close[i+1]].item=Item::Omit;
                for (auto j=i+1;j<close[i+1];++j) --lines[j].level;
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
    bool improve(Cost old) {
        emit(0,none,0,{},0);
        if (!valid || cost.jumps>=old.jumps || cost.depth>7 ||
            std::find(seen.begin(),seen.end(),false)!=seen.end()) return false;
        simplify();
        return cost.score()<old.score();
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
        for (const auto &l:lines) {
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
            case Item::Goto: r.text="goto L"+hex_rva(g.blocks[l.target].ip); break;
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
                r.saved_input=cond.saved;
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
void schedule(const Image &image,const FunctionCode &code,FunctionBody &body,bool go) {
    const auto size=body.compact_rows.empty() ? body.rows.size() : body.compact_rows.size();
    const bool candidate=!go && code.has_targets && !image.project && !code.fragment && !code.windowed &&
        !code.overlap && code.partial.empty() && code.jumps.empty() && code.switches.empty() &&
        code.transfers.empty() && size>=8 && size<=16384;
    const auto original=candidate ? body.compact_rows : std::vector<std::size_t>{};
    const auto keep=body.alternatives.size();
    compact_alternatives(image,code,body);
    compact_loops(image,code,body);
    if (!go) compact_joins(image,code,body);
    if (!candidate) return;
    const auto old=current(body);
    if (old.jumps<2 || std::any_of(std::next(code.ops.begin()),code.ops.end(),
        [](const auto &op){return op.second.non_branch_entry;})) return;
    Graph graph{image,code,body,original,std::vector<Step>(size),{},{},{}};
    if (!graph.parse() || !graph.partition() || !graph.organize()) return;
    Layout best(graph,96);
    best.marked[0]=code.ops.begin()->second.non_branch_entry;
    bool changed=best.improve(old);
    auto consider=[&](unsigned span) {
        Layout other(graph,span);
        other.marked[0]=code.ops.begin()->second.non_branch_entry;
        if (!other.improve(old) || (changed && best.cost.score()<=other.cost.score())) return;
        best.lines.swap(other.lines);
        best.cost=other.cost;
        changed=true;
    };
    // Compare two topological orders without re-decoding any instruction
    // or recomputing dominance. The first continuation is a free fallthrough.
    if (size>96 && (!changed || best.cost.jumps)) consider(384);
    if (old.jumps>=4 && (!changed || best.cost.jumps) && graph.organize(true)) {
        consider(96);
        if (size>96 && (!changed || best.cost.jumps)) consider(384);
    }
    if (changed) best.commit(keep);
}
} // namespace

void layout_branches(const Image &image,const FunctionCode &code,FunctionBody &body,bool go) {
    if (body.cleanups.empty()) return schedule(image,code,body,go);
    auto cleanups=std::move(body.cleanups);
    // Inlining a shared fallback too early can split a loop or force a
    // branch over the original return. Compare both on the same decode.
    auto flat=body;
    inline_cleanups(image,code,flat,cleanups);
    schedule(image,code,body,go);
    schedule(image,code,flat,go);
    const auto before=current(body),after=current(flat);
    if (after.jumps<=before.jumps && after.score()<before.score()) body=std::move(flat);
}
} // namespace dfa::native
