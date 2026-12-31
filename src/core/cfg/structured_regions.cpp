#include "structured_regions.hpp"
#include "../native_function_cfg.hpp"

namespace dfa::native::schedule_detail {
namespace {
using Kind=BodyRowKind;
using Form=RegionForm;
using U32=std::uint32_t;
constexpr auto absent=FunctionCFG::absent;

bool punctuation(const BodyRow &row) {
    return row.text=="}" || row.text=="} else {" || row.text=="do {" ||
           row.text=="while (true) {" || row.text=="} while (true);";
}

bool label(const BodyRow &row) {
    return row.kind==Kind::Text && row.text.starts_with('L') && row.text=="L"+hex_rva(row.rva)+":";
}

enum class JumpDisplay : std::uint8_t { Visible, Elided, Source };

struct Projection {
    const Image &image;
    const FunctionCFG &cfg;
    const FunctionCode &code;
    std::span<const BodyRow> rows;
    OrderedTopology graph;
    std::vector<const FunctionOp *> ops;
    std::vector<unsigned> starts,next_start;
    std::vector<JumpDisplay> jump_display;
    std::vector<std::pair<unsigned,unsigned>> anchors;
    unsigned left=0;

    Projection(const Image &im,const FunctionCFG &physical,const FunctionCode &function,std::span<const BodyRow> body)
        : image(im),cfg(physical),code(function),rows(body),
          graph{std::vector<Step>(rows.size()),std::vector<U32>(rows.size(),absent),{},{},{}},
          starts(cfg.instructions.size(),absent),next_start(cfg.instructions.size(),absent),
          jump_display(cfg.instructions.size()),
          left(OrderedLayoutBudget::edges_per_instruction*static_cast<unsigned>(cfg.instructions.size())) {
        ops.reserve(cfg.instructions.size());
        for (const auto &[ip,op]:code.ops) ops.push_back(&op);
    }

    unsigned fall(unsigned i) const {
        const auto &block=cfg.blocks[cfg.owner[i]];
        if (i<block.last) return i+1;
        return block.fall==absent ? absent : cfg.blocks[block.fall].first;
    }

    unsigned taken(unsigned i) const {
        const auto &block=cfg.blocks[cfg.owner[i]];
        return block.taken==absent ? absent : cfg.blocks[block.taken].first;
    }

    bool add_rows() {
        if (!std::ranges::is_sorted(rows,{},&BodyRow::rva)) return false;
        for (unsigned i=0;i<ops.size();++i) {
            const auto &op=*ops[i];
            if (cfg.instructions[i].flow==Flow::Jump && op.folded && !op.incoming &&
                !code.transfers.contains(cfg.instructions[i].ip)) jump_display[i]=JumpDisplay::Elided;
        }
        for (unsigned i=0;i<rows.size();++i) {
            const auto &r=rows[i];
            const auto at=cfg.index_at(r.rva);
            if (at==absent || r.ordered_label || r.has_action() || r.projected_calls ||
                r.kind==Kind::CaseUpdate) return false;
            if (r.kind==Kind::Text) {
                if (label(r) || punctuation(r)) {
                    graph.steps[i].kind=StepKind::Skip;
                    if (punctuation(r) && cfg.instructions[at].flow==Flow::Jump &&
                        starts[at]==absent && !ops[at]->incoming && !code.transfers.contains(r.rva))
                        jump_display[at]=r.text=="} while (true);" ? JumpDisplay::Source : JumpDisplay::Elided;
                    continue;
                }
                if (r.text!="nop" && r.text.find(" NOPs, ")==r.text.npos) return false;
            } else if (!r.op && r.kind!=Kind::SwitchPage) return false;
            if (starts[at]!=absent) {
                if (r.kind==Kind::SwitchPage && i && rows[i-1].kind==Kind::SwitchPage && rows[i-1].rva==r.rva)
                    continue;
                return false;
            }
            starts[at]=i;
            jump_display[at]=JumpDisplay::Visible;
            anchors.emplace_back(at,i);
        }
        if (anchors.empty()) return false;
        unsigned next=absent;
        for (auto i=starts.size();i--;) {
            if (starts[i]!=absent) next=static_cast<unsigned>(i);
            next_start[i]=next;
        }
        // An omitted entry prefix can contain only the straight-line
        // instructions already omitted by the original ordered view.
        for (unsigned i=0;i<anchors.front().first;++i) {
            if (cfg.instructions[i].flow!=Flow::Next || fall(i)!=i+1 || (i && ops[i]->incoming)) return false;
        }
        for (unsigned i=0;i<rows.size();++i) {
            if (graph.steps[i].kind!=StepKind::Skip) continue;
            const auto at=cfg.index_at(rows[i].rva);
            if (label(rows[i])) {
                const auto target=destination(i,at);
                if (!target) return false;
                graph.steps[i].yes=*target;
            } else if (next_start[at]!=absent) graph.steps[i].yes=starts[next_start[at]];
        }
        return true;
    }

    // Follow a physical edge to the next retained action. An omitted
    // prefix of its basic block executes on every entry to that action.
    // Value projection can already have combined this prefix with a
    // later row. No transfer can enter the intervening instructions.
    std::optional<unsigned> destination(unsigned source,unsigned pc) {
        for (;pc!=absent && left;--left) {
            if (starts[pc]!=absent) return starts[pc];
            const auto &op=cfg.instructions[pc];
            if (jump_display[pc]!=JumpDisplay::Visible && op.flow==Flow::Jump) {
                if (jump_display[pc]==JumpDisplay::Source) graph.implicit_transfers.emplace_back(source,op.ip);
                pc=taken(pc);
            } else if (op.flow==Flow::Next &&
                       ((next_start[pc]!=absent && cfg.owner[pc]==cfg.owner[next_start[pc]]) ||
                        (!ops[pc]->incoming && ops[pc]->ins.mnemonic==ZYDIS_MNEMONIC_NOP))) {
                pc=fall(pc);
            } else return {};
        }
        return {};
    }

    bool conditional(unsigned at,unsigned last,unsigned id,const BodyRow &r) {
        const auto &test=*r.op;
        auto cursor=at;
        std::vector<unsigned> jumps;
        for (;;) {
            if (!left || cursor>=last || (cursor!=at && ops[cursor]->incoming && test.pair!=FunctionOp::Bypass))
                return false;
            --left;
            const auto &op=cfg.instructions[cursor];
            if (op.flow==Flow::Conditional) jumps.push_back(cursor);
            else if (op.flow!=Flow::Next) return false;
            if (ops[cursor]==&test) break;
            if (fall(cursor)!=cursor+1) return false;
            ++cursor;
        }
        if (jumps.empty() || jumps.back()!=cursor || jumps.size()!=
            (test.pair==FunctionOp::Single ? std::max(1u,unsigned(test.comparisons)) : 2u)) return false;
        auto &s=graph.steps[id];
        graph.continuation_pc[id]=cfg.instructions[cursor].ip;
        if (test.inline_guard) {
            // The display action is still part of the original condition.
            // Both continuing paths must lead to the same row. A terminal
            // inline action stays inside the guard that renders it.
            const auto skip=destination(id,taken(cursor));
            const auto action=fall(cursor);
            if (!skip || action==absent || action>=last || action!=cursor+1) return false;
            const auto &ins=cfg.instructions[action];
            if (!ins.stops() || ins.flow==Flow::Jump) {
                const auto done=destination(id,ins.flow==Flow::Jump ? taken(action) : fall(action));
                if (done!=skip) return false;
            }
            if (code.transfers.contains(ins.ip)) graph.embedded_transfers.emplace_back(id,ins.ip);
            s.yes=*skip;
            return jumps.size()==1;
        }
        const auto no=destination(id,fall(cursor));
        if (!no) return false;
        if (taken(cursor)==absent) {
            // The original row already spells this external transfer.
            // Its continuing edge is the only one the layout may direct.
            if (!test.direct || test.linked() || test.guard || test.loop_latch ||
                r.region!=Form::None || jumps.size()!=1) return false;
            s.yes=*no;
            return true;
        }
        const auto yes=destination(id,taken(cursor));
        if (!yes) return false;
        for (auto i:jumps) {
            const auto edge=destination(id,taken(i));
            if (edge!=(test.pair==FunctionOp::Bypass && i!=cursor ? no : yes)) return false;
        }
        s.kind=StepKind::Test;
        s.yes=*yes;
        s.no=*no;
        return true;
    }

    bool action(unsigned first,unsigned limit,unsigned id,const BodyRow &r) {
        auto &s=graph.steps[id];
        for (auto i=first;i<limit && left;--left) {
            const auto &ins=cfg.instructions[i];
            graph.continuation_pc[id]=ins.ip;
            // A local plain jump can be replaced by fall-through, break,
            // or continue. All indirect and external transfers retain
            // their original action row.
            if (ins.flow==Flow::Jump && taken(i)!=absent) {
                // A compact-only epilogue shortcut still spells the
                // original jump in the full view and must reach its join.
                if (jump_display[i]==JumpDisplay::Visible && (i!=first || r.kind!=Kind::Statement || r.op!=ops[i] ||
                    code.transfers.contains(ins.ip) || r.op->ins.mnemonic!=ZYDIS_MNEMONIC_JMP)) return false;
                const auto next=destination(id,taken(i));
                if (!next) return false;
                if (jump_display[i]==JumpDisplay::Visible) s.kind=StepKind::Jump;
                if (jump_display[i]==JumpDisplay::Source) graph.implicit_transfers.emplace_back(id,ins.ip);
                s.yes=*next;
                return true;
            }
            if (ins.stops()) {
                if (r.op!=ops[i] && !(ins.flow==Flow::Stop &&
                    (r.kind==Kind::ReturnValue || r.kind==Kind::FloatReturn || r.result_bits))) return false;
                if (ins.flow==Flow::IndirectJump) return false;
                s.kind=StepKind::Stop;
                return true;
            }
            if (ins.flow==Flow::Conditional) return false;
            const auto next=fall(i);
            if (next==absent) return false;
            if (next>=limit || next!=i+1) {
                const auto target=destination(id,next);
                if (!target) return false;
                s.yes=*target;
                return true;
            }
            i=next;
        }
        return false;
    }

    bool dispatch(unsigned at,unsigned id) {
        const auto &ins=cfg.instructions[at];
        const auto found=code.switches.find(ins.ip);
        if (found==code.switches.end() || !found->second.closed_cases() || ins.flow!=Flow::IndirectJump)
            return false;
        const auto &table=found->second;
        if (rows[id].first_case || table.case_pages.size()>=rows.size()-id) return false;
        const auto first_page=id;
        for (auto page:table.case_pages) {
            graph.steps[id].yes=id+1;
            graph.continuation_pc[id]=ins.ip;
            const auto &row=rows[++id];
            if (row.kind!=Kind::SwitchPage || row.rva!=ins.ip || row.first_case!=page) return false;
        }
        graph.steps[id].kind=StepKind::Stop;
        graph.continuation_pc[id]=ins.ip;
        auto &shape=graph.dispatches.emplace_back();
        shape.tail=id;
        shape.first=first_page;
        auto target_row=[&](U32 target) {
            const auto d=cfg.index_at(target);
            return d==absent ? absent : starts[d];
        };
        const auto block=cfg.owner[at];
        bool complete=true;
        cfg.successors(block,[&](unsigned dest) {
            const auto first=cfg.blocks[dest].first;
            const auto count=cfg.table_slots(code,block,dest);
            complete&=count && ops[first]->incoming>=count && starts[first]!=absent;
            shape.targets.push_back(starts[first]);
        });
        std::ranges::sort(shape.targets);
        std::vector<unsigned> local;
        const auto &last=cfg.instructions.back();
        const auto end=std::max(std::uint64_t(code.bound.value_or(0)),std::uint64_t(last.ip)+last.length);
        table.each_transfer([&](U32 target,unsigned count) {
            const auto row=target_row(target);
            if (row!=absent) local.push_back(row);
            // A proven slot can transfer directly out of the decoded body.
            // Keep its physical destination even though it has no local block.
            else if ((target<cfg.instructions.front().ip || target>=end) && !image.at(target,true).empty())
                shape.external.push_back(target);
            else complete=false;
            complete&=count!=0;
        });
        std::ranges::sort(local);
        local.erase(std::ranges::unique(local).begin(),local.end());
        std::ranges::sort(shape.external);
        shape.external.erase(std::ranges::unique(shape.external).begin(),shape.external.end());
        complete&=!local.empty() && shape.targets==local;
        if (table.otherwise) {
            shape.fallback=target_row(*table.otherwise);
            if (shape.fallback==absent && cfg.index_at(*table.otherwise)!=absent) return false;
        }
        return complete;
    }

    bool connect() {
        for (unsigned i=0;i<anchors.size();++i) {
            const auto [at,id]=anchors[i];
            const auto limit=i+1<anchors.size() ? anchors[i+1].first : static_cast<unsigned>(ops.size());
            const auto &r=rows[id];
            if (r.kind==Kind::SwitchPage) {
                if (!dispatch(at,id)) return false;
            } else if (r.conditional()) {
                if (!conditional(at,limit,id,r)) return false;
            } else if (!action(at,limit,id,r)) return false;
        }
        return true;
    }
};
} // namespace

std::optional<OrderedTopology> ordered_topology(const Image &image,const FunctionCode &code,
                                                std::span<const BodyRow> rows) {
    if (!code.has_targets || code.ops.empty() || !code.local_branches_known() || !code.partial.empty() ||
        !code.jumps.empty() || !code.local_dispatch_closed()) return {};
    const auto entry=code.ops.begin()->first;
    const auto &cfg=function_cfg(image,code);
    // The graph lists exception roots at verified instruction starts. An
    // interior handler address still forbids changing this view's order.
    if (cfg.exceptions && std::ranges::any_of(cfg.exceptions->edges,[&](const auto &edge) {
            const auto at=code.ops.upper_bound(edge.target);
            if (at==code.ops.begin()) return false;
            const auto &[ip,op]=*std::prev(at);
            return edge.target!=ip && edge.target-ip<op.ins.length;
        })) return {};
    if (cfg.has_extra_entry(entry) || std::any_of(std::next(code.ops.begin()),code.ops.end(),[](const auto &p) {
            return p.second.non_branch_entry || p.second.indirect_entry || p.second.remote_label;
        })) return {};
    Projection projection{image,cfg,code,rows};
    if (!projection.add_rows() || !projection.connect()) return {};
    return std::move(projection.graph);
}

// Replay lexical flow without evaluating any predicate. Both outcomes
// must reach the same physical display action as the canonical projection.
namespace {
using Item=LayoutItem;

struct ReplayNode {
    unsigned row=absent,yes=absent,no=absent;
    bool lexical_yes=false,lexical_no=false,reverse=false;
};

struct Landings {
    static constexpr unsigned pending=absent-1;
    std::span<const ReplayNode> nodes;
    std::vector<unsigned> known,path;
    unsigned fuel;

    explicit Landings(std::span<const ReplayNode> input)
        : nodes(input),known(nodes.size(),pending),fuel(static_cast<unsigned>(nodes.size())) {}

    std::optional<unsigned> at(unsigned i) {
        while (i!=absent) {
            if (i>=nodes.size()) return {};
            if (nodes[i].row!=absent) {
                i=nodes[i].row;
                break;
            }
            if (known[i]!=pending) {
                i=known[i];
                break;
            }
            if (!fuel) return {};
            --fuel;
            path.push_back(i);
            i=nodes[i].yes;
        }
        for (auto j:path) known[j]=i;
        path.clear();
        return i;
    }
};

enum class BlockRole { Choice, PreLoop, PostLoop, Forever, Switch };
struct Frame {
    BlockRole kind;
    unsigned first,gate,loop;
    std::vector<unsigned> joins;
};
struct Transfer {
    unsigned line,owner;
    Item kind;
};

struct LexicalFlow {
    std::span<const LayoutLine> lines;
    std::vector<ReplayNode> ops;
    std::vector<unsigned> labels,visible,chained_skip,loop_exit,loop_continue;
    std::vector<Frame> stack;
    std::vector<Transfer> transfers;
    unsigned loop=absent;

    LexicalFlow(std::span<const LayoutLine> input,std::size_t steps,std::size_t blocks)
        : lines(input),ops(lines.size()),labels(blocks,absent),visible(steps,absent),
          chained_skip(lines.size(),absent),loop_exit(lines.size(),absent),loop_continue(lines.size(),absent) {}

    unsigned following(unsigned i) const {return i+1==lines.size() ? absent : i+1;}

    bool record(unsigned i,unsigned step) {
        if (visible[step]!=absent) return false;
        visible[step]=i;
        ops[i].row=step;
        return true;
    }

    bool finish(unsigned at,bool post_test) {
        if (stack.empty()) return false;
        auto &frame=stack.back();
        if (post_test!=(frame.kind==BlockRole::PostLoop)) return false;
        const auto after=following(at);
        if (frame.kind==BlockRole::Choice) {
            if (frame.gate!=absent) {
                ops[frame.gate].no=after;
                ops[frame.gate].lexical_no=true;
            }
            for (auto sep:frame.joins) {
                if (lines[sep].chained) chained_skip[sep]=after;
                else {
                    ops[sep].yes=after;
                    ops[sep].lexical_yes=true;
                }
            }
        } else if (frame.kind==BlockRole::Switch) {
            loop_exit[frame.first]=after;
            loop=frame.loop;
        } else {
            loop_exit[frame.first]=after;
            loop_continue[frame.first]=post_test ? at :
                frame.kind==BlockRole::PreLoop ? frame.first : following(frame.first);
            if (post_test) {
                ops[at].yes=following(frame.first);
                ops[at].lexical_yes=false;
                ops[at].no=after;
                ops[at].lexical_no=true;
            } else {
                ops[at].yes=loop_continue[frame.first];
                ops[at].lexical_yes=false;
                if (frame.kind==BlockRole::PreLoop) {
                    ops[frame.first].no=after;
                    ops[frame.first].lexical_no=true;
                }
            }
            loop=frame.loop;
        }
        stack.pop_back();
        return true;
    }

    bool read(unsigned i,std::span<const Step> steps) {
        const auto &line=lines[i];
        auto &node=ops[i];
        const auto next=following(i);
        node.yes=next;
        node.lexical_yes=true;
        if (line.item==Item::Omit) return true;
        if (line.item==Item::Copy) {
            if (steps[line.pos].kind!=StepKind::Action && steps[line.pos].kind!=StepKind::Stop) return false;
            if (steps[line.pos].kind==StepKind::Stop) node.yes=absent;
            return record(i,line.pos);
        }
        if (line.item==Item::Label || line.item==Item::Case) {
            if (labels[line.target]!=absent) return false;
            if (line.item==Item::Case && (stack.empty() || stack.back().kind!=BlockRole::Switch)) return false;
            labels[line.target]=i;
            return true;
        }
        if (line.item==Item::ExternalCase || line.item==Item::ExternalJump) {
            if (stack.empty() || stack.back().kind!=BlockRole::Switch ||
                lines[stack.back().first].dispatch!=line.dispatch) return false;
            if (line.item==Item::ExternalCase) {
                if (next==absent || lines[next].item!=Item::ExternalJump || lines[next].target!=line.target ||
                    lines[next].dispatch!=line.dispatch) return false;
            } else {
                if (!i || lines[i-1].item!=Item::ExternalCase) return false;
                node.yes=absent;
            }
            return true;
        }
        if (line.item==Item::Switch) {
            if (steps[line.pos].kind!=StepKind::Stop || !record(i,line.pos)) return false;
            node.yes=absent;
            stack.push_back({BlockRole::Switch,i,absent,loop,{}});
            loop=i;
            return true;
        }
        if (line.form!=RegionForm::None) {
            if (steps[line.pos].kind!=StepKind::Test || !record(i,line.pos)) return false;
            node.reverse=line.form==RegionForm::If || line.form==RegionForm::While ||
                         line.form==RegionForm::LatchUnless;
        }
        if (line.item==Item::Goto || line.item==Item::Break || line.item==Item::Continue || line.item==Item::CaseBreak) {
            if (line.form!=RegionForm::None) {
                node.no=next;
                node.lexical_no=true;
            }
            if (line.item!=Item::Goto && loop==absent) return false;
            const auto kind=line.item==Item::CaseBreak ? Item::Break : line.item;
            transfers.push_back({i,kind==Item::Goto ? line.target : loop,kind});
            node.lexical_yes=false;
            return true;
        }
        if (line.item==Item::Forever || line.item==Item::Do ||
            (line.item==Item::Test && (line.form==RegionForm::While || line.form==RegionForm::WhileTaken))) {
            const auto kind=line.item==Item::Forever ? BlockRole::Forever :
                line.item==Item::Do ? BlockRole::PostLoop : BlockRole::PreLoop;
            stack.push_back({kind,i,i,loop,{}});
            loop=i;
            return true;
        }
        if (line.item==Item::Close || (line.item==Item::Test &&
            (line.form==RegionForm::Latch || line.form==RegionForm::LatchUnless)))
            return finish(i,line.item==Item::Test);
        if (line.chained || line.item==Item::Else) {
            if (stack.empty() || stack.back().kind!=BlockRole::Choice || stack.back().gate==absent) return false;
            auto &frame=stack.back();
            ops[frame.gate].no=line.chained ? i : next;
            ops[frame.gate].lexical_no=!line.chained;
            frame.gate=line.chained ? i : absent;
            frame.joins.push_back(i);
            return true;
        }
        if (line.item!=Item::Test || (line.form!=RegionForm::If && line.form!=RegionForm::Taken)) return false;
        stack.push_back({BlockRole::Choice,i,i,loop,{}});
        return true;
    }

    bool connect(std::span<const Step> steps) {
        for (unsigned i=0;i<lines.size();++i) if (!read(i,steps)) return false;
        if (!stack.empty()) return false;
        for (const auto &edge:transfers) {
            const auto target=edge.kind==Item::Goto ? labels[edge.owner] :
                edge.kind==Item::Break ? loop_exit[edge.owner] : loop_continue[edge.owner];
            if (target==absent && edge.kind!=Item::Break) return false;
            ops[edge.line].yes=target;
        }
        // Lexical entry to a chained else-if means the prior then-arm
        // completed. Only its other edge may evaluate the new test.
        for (auto &op:ops) {
            if (op.lexical_yes && op.yes!=absent && lines[op.yes].chained) op.yes=chained_skip[op.yes];
            if (op.lexical_no && op.no!=absent && lines[op.no].chained) op.no=chained_skip[op.no];
        }
        return true;
    }
};
} // namespace

bool preserves_ordered_paths(std::span<const Step> steps,unsigned root,std::span<const LayoutLine> lines,
                             std::size_t block_count,std::span<const std::pair<unsigned,unsigned>> anchored,
                             std::span<const std::pair<unsigned,unsigned>> display_pages) {
    LexicalFlow layout{lines,steps.size(),block_count};
    if (lines.empty() || !layout.connect(steps)) return false;
    std::vector<bool> display_only;
    if (!display_pages.empty()) {
        display_only.resize(steps.size());
        for (const auto &[first,last]:display_pages) {
            // Several source pages describe a single physical dispatch.
            // In a lexical switch their mappings are supplied by Case.
            for (auto i=first;i<last;++i) {
                if (steps[i].kind!=StepKind::Action || steps[i].yes!=i+1) return false;
                display_only[i]=true;
            }
        }
    }
    std::vector<ReplayNode> expected(steps.size());
    for (unsigned i=0;i<steps.size();++i) {
        const auto &s=steps[i];
        const auto keeps=(display_only.empty() || !display_only[i]) &&
            (s.kind==StepKind::Test || s.kind==StepKind::Action || s.kind==StepKind::Stop);
        if (keeps!=(layout.visible[i]!=absent)) return false;
        expected[i]={keeps ? i : absent,s.yes,s.no};
    }
    Landings old{expected},next{layout.ops};
    const auto start=old.at(root);
    if (!start || start!=next.at(0)) return false;
    for (const auto &[block,step]:anchored) {
        const auto target=old.at(step);
        if (layout.labels[block]==absent || !target || target!=next.at(layout.labels[block])) return false;
    }
    for (unsigned i=0;i<steps.size();++i) {
        if (layout.visible[i]==absent) continue;
        const auto &wanted=expected[i],&shown=layout.ops[layout.visible[i]];
        const auto yes=old.at(wanted.yes),no=old.at(wanted.no);
        if (!yes || !no || yes!=next.at(shown.reverse ? shown.no : shown.yes) ||
            no!=next.at(shown.reverse ? shown.yes : shown.no)) return false;
    }
    return true;
}
} // namespace dfa::native::schedule_detail
